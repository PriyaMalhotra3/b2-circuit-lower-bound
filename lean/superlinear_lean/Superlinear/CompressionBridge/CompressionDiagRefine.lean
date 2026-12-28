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
# Compression-to-Diag `flatStep_refine` Compiler (`hBuildRefine`, `§4B.3b.2a`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `AllSlotsLt`, `maxConst`, framing, and execution -/

private def rfVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => rfVarsInB e1 && rfVarsInB e2
  | .load e => rfVarsInB e
  | .descr e => rfVarsInB e

private lemma rfVI {hi : ℕ} (h294 : 294 ≤ hi) :
    ∀ {e : HExpr}, rfVarsInB e = true → e.VarsIn 32 hi
  | .const _, _ => trivial
  | .var _, h => by
    simp only [rfVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [rfVarsInB, Bool.and_eq_true] at h
    exact ⟨rfVI h294 h.1, rfVI h294 h.2⟩
  | .load e, h => rfVI (e := e) h294 h
  | .descr e, h => rfVI (e := e) h294 h

private lemma rfVIn {hi s : ℕ} (hhi : 294 ≤ hi) (hs : 32 ≤ s ∧ s < 294) :
    (eV s).VarsIn 32 hi :=
  ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩

private lemma rfSLt {hi s : ℕ} (hhi : 294 ≤ hi) (hs : s < 294) : s < hi :=
  lt_of_lt_of_le hs hhi

private lemma rfAssignSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : rfVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (rfSLt h294 hd) h32 hsp (rfVI h294 hv)

private lemma rfStoreSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : rfVarsInB a = true) (hvv : rfVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (rfVI h294 hva) (rfVI h294 hvv)

private lemma rfFor0VSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (idx bnd hiS : ℕ) {body : MemStmt}
    (hi : 32 ≤ idx ∧ idx < 294) (hb : bnd < 294) (hh : 32 ≤ hiS ∧ hiS < 294)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd (eC 0) (eV hiS) body).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd (eC 0) (eV hiS) body h32
    (rfVIn h294 hi) (rfSLt h294 hb) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    trivial (rfVIn h294 hh) hB

private lemma rfFor0VMc {Bnd : ℕ} (idx bnd hiS : ℕ) {body : MemStmt}
    (h1 : 1 < Bnd) (hB : body.maxConst < Bnd) :
    (hForRange idx bnd (eC 0) (eV hiS) body).maxConst < Bnd := by
  rw [hForRange_maxConst]
  exact max_lt (by simp [HExpr.maxConst]; omega)
    (max_lt (by simp [HExpr.maxConst]; omega) (max_lt h1 hB))

private lemma rfNotMem300 {l : List ℕ} (hl : ∀ x ∈ l, x < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by
  have := hl x h
  omega

private lemma rfSubMem {l1 l2 : List ℕ} (hsub : ∀ x ∈ l1, x ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 :=
  fun h => hx (hsub x h)

private lemma rfNeOfNotMem {l : List ℕ} {x y : ℕ} (hy : y ∈ l) (hx : x ∉ l) : x ≠ y :=
  fun h => hx (h ▸ hy)

private lemma rfW9 {w : ℕ} (hw : 9 ≤ w) :
    1 ≤ w ∧ 2 ≤ w ∧ 3 ≤ w ∧ 294 ≤ 2 ^ w ∧ 300 ≤ 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma rfGe32 {p : ℕ} (hp : 300 ≤ p) : 32 ≤ p := le_trans (by decide) hp
private lemma rfGeAdd {k a : ℕ} (ha : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)
private lemma rfGeAdd2 {k a : ℕ} (ha : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  rfGeAdd (rfGeAdd ha b) c
private lemma rfLt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p :=
  lt_of_lt_of_le hs hp
private lemma rfNe300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hp)
private lemma rfNe300' {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)
private lemma rfUpdHi {f : ℕ → ℕ} {s v x : ℕ} (hs : s < 300) (hx : 300 ≤ x) :
    Function.update f s v x = f x :=
  Function.update_of_ne (rfNe300' hs hx) _ _

private lemma rfFrReg {w1 w2 : ℕ → ℕ} {p s : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ p → w2 a = w1 a) (hp : 300 ≤ p)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (rfNe300 hs.2 hp)

private lemma rfFrRegRg {w1 w2 : ℕ → ℕ} {lo hi s : ℕ}
    (hf : ∀ a, 32 ≤ a → (a < lo ∨ hi ≤ a) → w2 a = w1 a) (hlo : 300 ≤ lo)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (Or.inl (rfLt300 hs.2 hlo))

private lemma rfFrHeap {w1 w2 : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → w2 a = w1 a) (hdst : dst < 300) (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (rfGe32 hx) (rfNe300' hdst hx)

private lemma rfAddLt {p a b hi : ℕ} (h : p + b < hi) (hab : a ≤ b) : p + a < hi := by omega
private lemma rfAddLtOfLe {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a < b) : p + a < hi := by omega
private lemma rfLtOfAddLt {a b hi : ℕ} (h : a + b < hi) : a < hi := by omega
private lemma rfLeOfAddLe {a b hi : ℕ} (h : a + b ≤ hi) : a ≤ hi := by omega

private lemma rfStrideLe {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private lemma rfStrideLt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi :=
  rfAddLtOfLe (rfStrideLe hi_lt hend) hd

private lemma rfStrideLt0 {p s i n hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (hend : p + s * n ≤ hi) : p + s * i < hi :=
  rfStrideLt hi_lt hs hend

private lemma rfStridePrev {p s i j d : ℕ} (hij : i < j) (hd : d < s) :
    p + s * i + d < p + s * j :=
  rfStrideLt hij hd le_rfl

private lemma rfRgWiden {x lo1 hi1 lo2 hi2 : ℕ} (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1)
    (h : x < lo1 ∨ hi1 ≤ x) : x < lo2 ∨ hi2 ≤ x := by omega

private lemma rfRgStep {x p k : ℕ} (h : x < p ∨ p + (k + 1) ≤ x) :
    x ≠ p + k ∧ (x < p ∨ p + k ≤ x) := by omega

private lemma rfRgStride {x p s k : ℕ} (h : x < p ∨ p + s * (k + 1) ≤ x) :
    (x < p + s * k ∨ p + s * k + s ≤ x) ∧ (x < p ∨ p + s * k ≤ x) := by
  rw [Nat.mul_add, Nat.mul_one] at h; omega

private lemma rfMulStep (p s k : ℕ) : p + s * k + s = p + s * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private lemma rfMulD3 (p a b : ℕ) : p + 3 * a + 3 * b = p + 3 * (a + b) := by omega
private lemma rfMulSub3 {p j a : ℕ} (h : ¬ j < a) :
    p + 3 * j = p + 3 * a + 3 * (j - a) := by omega
private lemma rfSubLt {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) : m - n < m := by omega
private lemma rfSubPred {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    m - (n - 1) = m - n + 1 := by omega
private lemma rfSubPredLe {m n : ℕ} (hle : n ≤ m) : n - 1 ≤ m := by omega
private lemma rfEqOfLtSucc {a b : ℕ} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b := by omega
private lemma rfSubDiffLt {j a b : ℕ} (h1 : j < a + b) (h2 : ¬ j < a) : j - a < b := by omega
private lemma rfSubAdd174 {c : ℕ} (h : 174 ≤ c) : c - 174 + 174 = c := by omega

private lemma rfRemInit {sum tot r0 : ℕ} (hsum : sum ≤ tot) (hrem : tot ≤ r0) :
    sum + (r0 - tot) ≤ r0 := by omega
private lemma rfHeadS {a b s r : ℕ} (h : (a + b) + s ≤ r) : a ≤ r := by omega
private lemma rfTailS {a b s r0 r1 : ℕ} (h : (a + b) + s ≤ r0) (hr : r0 - a ≤ r1) :
    b + s ≤ r1 := by omega
private lemma rfHeadL {a s r : ℕ} (h : a + s ≤ r) : a ≤ r := by omega
private lemma rfTailL {a s r0 r1 : ℕ} (h : a + s ≤ r0) (hr : r0 - a ≤ r1) : s ≤ r1 := by omega

private lemma rfEvVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma rfEvAddC {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (rfEvVar hs) (evalHExpr_const (by omega)) hsum

private lemma rfEvAddV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (rfEvVar h1) (rfEvVar h2) hsum

private lemma rfEvAddMul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (rfEvVar hb)
    (evalHExpr_mul (evalHExpr_const hc) (rfEvVar hi) (by omega) hiv) hsum

private lemma rfEvAddMulC {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (rfEvAddMul hb hi hc hiv (by omega)) (evalHExpr_const (by omega)) hsum

private lemma rfAssign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma rfAssignC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (dst c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eC c) 42 om rem hwm (by simp [HExpr.depth])
    trivial trivial (evalHExpr_const hc) (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (rfVIn h294 hs) trivial (rfEvVar hv) (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hsum : sv + c < 2 ^ w) (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = sv + c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eAdd (eV s) (eC c)) 108 om rem hwm (by simp [HExpr.depth])
    ⟨rfVIn h294 hs, trivial⟩ ⟨trivial, trivial⟩ (rfEvAddC hv hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨rfVIn h294 hs1, rfVIn h294 hs2⟩ ⟨trivial, trivial⟩ (rfEvAddV h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨rfVIn h294 hb, ⟨trivial, rfVIn h294 hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (rfEvAddMul hbv hiv (lt_of_lt_of_le hc h294) hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignLoadV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  rfAssign R A u Dc hw dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    (rfVIn h294 hs) ⟨trivial, addr, rfEvVar hv, h32⟩
    ((evalHExpr_load (rfEvVar hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := rfEvAddC (R := R) (A := A) (Dc := Dc) hv hsum
  rfAssign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨rfVIn h294 hs, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2)
    (hsum : v1 + v2 < 2 ^ w) (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := rfEvAddV (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  rfAssign R A u Dc hw dst (eLoad (eAdd (eV s1) (eV s2))) 144 om rem hwm (by simp [HExpr.depth])
    ⟨rfVIn h294 hs1, rfVIn h294 hs2⟩ ⟨⟨trivial, trivial⟩, v1 + v2, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignLoadAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv) (hsum : bv + c * iv < 2 ^ w)
    (hmem : wm (bv + c * iv) = val) (hrem : 66 * w + 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 234) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := rfEvAddMul (R := R) (A := A) (Dc := Dc) hbv hiv (lt_of_lt_of_le hc h294) hih hsum
  rfAssign R A u Dc hw dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨rfVIn h294 hb, ⟨trivial, rfVIn h294 hi⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfAssignLoadAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h294 : 294 ≤ 2 ^ w) (dst b c i d : ℕ) (hb : 32 ≤ b ∧ b < 294) (hi : 32 ≤ i ∧ i < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 294)
    (hih : iv < 2 ^ (w - 1)) (h32 : 32 ≤ bv + c * iv + d)
    (hsum : bv + c * iv + d < 2 ^ w) (hmem : wm (bv + c * iv + d) = val)
    (hrem : 66 * w + 294 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hAssign dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d))))
        wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 294) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := rfEvAddMulC (R := R) (A := A) (Dc := Dc) hbv hiv (lt_of_lt_of_le hc h294) hih hsum
  rfAssign R A u Dc hw dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨rfVIn h294 hb, ⟨trivial, rfVIn h294 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma rfStoreVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (aS vS : ℕ) (haS : 32 ≤ aS ∧ aS < 294) (hvS : 32 ≤ vS ∧ vS < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (ha : wm aS = addr) (hv : wm vS = val) (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV aS) (eV vS)) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hlt', hval', hfr'⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := eV aS) (valE := eV vS)
      (om := om) (rem := rem) hw (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (rfVIn h294 haS) (rfVIn h294 hvS) hwm trivial trivial (rfEvVar ha) (rfEvVar hv)
      (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', hev', by dsimp only [hExprCost] at hrem'; omega, hlt', hval', hfr'⟩

private lemma rfIfZeroAssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (cS dst tS eS : ℕ) (hcS : 32 ≤ cS ∧ cS < 294) (htS : 32 ≤ tS ∧ tS < 294)
    (heS : 32 ≤ eS ∧ eS < 294) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {cv tv ev : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hc : wm cS = cv) (ht : wm tS = tv) (he : wm eS = ev)
    (hrem : 96 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hIfZero (eV cS) (hAssign dst (eV tS)) (hAssign dst (eV eS))) wm om rem =
        some (wm', om, rem') ∧
      rem - 96 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = (if cv = 0 then tv else ev) ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨w1, r1, heq, hr1, hw1, hf1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eV cS) (sThen := hAssign dst (eV tS)) (sElse := hAssign dst (eV eS))
    (om := om) (rem := rem) hw (by simp [HExpr.depth]) (rfVIn h294 hcS) hwm trivial
    (rfEvVar hc) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  by_cases hz : cv = 0
  · obtain ⟨w2, r2, he2, hr2, hw2, hv2, hf2⟩ := rfAssignV R A u Dc hw h294 dst tS htS om r1 hw1
      ((hf1 tS htS.1).trans ht) (by omega)
    rw [if_pos hz] at heq
    exact ⟨w2, r2, heq.trans he2, by omega, hw2, by rw [if_pos hz]; exact hv2,
      fun a ha hne => (hf2 a ha hne).trans (hf1 a ha)⟩
  · obtain ⟨w2, r2, he2, hr2, hw2, hv2, hf2⟩ := rfAssignV R A u Dc hw h294 dst eS heS om r1 hw1
      ((hf1 eS heS.1).trans he) (by omega)
    rw [if_neg hz] at heq
    exact ⟨w2, r2, heq.trans he2, by omega, hw2, by rw [if_neg hz]; exact hv2,
      fun a ha hne => (hf2 a ha hne).trans (hf1 a ha)⟩

private lemma rfStorePairCost (w hdrReg : ℕ) :
    2 * hExprCost w (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) +
      hExprCost w (eV dvTmp3) + hExprCost w (eV dvAcc1) + 120 ≤ 132 * w + 528 := by
  dsimp only [hExprCost]; omega

private lemma rfStorePairAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (hdrReg : ℕ) (hhdr : 32 ≤ hdrReg ∧ hdrReg < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {hdrPtr kv x0 x1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h300 : 300 ≤ hdrPtr) (hkh : kv < 2 ^ (w - 1))
    (hptr_w : hdrPtr + 2 * kv + 1 < 2 ^ w)
    (hh : wm hdrReg = hdrPtr) (hv : wm dvV = kv) (ht3 : wm dvTmp3 = x0) (ha1 : wm dvAcc1 = x1)
    (hrem : 132 * w + 528 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStorePair (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvTmp3) (eV dvAcc1))
        wm om rem = some (wm', om, rem') ∧
      rem - (132 * w + 528) ≤ rem' ∧
      wm' (hdrPtr + 2 * kv) = x0 ∧ wm' (hdrPtr + 2 * kv + 1) = x1 ∧
      (∀ x, 32 ≤ x → (x < hdrPtr + 2 * kv ∨ hdrPtr + 2 * kv + 2 ≤ x) → wm' x = wm x) := by
  obtain ⟨_, hw2, _, h294, h300w⟩ := rfW9 hw
  have h2w : 2 < 2 ^ w := by omega
  have hp300 : 300 ≤ hdrPtr + 2 * kv := rfGeAdd h300 _
  obtain ⟨wm', rem', hev, hr, h0, h1, hf⟩ := evalMemStmt_hStorePair
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (pE := eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (v0 := eV dvTmp3) (v1 := eV dvAcc1)
    hw2 (by simp [HExpr.depth]) (by decide) (by decide)
    ⟨⟨hhdr.1, lt_of_lt_of_le hhdr.2 h300w⟩, ⟨trivial, rfVIn h294 (by decide)⟩⟩
    (rfVIn h294 (by decide)) (rfVIn h294 (by decide)) hwm (rfGe32 hp300) hptr_w
    ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ _ => trivial)
    (rfEvAddMul hh hv h2w hkh (by omega)) (rfEvVar ht3)
    (fun _ hfr => rfEvVar ((rfFrReg hfr hp300 (by decide)).trans ha1))
    (fun _ hfr => ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      rfEvAddMul ((rfFrReg hfr hp300 hhdr).trans hh)
        ((rfFrReg hfr hp300 (by decide)).trans hv) h2w hkh (by omega)⟩)
    (le_trans (rfStorePairCost w hdrReg) hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left (rfStorePairCost w hdrReg) rem) hr,
    h0, h1, hf⟩

private lemma rfStoreTripleVVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (pS s0 s1 s2 : ℕ) (hpS : 32 ≤ pS ∧ pS < 294) (hs0 : 32 ≤ s0 ∧ s0 < 294)
    (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {ptr x0 x1 x2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hp300 : 300 ≤ ptr) (hptr_w : ptr + 2 < 2 ^ w)
    (hp : wm pS = ptr) (h0 : wm s0 = x0) (h1 : wm s1 = x1) (h2 : wm s2 = x2)
    (hrem : 354 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreTriple (eV pS) (eV s0) (eV s1) (eV s2)) wm om rem =
        some (wm', om, rem') ∧
      rem - 354 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, _, h294, _⟩ := rfW9 hw
  obtain ⟨wm', rem', hev, hr, r0, r1, r2, hf⟩ := evalMemStmt_hStoreTriple
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (pE := eV pS) (v0 := eV s0) (v1 := eV s1) (v2 := eV s2)
    hw2 (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) (rfVIn h294 hpS) (rfVIn h294 hs0) (rfVIn h294 hs1) (rfVIn h294 hs2)
    hwm (rfGe32 hp300) hptr_w trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
    (rfEvVar hp) (rfEvVar h0)
    (fun _ hfr => rfEvVar ((rfFrReg hfr hp300 ⟨hs1.1, by omega⟩).trans h1))
    (fun _ hfr => rfEvVar ((rfFrRegRg hfr hp300 ⟨hs2.1, by omega⟩).trans h2))
    (fun _ hfr => ⟨trivial, rfEvVar ((rfFrRegRg hfr hp300 ⟨hpS.1, by omega⟩).trans hp)⟩)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', hev, by dsimp only [hExprCost] at hr; omega,
    (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' hev hwm).2, r0, r1, r2, hf⟩

private lemma rfStoreTripleCh {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {ptr kv cnt : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hp300 : 300 ≤ ptr) (hptr_w : ptr + 3 < 2 ^ w)
    (hp : wm dvChArrPtr = ptr) (hv : wm dvV = kv) (ha2 : wm dvAcc2 = cnt)
    (hrem : 414 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStoreTriple (eV dvChArrPtr) (eV dvV) (eAdd (eV dvChArrPtr) (eC 3)) (eV dvAcc2))
        wm om rem = some (wm', om, rem') ∧
      rem - 414 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' ptr = kv ∧ wm' (ptr + 1) = ptr + 3 ∧ wm' (ptr + 2) = cnt ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, _, h294, _⟩ := rfW9 hw
  obtain ⟨wm', rem', hev, hr, r0, r1, r2, hf⟩ := evalMemStmt_hStoreTriple
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (pE := eV dvChArrPtr) (v0 := eV dvV) (v1 := eAdd (eV dvChArrPtr) (eC 3)) (v2 := eV dvAcc2)
    hw2 (by decide) (by decide) (by decide) (by decide)
    (rfVIn h294 (by decide)) (rfVIn h294 (by decide))
    ⟨rfVIn h294 (by decide), trivial⟩ (rfVIn h294 (by decide))
    hwm (rfGe32 hp300) (by omega) trivial trivial
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial)
    (rfEvVar hp) (rfEvVar hv)
    (fun _ hfr => rfEvAddC ((rfFrReg hfr hp300 (by decide)).trans hp) hptr_w)
    (fun _ hfr => rfEvVar ((rfFrRegRg hfr hp300 (by decide)).trans ha2))
    (fun _ hfr => ⟨trivial, rfEvVar ((rfFrRegRg hfr hp300 (by decide)).trans hp)⟩)
    (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', hev, by dsimp only [hExprCost] at hr; omega,
    (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' hev hwm).2, r0, r1, r2, hf⟩

private lemma rfWrite7DescCost (w : ℕ) :
    hExprCost w (eAdd (eV dvP1) (eMul (eC 7) (eV dvV))) +
      hExprCost w (eLoad (eAdd (eV dvWorkD) (eV dvV))) +
      hExprCost w (eC 0) + hExprCost w (eC 0) + hExprCost w (eC 0) +
      hExprCost w (eC 0) + hExprCost w (eC 1) + hExprCost w (eV dvChArrPtr) + 762 ≤
      66 * w + 1176 := by
  dsimp only [hExprCost]; omega

private lemma rfWrite7Desc {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {descPtr nBitsP kv nb chP : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hd300 : 300 ≤ descPtr) (hnb300 : 300 ≤ nBitsP)
    (hkh : kv < 2 ^ (w - 1)) (hd_w : descPtr + 7 * kv + 6 < 2 ^ w)
    (hnb_w : nBitsP + kv < 2 ^ w)
    (hp1 : wm dvP1 = descPtr) (hv : wm dvV = kv) (hwd : wm dvWorkD = nBitsP)
    (hch : wm dvChArrPtr = chP) (hnb : wm (nBitsP + kv) = nb)
    (hrem : 66 * w + 1176 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
          (eLoad (eAdd (eV dvWorkD) (eV dvV))) (eC 0) (eC 0) (eC 0) (eC 0) (eC 1)
          (eV dvChArrPtr)) wm om rem = some (wm', om, rem') ∧
      rem - (66 * w + 1176) ≤ rem' ∧
      wm' (descPtr + 7 * kv) = nb ∧ wm' (descPtr + 7 * kv + 1) = 0 ∧
      wm' (descPtr + 7 * kv + 2) = 0 ∧ wm' (descPtr + 7 * kv + 4) = 0 ∧
      wm' (descPtr + 7 * kv + 5) = 1 ∧ wm' (descPtr + 7 * kv + 6) = chP ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp8 →
        (x < descPtr + 7 * kv ∨ descPtr + 7 * kv + 7 ≤ x) → wm' x = wm x) := by
  obtain ⟨_, _, hw3, h294, _⟩ := rfW9 hw
  have h0w : 0 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  have h7w : 7 < 2 ^ w := by omega
  have hp300 : 300 ≤ descPtr + 7 * kv := rfGeAdd hd300 _
  have hnbk300 : 300 ≤ nBitsP + kv := rfGeAdd hnb300 _
  obtain ⟨wm', rem', hev, hr, _, r0, r1, r2, _, r4, r5, r6, hf⟩ := evalMemStmt_hWrite7Row
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
    (pE := eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
    (v0 := eLoad (eAdd (eV dvWorkD) (eV dvV)))
    (v1 := eC 0) (v2 := eC 0) (v3 := eC 0) (v4 := eC 0) (v5 := eC 1) (v6 := eV dvChArrPtr)
    hw3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    ⟨rfVIn h294 (by decide), ⟨trivial, rfVIn h294 (by decide)⟩⟩
    ⟨rfVIn h294 (by decide), rfVIn h294 (by decide)⟩
    trivial trivial trivial trivial trivial (rfVIn h294 (by decide))
    hwm hp300 hd_w ⟨trivial, ⟨trivial, trivial⟩⟩ (rfEvAddMul hp1 hv h7w hkh (by omega))
    (fun _ _ hfr =>
      have ha := rfEvAddV (R := R) (A := A) (Dc := Dc)
        ((hfr dvWorkD (by decide) (by decide)).trans hwd)
        ((hfr dvV (by decide) (by decide)).trans hv) hnb_w
      ⟨⟨⟨trivial, trivial⟩, nBitsP + kv, ha, rfGe32 hnbk300⟩,
        (evalHExpr_load ha).trans
          (congrArg some ((rfFrHeap hfr (by decide) hnbk300).trans hnb))⟩)
    (fun _ _ => ⟨trivial, evalHExpr_const h0w⟩)
    (fun _ _ => ⟨trivial, evalHExpr_const h0w⟩)
    (fun _ _ => ⟨trivial, evalHExpr_const h0w⟩)
    (fun _ _ => ⟨trivial, evalHExpr_const h0w⟩)
    (fun _ _ => ⟨trivial, evalHExpr_const h1w⟩)
    (fun _ hfr => ⟨trivial, rfEvVar ((hfr dvChArrPtr (by decide) (by decide)
      (Or.inl (rfLt300 (by decide) hp300))).trans hch)⟩)
    (le_trans (rfWrite7DescCost w) hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left (rfWrite7DescCost w) rem) hr,
    r0, r1, r2, r4, r5, r6, hf⟩

private lemma rfFor0V {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h294 : 294 ≤ 2 ^ w)
    (idxVar boundVar hiS : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 294)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 294) (hhiS : 32 ≤ hiS ∧ hiS < 294)
    (hne : idxVar ≠ boundVar) (hneHi : hiS ≠ idxVar)
    (sBody : MemStmt) (hns : sBody.NoStoreOut = true) (C : ℕ) (hC : 174 ≤ C)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem hi maxHi : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hhi : wm hiS = hi) (hhi_le : hi ≤ maxHi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n w1 w2, (∀ a, 32 ≤ a → w1 a = w2 a) → Inv n w1 → Inv n w2)
    (hInv_init : ∀ w2, (∀ a, 32 ≤ a → w2 a =
        Function.update (Function.update wm idxVar 0) boundVar hi a) → Inv hi w2)
    (hInv_lo : ∀ n w0, Inv n w0 → w0 boundVar = hi ∧ w0 idxVar = hi - n ∧
      (0 < n → w0 idxVar < hi))
    (hStep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) → C - 174 ≤ r0 →
      ∃ w1 r1,
        evalMemStmt w R A u Dc sBody w0 o0 r0 = some (w1, o0, r1) ∧
        r0 - (C - 174) ≤ r1 ∧ w1 idxVar = w0 idxVar ∧ w1 boundVar = w0 boundVar ∧
        Inv (n - 1) (Function.update w1 idxVar (w0 idxVar + 1)))
    (hrem : 126 + maxHi * C ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar (eC 0) (eV hiS) sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (126 + maxHi * C) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ Inv 0 wm' := by
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w (eV hiS) + 24) +
      ((hi - 0) * (C - 174 + 174) + 36) ≤ 126 + maxHi * C := by
    rw [Nat.sub_zero, rfSubAdd174 hC]
    have hm := Nat.mul_le_mul_right C hhi_le
    dsimp only [hExprCost]; omega
  obtain ⟨wm', om', rem', hev, hr, hI0⟩ := evalMemStmt_hForRange_run
    (R := R) (A := A) (u := u) (Dc := Dc) hw idxVar boundVar
    (rfVIn h294 hidx) (rfVIn h294 hbnd) hne (eC 0) (eV hiS) sBody (C - 174)
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial (rfVIn h294 hhiS)
    wm om rem 0 hi hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun _ h1 => ⟨trivial, rfEvVar ((h1 hiS hhiS.1 hneHi).trans hhi)⟩)
    (Nat.zero_le _) (hhi ▸ hwm hiS) Inv hInv_frame
    (fun w2 h2 => by rw [Nat.sub_zero]; exact hInv_init w2 h2) hInv_lo
    (fun n w0 o0 r0 hn hI hw0 hr0 =>
      let ⟨w1, r1, he, hrr, hi1, hb1, hI1⟩ := hStep n w0 o0 r0 hn hI hw0 hr0
      ⟨w1, o0, r1, he, hrr, hi1, hb1, hI1⟩)
    (le_trans hcost hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw hns hev
  subst om'
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' hev hwm).2, hI0⟩

/-! ##### Move: `flatStep_refine` (`hBuildRefine`) -/

def hBuildRefineSide (hdrReg side : ℕ) : MemStmt :=
  hForRange dvV dvVBnd (eC 0) (eV dvP2) (mSeqList
    [ hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvWorkH (eLoad (eAdd (eV dvTmp6) (eC side))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp6) (eC (3 + side)))),
      hAssign dvTmp3 (eV dvHeap),
      hAssign dvAcc1 (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1))),
          hAssign dvTmp4 (eLoad (eV dvTmp2)),
          hAssign dvAux0 (eLoad (eAdd (eV dvTmp2) (eC 1))),
          hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (mSeqList
            [ hAssign dvTmp7 (eLoad (eAdd (eV dvTmp4) (eV dvJ))),
              hStore (eV dvHeap) (eV dvTmp7),
              hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvAux0)) ]),
      hStorePair (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvTmp3) (eV dvAcc1) ])

def hBuildRefineCopySide (side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvWorkH (eLoad (eAdd (eV dvTmp6) (eC side))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp6) (eC (3 + side)))),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI))) (eC 1))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1)))),
          hAssign dvAux0 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1))) (eC 1))),
          hAssign dvAcc1 (eC 0),
          hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (mSeqList
            [ hAssign dvTmp4 (eLoad (eAdd (eV dvTmp3) (eV dvJ))),
              hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmp4))) (eC 2))),
              hAssign dvTmp8 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp4))) (eC side))),
              hAssign dvOpX (eAdd (eV dvTmp2) (eV dvAcc1)),
              hStoreTriple (eV dvHeap) (eV dvOpX) (eV dvTmp8) (eV dvTmp7),
              hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
              hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp7)),
              hAssign dvAcc2 (eAdd (eV dvAcc2) (eC 1)) ]) ]) ]

def hBuildRefine : MemStmt :=
  mSeqList
    [ hAssign dvStageM (eV dvCurFg),
      hAssign dvStageN (eV dvCurOpsPtr),
      hAssign dvRoundK (eV dvWorkA),
      hAssign dvCurOps2 (eV dvWorkC),
      hAssign dvDescPtr (eV dvWorkD),
      hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign dvWorkB (eV dvHeap),
      hAssign dvWorkC (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2))),
      hBuildRefineSide dvWorkB 0,
      hBuildRefineSide dvWorkC 1,
      hAssign dvWorkA (eV dvWorkB),
      hAssign dvWorkB (eV dvWorkC),
      hIfZero (eV dvTmpD) (hAssign dvWorkC (eV dvHeap)) (hAssign dvWorkC (eV dvCurOps2)),
      hBuildFGFromLists,
      hAssign dvWorkA (eV dvRoundK),
      hAssign dvWorkC (eV dvCurOps2),
      hAssign dvWorkG (eLoad (eAdd (eV dvStageM) (eC 2))),
      hAssign dvP1 (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvP2))),
      hForRange dvV dvVBnd (eC 0) (eV dvP2) (mSeqList
        [ hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
          hAssign dvChArrPtr (eV dvHeap),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
          hAssign dvAcc2 (eC 0),
          hBuildRefineCopySide 0,
          hBuildRefineCopySide 1,
          hStoreTriple (eV dvChArrPtr) (eV dvV) (eAdd (eV dvChArrPtr) (eC 3)) (eV dvAcc2),
          hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
            (eLoad (eAdd (eV dvWorkD) (eV dvV))) (eC 0) (eC 0) (eC 0) (eC 0) (eC 1)
            (eV dvChArrPtr) ]),
      hAssign dvP0 (eV dvStageN),
      hAssign dvWorkD (eV dvDescPtr),
      hAllocAndRunExecFlatStep (eC 2),
      hAssign dvCurFg (eV dvTmpFg) ]

private def rfSideJBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp7 (eLoad (eAdd (eV dvTmp4) (eV dvJ))),
      hStore (eV dvHeap) (eV dvTmp7),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 1)) ]

private def rfSideIBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI)))),
      hAssign dvTmp2 (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1))),
      hAssign dvTmp4 (eLoad (eV dvTmp2)),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp2) (eC 1))),
      hForRange dvJ dvJBnd (eC 0) (eV dvAux0) rfSideJBody,
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvAux0)) ]

private def rfSideVBody (hdrReg side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvWorkH (eLoad (eAdd (eV dvTmp6) (eC side))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvTmp6) (eC (3 + side)))),
      hAssign dvTmp3 (eV dvHeap),
      hAssign dvAcc1 (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) rfSideIBody,
      hStorePair (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvTmp3) (eV dvAcc1) ]

private def rfCopyJBody (side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp4 (eLoad (eAdd (eV dvTmp3) (eV dvJ))),
      hAssign dvTmp7 (eLoad (eAdd (eAdd (eV dvWorkC) (eMul (eC 3) (eV dvTmp4))) (eC 2))),
      hAssign dvTmp8 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp4))) (eC side))),
      hAssign dvOpX (eAdd (eV dvTmp2) (eV dvAcc1)),
      hStoreTriple (eV dvHeap) (eV dvOpX) (eV dvTmp8) (eV dvTmp7),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp7)),
      hAssign dvAcc2 (eAdd (eV dvAcc2) (eC 1)) ]

private def rfCopyIBody (side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI)))),
      hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmp5) (eMul (eC 2) (eV dvI))) (eC 1))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1)))),
      hAssign dvAux0 (eLoad (eAdd (eAdd (eV dvWorkA) (eMul (eC 2) (eV dvTmp1))) (eC 1))),
      hAssign dvAcc1 (eC 0),
      hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (rfCopyJBody side) ]

private def rfDescBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp6 (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvV))),
      hAssign dvChArrPtr (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
      hAssign dvAcc2 (eC 0),
      hBuildRefineCopySide 0,
      hBuildRefineCopySide 1,
      hStoreTriple (eV dvChArrPtr) (eV dvV) (eAdd (eV dvChArrPtr) (eC 3)) (eV dvAcc2),
      hWrite7Row (eAdd (eV dvP1) (eMul (eC 7) (eV dvV)))
        (eLoad (eAdd (eV dvWorkD) (eV dvV))) (eC 0) (eC 0) (eC 0) (eC 0) (eC 1)
        (eV dvChArrPtr) ]

private lemma rfSideJBody_noStoreOut : rfSideJBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hStore_noStoreOut _ _
  · exact hAssign_noStoreOut _ _

private lemma rfSideIBody_noStoreOut : rfSideIBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ rfSideJBody_noStoreOut
  · exact hAssign_noStoreOut _ _

private lemma rfSideVBody_noStoreOut (hdrReg side : ℕ) :
    (rfSideVBody hdrReg side).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ rfSideIBody_noStoreOut
  · exact hStorePair_noStoreOut _ _ _

private lemma rfCopyJBody_noStoreOut (side : ℕ) : (rfCopyJBody side).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hStoreTriple_noStoreOut _ _ _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _

private lemma rfCopyIBody_noStoreOut (side : ℕ) : (rfCopyIBody side).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ (rfCopyJBody_noStoreOut side)

lemma hBuildRefineSide_allSlotsLt (w hdrReg side : ℕ)
    (hh : hdrReg < 2 ^ w) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    (hBuildRefineSide hdrReg side).AllSlotsLt (2 ^ w) := by
  refine rfFor0VSlt h32 h294 dvV dvVBnd dvP2 (by decide) (by decide) (by decide) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by simp [HExpr.depth]) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by simp [HExpr.depth]) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · refine rfFor0VSlt h32 h294 dvI dvIBnd dvWorkH (by decide) (by decide) (by decide) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · refine rfFor0VSlt h32 h294 dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide) ?_
      refine hAllSlotsLt_mSeqList _ fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact rfStoreSlt h32 h294 (by decide) (by decide) rfl rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · dsimp only [hStorePair, hStore, compileHExpr, mSeqList, MemStmt.AllSlotsLt,
      dvV, dvTmp3, dvAcc1]
    repeat' (first | apply And.intro | exact trivial | omega)

lemma hBuildRefineSide_maxConst {Bnd : ℕ} (hdrReg side : ℕ)
    (hs : 3 + side < Bnd) (h8 : 8 ≤ Bnd) :
    (hBuildRefineSide hdrReg side).maxConst < Bnd := by
  refine rfFor0VMc dvV dvVBnd dvP2 (by omega) ?_
  refine mSeqList_maxConst_lt _ (by omega) fun s hs1 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
  rcases hs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · refine rfFor0VMc dvI dvIBnd dvWorkH (by omega) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · refine rfFor0VMc dvJ dvJBnd dvAux0 (by omega) ?_
      refine mSeqList_maxConst_lt _ (by omega) fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hStore_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · exact hStorePair_maxConst (by omega)
      (by simp only [HExpr.maxConst, max_lt_iff]; omega)
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)

lemma hBuildRefineSide_noStoreOut (hdrReg side : ℕ) :
    (hBuildRefineSide hdrReg side).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (rfSideVBody_noStoreOut hdrReg side)

lemma hBuildRefineCopySide_allSlotsLt (w side : ℕ) (h32 : 32 ≤ 2 ^ w)
    (h294 : 294 ≤ 2 ^ w) : (hBuildRefineCopySide side).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact rfAssignSlt h32 h294 (by decide) (by simp [HExpr.depth]) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by simp [HExpr.depth]) rfl
  · refine rfFor0VSlt h32 h294 dvI dvIBnd dvWorkH (by decide) (by decide) (by decide) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · refine rfFor0VSlt h32 h294 dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide) ?_
      refine hAllSlotsLt_mSeqList _ fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact rfAssignSlt h32 h294 (by decide) (by simp [HExpr.depth]) rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide)
          (by decide) (rfVIn h294 (by decide)) (rfVIn h294 (by decide))
          (rfVIn h294 (by decide)) (rfVIn h294 (by decide))
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
      · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl

lemma hBuildRefineCopySide_maxConst {Bnd : ℕ} (side : ℕ)
    (hs : 3 + side < Bnd) (h8 : 8 ≤ Bnd) :
    (hBuildRefineCopySide side).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs1 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
  rcases hs1 with rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · refine rfFor0VMc dvI dvIBnd dvWorkH (by omega) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · refine rfFor0VMc dvJ dvJBnd dvAux0 (by omega) ?_
      refine mSeqList_maxConst_lt _ (by omega) fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · exact hStoreTriple_maxConst (by omega)
          (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
          (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
      · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega

lemma hBuildRefineCopySide_noStoreOut (side : ℕ) :
    (hBuildRefineCopySide side).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hForRange_noStoreOut _ _ _ _ (rfCopyIBody_noStoreOut side)

private lemma rfDescBody_noStoreOut : rfDescBody.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hAssign_noStoreOut _ _
  · exact hBuildRefineCopySide_noStoreOut 0
  · exact hBuildRefineCopySide_noStoreOut 1
  · exact hStoreTriple_noStoreOut _ _ _ _
  · exact hWrite7Row_noStoreOut _ _ _ _ _ _ _ _

lemma hBuildRefine_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildRefine.AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact hBuildRefineSide_allSlotsLt w dvWorkB 0 (rfSLt h294 (by decide)) h32 h294
  · exact hBuildRefineSide_allSlotsLt w dvWorkC 1 (rfSLt h294 (by decide)) h32 h294
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (rfVIn h294 (by decide))
      (rfAssignSlt h32 h294 (by decide) (by decide) rfl)
      (rfAssignSlt h32 h294 (by decide) (by decide) rfl)
  · exact hBuildFGFromLists_allSlotsLt w h32 h294
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · refine rfFor0VSlt h32 h294 dvV dvVBnd dvP2 (by decide) (by decide) (by decide) ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
    · exact hBuildRefineCopySide_allSlotsLt w 0 h32 h294
    · exact hBuildRefineCopySide_allSlotsLt w 1 h32 h294
    · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
        (rfVIn h294 (by decide)) (rfVIn h294 (by decide))
        ⟨rfVIn h294 (by decide), trivial⟩ (rfVIn h294 (by decide))
    · exact hWrite7Row_allSlotsLt w _ _ _ _ _ _ _ _ h32 h294 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (rfVI h294 rfl) (rfVI h294 rfl) trivial trivial trivial trivial trivial
        (rfVIn h294 (by decide))
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl
  · exact hAllocAndRunExecFlatStep_allSlotsLt w (eC 2) h32 h294 (by decide) trivial
  · exact rfAssignSlt h32 h294 (by decide) (by decide) rfl

lemma hBuildRefine_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) : hBuildRefine.maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · exact hBuildRefineSide_maxConst dvWorkB 0 (by omega) h8
  · exact hBuildRefineSide_maxConst dvWorkC 1 (by omega) h8
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · exact hBuildFGFromLists_maxConst (by omega)
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · refine rfFor0VMc dvV dvVBnd dvP2 (by omega) ?_
    refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hBuildRefineCopySide_maxConst 0 (by omega) h8
    · exact hBuildRefineCopySide_maxConst 1 (by omega) h8
    · exact hStoreTriple_maxConst (by omega)
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst, max_lt_iff]; omega)
        (by simp only [HExpr.maxConst]; omega)
    · exact hWrite7Row_maxConst (by omega)
        (by simp only [HExpr.maxConst, max_lt_iff]; omega)
        (by simp only [HExpr.maxConst, max_lt_iff]; omega)
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hAllocAndRunExecFlatStep_maxConst h8 (by simp only [HExpr.maxConst]; omega)
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega

lemma hBuildRefine_noStoreOut : hBuildRefine.NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact hAssign_noStoreOut _ _
  · exact hBuildRefineSide_noStoreOut dvWorkB 0
  · exact hBuildRefineSide_noStoreOut dvWorkC 1
  · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
  · exact hBuildFGFromLists_noStoreOut
  · exact hForRange_noStoreOut _ _ _ _ rfDescBody_noStoreOut
  · exact hAllocAndRunExecFlatStep_noStoreOut (eC 2)

def buildRefineSideJCost (w : ℕ) : ℕ := 180 * w + 700
def buildRefineSideICost (maxFineLen w : ℕ) : ℕ :=
  600 + 250 * w + maxFineLen * buildRefineSideJCost w
def buildRefineSideVCost (maxOldDeg maxFineLen w : ℕ) : ℕ :=
  1200 + 400 * w + maxOldDeg * buildRefineSideICost maxFineLen w
def buildRefineSideCost (numV maxOldDeg maxFineLen w : ℕ) : ℕ :=
  300 + numV * buildRefineSideVCost maxOldDeg maxFineLen w

def buildRefineCopyJCost (w : ℕ) : ℕ := 400 * w + 1500
def buildRefineCopyICost (maxFineLen w : ℕ) : ℕ :=
  1400 + 300 * w + maxFineLen * buildRefineCopyJCost w
def buildRefineCopySideCost (maxOldDeg maxFineLen w : ℕ) : ℕ :=
  500 + 200 * w + maxOldDeg * buildRefineCopyICost maxFineLen w

def buildRefineCost (numV numA' maxOldDeg maxFineLen maxNewDeg sumNextOps maxArgs w :
    ℕ) : ℕ :=
  3000 + 500 * w +
    2 * buildRefineSideCost numV maxOldDeg maxFineLen w +
    buildFGFromListsCost numV numA' maxNewDeg w +
    numV * (1800 + 400 * w + 2 * buildRefineCopySideCost maxOldDeg maxFineLen w) +
    allocAndExecFlatStepCost numV numV sumNextOps maxArgs w (eC 2)

def buildRefineSideClobs : List ℕ :=
  [dvV, dvVBnd, dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
    dvTmp7, dvWorkH, dvAcc1, dvAux0, dvHeap]

def buildRefineCopySideClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp7, dvTmp8, dvOpX,
    dvWorkH, dvAux0, dvAcc1, dvAcc2, dvHeap]

def buildRefineClobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvWorkG, dvWorkA, dvWorkB, dvWorkC,
    dvWorkD, dvP1, dvP0, dvChArrPtr, dvCurFg] ++ buildRefineSideClobs ++ buildFGFromListsClobs ++
    buildRefineCopySideClobs ++ allocAndExecFlatStepClobs

private def rfNotPersB (x : ℕ) : Bool :=
  !((decide (32 ≤ x) && decide (x ≤ 48)) || (decide (50 ≤ x) && decide (x ≤ 59)) ||
    (decide (63 ≤ x) && decide (x ≤ 75)) || decide (x = 164) ||
    (decide (200 ≤ x) && decide (x ≤ 211)) || decide (x = 218) || decide (x = 219) ||
    decide (x = 265) || (decide (271 ≤ x) && decide (x ≤ 276)))

private lemma rfClobs_noPersistent : buildRefineClobs.all rfNotPersB = true := by
  dsimp only [buildRefineClobs]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩

/-! ##### Correctness of `hBuildRefineSide` -/

private def rfSideJBodyClobs : List ℕ := [dvTmp7, dvHeap]
private def rfSideJLoopClobs : List ℕ := [dvJ, dvJBnd, dvTmp7, dvHeap]
private def rfSideI04Clobs : List ℕ := [dvTmp1, dvTmp2, dvTmp4, dvAux0]
private def rfSideIBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp4, dvAux0, dvJ, dvJBnd, dvTmp7, dvHeap, dvAcc1]
private def rfSideILoopClobs : List ℕ := [dvI, dvIBnd] ++ rfSideIBodyClobs
private def rfSideV05Clobs : List ℕ := [dvTmp6, dvWorkH, dvTmp5, dvTmp3, dvAcc1]
private def rfSideVBodyClobs : List ℕ := rfSideV05Clobs ++ rfSideILoopClobs

private lemma rfSideJBody_lt300 : ∀ x ∈ rfSideJBodyClobs, x < 300 := by decide
private lemma rfSideJLoop_lt300 : ∀ x ∈ rfSideJLoopClobs, x < 300 := by decide
private lemma rfSideI04_lt300 : ∀ x ∈ rfSideI04Clobs, x < 300 := by decide
private lemma rfSideIBody_lt300 : ∀ x ∈ rfSideIBodyClobs, x < 300 := by decide
private lemma rfSideILoop_lt300 : ∀ x ∈ rfSideILoopClobs, x < 300 := by decide
private lemma rfSideV05_lt300 : ∀ x ∈ rfSideV05Clobs, x < 300 := by decide
private lemma rfSideVBody_lt300 : ∀ x ∈ rfSideVBodyClobs, x < 300 := by decide
private lemma rfSideClobs_lt300 : ∀ x ∈ buildRefineSideClobs, x < 300 := by decide

private lemma rfSideJCost_ge (w : ℕ) : 174 ≤ buildRefineSideJCost w := by
  dsimp only [buildRefineSideJCost]; omega
private lemma rfSideJSum (w : ℕ) : 144 + (78 + 108) ≤ buildRefineSideJCost w - 174 := by
  dsimp only [buildRefineSideJCost]; omega
private lemma rfSideICost_ge (m w : ℕ) : 174 ≤ buildRefineSideICost m w := by
  dsimp only [buildRefineSideICost]; omega
private lemma rfSideISum {w : ℕ} (hw : 9 ≤ w) (m : ℕ) :
    (66 * w + 234) + ((66 * w + 204) + (78 + (138 +
      ((126 + m * buildRefineSideJCost w) + 114)))) ≤ buildRefineSideICost m w - 174 := by
  dsimp only [buildRefineSideICost]; omega
private lemma rfSideVCost_ge (d m w : ℕ) : 174 ≤ buildRefineSideVCost d m w := by
  dsimp only [buildRefineSideVCost]; omega
private lemma rfSideVSum {w : ℕ} (hw : 9 ≤ w) (d m : ℕ) :
    (66 * w + 204) + (138 + (138 + (48 + (42 +
      ((126 + d * buildRefineSideICost m w) + (132 * w + 528)))))) ≤
      buildRefineSideVCost d m w - 174 := by
  dsimp only [buildRefineSideVCost]; omega
private lemma rfSideSum (n d m w : ℕ) :
    126 + n * buildRefineSideVCost d m w ≤ buildRefineSideCost n d m w := by
  dsimp only [buildRefineSideCost]; omega

private lemma rfSideJLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem fP fLen maxFineLen hpI : ℕ)
    (elFn : Fin fLen → ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hfp : 0 < fLen → 300 ≤ fP ∧ fP + fLen ≤ hpI)
    (hel : ∀ r : Fin fLen, wm (fP + r.val) = elFn r)
    (hhp300 : 300 ≤ hpI) (hhp_w : hpI + fLen < 2 ^ w) (hfl_le : fLen ≤ maxFineLen)
    (ht4 : wm dvTmp4 = fP) (ha0 : wm dvAux0 = fLen) (hhp : wm dvHeap = hpI)
    (hrem : 126 + maxFineLen * buildRefineSideJCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvAux0) rfSideJBody)
        wm om rem = some (wm', om, rem') ∧
      rem - (126 + maxFineLen * buildRefineSideJCost w) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ wm' dvHeap = hpI + fLen ∧
      (∀ r : Fin fLen, wm' (hpI + r.val) = elFn r) ∧
      (∀ x, 32 ≤ x → x ∉ rfSideJLoopClobs → (x < hpI ∨ hpI + fLen ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun q wJ =>
    q ≤ fLen ∧ wJ dvJBnd = fLen ∧ wJ dvJ = fLen - q ∧ wJ dvHeap = hpI + (fLen - q) ∧
    (∀ r : Fin fLen, r.val < fLen - q → wJ (hpI + r.val) = elFn r) ∧
    (∀ x, 32 ≤ x → x ∉ rfSideJLoopClobs → (x < hpI ∨ hpI + (fLen - q) ≤ x) → wJ x = wm x)
  obtain ⟨wm', rem', hev, hr, hwm', hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfSideJBody rfSideJBody_noStoreOut (buildRefineSideJCost w) (rfSideJCost_ge w)
    om rem fLen maxFineLen hwm ha0 hfl_le InvJ
    (fun _ _ _ heq ⟨hq, hb, hj, hh, hrr, hk⟩ =>
      ⟨hq, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hj,
        (heq _ (by decide)).symm.trans hh,
        fun r hr' => (heq _ (rfGe32 (rfGeAdd hhp300 _))).symm.trans (hrr r hr'),
        fun x hx hn hrg => (heq x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun w2 h2 => by
      refine ⟨le_rfl, ?_, ?_, ?_, fun _ hr' => by rw [Nat.sub_self] at hr'; omega,
        fun x hx hn _ => ?_⟩
      · rw [h2 _ (by decide), Function.update_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hhp, Nat.sub_self, Nat.add_zero]
      · rw [h2 x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hq, hb, hj, _⟩ => ⟨hb, hj, fun h0 => hj ▸ rfSubLt h0 hq⟩)
    (fun q wJ oJ rJ hq_pos ⟨hq_le, hbj, hjj, hhj, hrj, hkj⟩ hwJ hrJ => by
      let r : Fin fLen := ⟨fLen - q, rfSubLt hq_pos hq_le⟩
      have hsub : fLen - (q - 1) = r.val + 1 := rfSubPred hq_pos hq_le
      obtain ⟨hfp300, hfp_end⟩ := hfp (Nat.zero_lt_of_lt r.isLt)
      have hfr_lt : fP + r.val < hpI := rfAddLtOfLe hfp_end r.isLt
      have hfr300 : 300 ≤ fP + r.val := rfGeAdd hfp300 _
      have hhr300 : 300 ≤ hpI + r.val := rfGeAdd hhp300 _
      have hhr1_w : hpI + r.val + 1 < 2 ^ w := by
        rw [Nat.add_assoc]; exact rfAddLt hhp_w r.isLt
      have hj_t4 : wJ dvTmp4 = fP :=
        (hkj _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans ht4
      have hj_el : wJ (fP + r.val) = elFn r :=
        (hkj _ (rfGe32 hfr300) (rfNotMem300 rfSideJLoop_lt300 hfr300)
          (Or.inl hfr_lt)).trans (hel r)
      have hb := rfRemInit (rfSideJSum w) hrJ
      obtain ⟨v1, rv1, e1, hr1, hv1_lt, hvv1, hf1⟩ := rfAssignLoadAddV R A u Dc hw1 h294
        dvTmp7 dvTmp4 dvJ (by decide) (by decide) oJ rJ hwJ hj_t4 hjj (rfGe32 hfr300)
        (lt_trans hfr_lt (rfLtOfAddLt hhp_w)) hj_el (rfHeadS hb)
      have hb := rfTailS hb hr1
      have h1_hp : v1 dvHeap = hpI + r.val := (hf1 _ (by decide) (by decide)).trans hhj
      obtain ⟨v2, rv2, e2, hr2, hv2_lt, hvv2, hf2⟩ := rfStoreVV R A u Dc hw1 h294
        dvHeap dvTmp7 (by decide) (by decide) oJ rv1 hv1_lt h1_hp hvv1 (rfHeadS hb)
      have hb := rfTailS hb hr2
      have h2_hp : v2 dvHeap = hpI + r.val := (rfFrReg hf2 hhr300 (by decide)).trans h1_hp
      obtain ⟨v3, rv3, e3, hr3, _, hvv3, hf3⟩ := rfAssignAddC R A u Dc hw1 h294
        dvHeap dvHeap 1 (by decide) oJ rv2 hv2_lt h2_hp hhr1_w (rfHeadL hb)
      have hfr03 : ∀ x, 32 ≤ x → x ∉ rfSideJBodyClobs → x ≠ hpI + r.val → v3 x = wJ x :=
        fun x hx hn hne => (hf3 x hx (rfNeOfNotMem (by decide) hn)).trans
          ((hf2 x hx hne).trans (hf1 x hx (rfNeOfNotMem (by decide) hn)))
      have h3_j : v3 dvJ = wJ dvJ :=
        hfr03 _ (by decide) (by decide) (rfNe300 (by decide) hhr300)
      have h3_b : v3 dvJBnd = wJ dvJBnd :=
        hfr03 _ (by decide) (by decide) (rfNe300 (by decide) hhr300)
      refine ⟨v3, rv3, hMemStmt_seq_eq hw1 hwJ e1 (hMemStmt_seq_eq hw1 hv1_lt e2 e3),
        rfTailL hb hr3, h3_j, h3_b, rfSubPredLe hq_le, ?_, ?_, ?_,
        fun r' hr' => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (by decide), h3_b, hbj]
      · rw [Function.update_self, hjj, hsub]
      · rw [Function.update_of_ne (by decide), hvv3, hsub, Nat.add_assoc]
      · rw [rfUpdHi (by decide) (rfGeAdd hhp300 _)]
        rw [hsub] at hr'
        by_cases hlt : r'.val < r.val
        · exact (hfr03 _ (rfGe32 (rfGeAdd hhp300 _))
            (rfNotMem300 rfSideJBody_lt300 (rfGeAdd hhp300 _))
            (Nat.ne_of_lt (Nat.add_lt_add_left hlt _))).trans (hrj r' hlt)
        · have heq : r' = r := Fin.ext (rfEqOfLtSucc hr' hlt)
          rw [heq]; exact (rfFrHeap hf3 (by decide) hhr300).trans hvv2
      · rw [hsub] at hrg
        obtain ⟨hne, hrg0⟩ := rfRgStep hrg
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        exact (hfr03 x hx (rfSubMem (by decide) hn) hne).trans (hkj x hx hn hrg0))
    hrem
  rcases hI0 with ⟨_, _, _, hhp', hrr', hk'⟩
  rw [Nat.sub_zero] at hhp' hrr' hk'
  exact ⟨wm', rem', hev, hr, hwm', hhp', fun r => hrr' r r.isLt, hk'⟩

private lemma rfSideILoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem sidePtr fineHdrPtr deg numA maxOldDeg maxFineLen hpV : ℕ)
    (arcIdxFn : Fin deg → Fin numA) (finePFn fineLenFn : Fin numA → ℕ)
    (fineElFn : ∀ c : Fin numA, Fin (fineLenFn c) → ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hsp : 0 < deg → 300 ≤ sidePtr ∧ sidePtr + 2 * deg ≤ hpV)
    (harc : ∀ i : Fin deg, wm (sidePtr + 2 * i.val) = (arcIdxFn i).val)
    (hFine : ∀ c : Fin numA,
      wm (fineHdrPtr + 2 * c.val) = finePFn c ∧
      wm (fineHdrPtr + 2 * c.val + 1) = fineLenFn c ∧
      (0 < fineLenFn c → 300 ≤ finePFn c ∧ finePFn c + fineLenFn c ≤ hpV) ∧
      ∀ k : Fin (fineLenFn c), wm (finePFn c + k.val) = fineElFn c k)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ hpV)
    (hhp300 : 300 ≤ hpV) (hDegLe : deg ≤ maxOldDeg) (hFineLe : ∀ c, fineLenFn c ≤ maxFineLen)
    (hDeg_half : maxOldDeg < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hHpEnd : hpV + ((List.finRange deg).map fun i =>
      (List.finRange (fineLenFn (arcIdxFn i))).map fun q =>
        fineElFn (arcIdxFn i) q).flatten.length < 2 ^ w)
    (hwh : wm dvWorkH = deg) (ht5 : wm dvTmp5 = sidePtr) (hwa : wm dvWorkA = fineHdrPtr)
    (hhp : wm dvHeap = hpV) (ha1 : wm dvAcc1 = 0)
    (hrem : 126 + maxOldDeg * buildRefineSideICost maxFineLen w ≤ rem) :
    let flat := ((List.finRange deg).map fun i =>
      (List.finRange (fineLenFn (arcIdxFn i))).map fun q =>
        fineElFn (arcIdxFn i) q).flatten
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvI dvIBnd (eC 0) (eV dvWorkH) rfSideIBody)
        wm om rem = some (wm', om, rem') ∧
      rem - (126 + maxOldDeg * buildRefineSideICost maxFineLen w) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvHeap = hpV + flat.length ∧ wm' dvAcc1 = flat.length ∧
      (∀ q : Fin flat.length, wm' (hpV + q.val) = flat[q.val]'q.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ rfSideILoopClobs →
        (x < hpV ∨ hpV + flat.length ≤ x) → wm' x = wm x) := by
  intro flat
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  let segs : Fin deg → List ℕ := fun i =>
    (List.finRange (fineLenFn (arcIdxFn i))).map fun q => fineElFn (arcIdxFn i) q
  let sLen : Fin deg → ℕ := fun i => (segs i).length
  have hflat_len : flat.length = finPrefixTake sLen deg :=
    list_flatten_finRange_len segs deg le_rfl
  have hhpV_w : hpV < 2 ^ w := rfLtOfAddLt hHpEnd
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun m wI =>
    m ≤ deg ∧ wI dvIBnd = deg ∧ wI dvI = deg - m ∧
    wI dvHeap = hpV + finPrefixTake sLen (deg - m) ∧
    wI dvAcc1 = finPrefixTake sLen (deg - m) ∧
    (∀ (iVal : ℕ) (hi : iVal < deg - m)
        (q : Fin (segs ⟨iVal, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩).length),
      wI (hpV + finPrefixTake sLen iVal + q.val) =
        (segs ⟨iVal, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩)[q.val]'q.isLt) ∧
    (∀ x, 32 ≤ x → x ∉ rfSideILoopClobs →
      (x < hpV ∨ hpV + finPrefixTake sLen (deg - m) ≤ x) → wI x = wm x)
  obtain ⟨wm', rem', hev, hr, hwm', hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvI dvIBnd dvWorkH (by decide) (by decide) (by decide) (by decide) (by decide)
    rfSideIBody rfSideIBody_noStoreOut (buildRefineSideICost maxFineLen w)
    (rfSideICost_ge maxFineLen w) om rem deg maxOldDeg hwm hwh hDegLe InvI
    (fun _ _ _ heq ⟨hm, hb, hi, hh, ha, hq, hk⟩ =>
      ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
        (heq _ (by decide)).symm.trans hh, (heq _ (by decide)).symm.trans ha,
        fun iv hiv q => (heq _ (rfGe32 (rfGeAdd2 hhp300 _ _))).symm.trans (hq iv hiv q),
        fun x hx hn hrg => (heq x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun w2 h2 => by
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, fun _ hi => by rw [Nat.sub_self] at hi; omega,
        fun x hx hn _ => ?_⟩
      · rw [h2 _ (by decide), Function.update_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hhp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), ha1, Nat.sub_self, finPrefixTake_zero]
      · rw [h2 x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hm, hb, hi, _⟩ => ⟨hb, hi, fun h0 => hi ▸ rfSubLt h0 hm⟩)
    (fun m wI oI rI hm_pos ⟨hm_le, hbi, hii, hhi, hai, hqi, hki⟩ hwI hrI => by
      let i : Fin deg := ⟨deg - m, rfSubLt hm_pos hm_le⟩
      let c : Fin numA := arcIdxFn i
      let fP := finePFn c
      let fLen := fineLenFn c
      let pref := finPrefixTake sLen i.val
      let hpI := hpV + pref
      have hsub : deg - (m - 1) = i.val + 1 := rfSubPred hm_pos hm_le
      have hseg_len : sLen i = fLen := by
        dsimp only [sLen, segs, fLen, c]; rw [List.length_map, List.length_finRange]
      have hsucc : finPrefixTake sLen (i.val + 1) = pref + fLen := by
        rw [finPrefixTake_succ sLen i.isLt, hseg_len]
      have hpref_le : pref + fLen ≤ flat.length := by
        rw [← hsucc, hflat_len]; exact finPrefixTake_mono sLen i.isLt
      have hhpI300 : 300 ≤ hpI := rfGeAdd hhp300 _
      have hhpV_le_I : hpV ≤ hpI := Nat.le_add_right _ _
      have hhpI_end_w : hpI + fLen < 2 ^ w := by
        dsimp only [hpI]; rw [Nat.add_assoc]; exact rfAddLt hHpEnd hpref_le
      have hI_mem : ∀ a, 300 ≤ a → a < hpV → wI a = wm a := fun a ha hlt =>
        hki a (rfGe32 ha) (rfNotMem300 rfSideILoop_lt300 ha) (Or.inl hlt)
      have hI_t5 : wI dvTmp5 = sidePtr :=
        (hki _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans ht5
      have hI_wa : wI dvWorkA = fineHdrPtr :=
        (hki _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans hwa
      obtain ⟨hsp300, hsp_end⟩ := hsp (Nat.zero_lt_of_lt i.isLt)
      have hspi300 : 300 ≤ sidePtr + 2 * i.val := rfGeAdd hsp300 _
      have hspi_lt : sidePtr + 2 * i.val < hpV := rfStrideLt0 i.isLt (by decide) hsp_end
      have hi_h : i.val < 2 ^ (w - 1) := lt_of_lt_of_le i.isLt hDegLe |>.trans hDeg_half
      have hc_h : c.val < 2 ^ (w - 1) := lt_trans c.isLt hNumA_half
      have hfh300 : 300 ≤ fineHdrPtr := h32_fh (Nat.zero_lt_of_lt c.isLt)
      have hfhc300 : 300 ≤ fineHdrPtr + 2 * c.val := rfGeAdd hfh300 _
      have hfhc0_lt : fineHdrPtr + 2 * c.val < hpV := rfStrideLt0 c.isLt (by decide) hFhEnd
      have hfhc1_lt : fineHdrPtr + 2 * c.val + 1 < hpV := rfStrideLt c.isLt (by decide) hFhEnd
      obtain ⟨hfp_c, hfl_c, hfp_bd, hfel_c⟩ := hFine c
      have hb := rfRemInit (rfSideISum hw maxFineLen) hrI
      obtain ⟨u1, ru1, e1, hr1, hu1, hv1, hf1⟩ := rfAssignLoadAddMul R A u Dc hw1 h294
        dvTmp1 dvTmp5 2 dvI (by decide) (by decide) oI rI hwI hI_t5 hii (by decide) hi_h
        (rfGe32 hspi300) (lt_trans hspi_lt hhpV_w)
        ((hI_mem _ hspi300 hspi_lt).trans (harc i)) (rfHeadS hb)
      have hb := rfTailS hb hr1
      obtain ⟨u2, ru2, e2, hr2, hu2, hv2, hf2⟩ := rfAssignAddMul R A u Dc hw1 h294
        dvTmp2 dvWorkA 2 dvTmp1 (by decide) (by decide) oI ru1 hu1
        ((hf1 _ (by decide) (by decide)).trans hI_wa) hv1 (by decide) hc_h
        (lt_trans hfhc0_lt hhpV_w) (rfHeadS hb)
      have hb := rfTailS hb hr2
      have h2_fp : u2 (fineHdrPtr + 2 * c.val) = fP :=
        (rfFrHeap hf2 (by decide) hfhc300).trans
          ((rfFrHeap hf1 (by decide) hfhc300).trans ((hI_mem _ hfhc300 hfhc0_lt).trans hfp_c))
      obtain ⟨u3, ru3, e3, hr3, hu3, hv3, hf3⟩ := rfAssignLoadV R A u Dc hw1 h294
        dvTmp4 dvTmp2 (by decide) oI ru2 hu2 hv2 (rfGe32 hfhc300) h2_fp (rfHeadS hb)
      have hb := rfTailS hb hr3
      have hfhc1_300 : 300 ≤ fineHdrPtr + 2 * c.val + 1 := rfGeAdd hfhc300 1
      have h3_fl : u3 (fineHdrPtr + 2 * c.val + 1) = fLen :=
        (rfFrHeap hf3 (by decide) hfhc1_300).trans ((rfFrHeap hf2 (by decide) hfhc1_300).trans
          ((rfFrHeap hf1 (by decide) hfhc1_300).trans ((hI_mem _ hfhc1_300 hfhc1_lt).trans hfl_c)))
      obtain ⟨u4, ru4, e4, hr4, hu4, hv4, hf4⟩ := rfAssignLoadAddC R A u Dc hw1 h294
        dvAux0 dvTmp2 1 (by decide) oI ru3 hu3
        ((hf3 _ (by decide) (by decide)).trans hv2) (rfGe32 hfhc1_300)
        (lt_trans hfhc1_lt hhpV_w) h3_fl (rfHeadS hb)
      have hb := rfTailS hb hr4
      have hfr04 : ∀ a, 32 ≤ a → a ∉ rfSideI04Clobs → u4 a = wI a := fun a ha hn =>
        (hf4 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
            ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
              (hf1 a ha (rfNeOfNotMem (by decide) hn))))
      obtain ⟨u5, ru5, e5, hr5, hu5, h5_hp, h5_el, hf5⟩ := rfSideJLoop R A u Dc hw
        oI ru4 fP fLen maxFineLen hpI (fineElFn c) hu4
        (fun hpos => let ⟨a, b⟩ := hfp_bd hpos; ⟨a, le_trans b hhpV_le_I⟩)
        (fun r => by
          obtain ⟨a, b⟩ := hfp_bd (Nat.zero_lt_of_lt r.isLt)
          have ha : 300 ≤ fP + r.val := rfGeAdd a _
          exact (hfr04 _ (rfGe32 ha) (rfNotMem300 rfSideI04_lt300 ha)).trans
            ((hI_mem _ ha (rfAddLtOfLe b r.isLt)).trans (hfel_c r)))
        hhpI300 hhpI_end_w (hFineLe c)
        ((hf4 _ (by decide) (by decide)).trans hv3) hv4
        ((hfr04 _ (by decide) (by decide)).trans hhi) (rfHeadS hb)
      have hb := rfTailS hb hr5
      have h5_a1 : u5 dvAcc1 = pref :=
        (hf5 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))).trans
          ((hfr04 _ (by decide) (by decide)).trans hai)
      have h5_a0 : u5 dvAux0 = fLen :=
        (hf5 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))).trans hv4
      have hpf_w : pref + fLen < 2 ^ w :=
        lt_of_le_of_lt (Nat.le_add_left _ hpV) (rfAddLt hHpEnd hpref_le)
      obtain ⟨u6, ru6, e6, hr6, _, hv6, hf6⟩ := rfAssignAddV R A u Dc hw1 h294
        dvAcc1 dvAcc1 dvAux0 (by decide) (by decide) oI ru5 hu5 h5_a1 h5_a0 hpf_w (rfHeadL hb)
      have hfr06 : ∀ x, 32 ≤ x → x ∉ rfSideIBodyClobs →
          (x < hpI ∨ hpI + fLen ≤ x) → u6 x = wI x := fun x hx hn hrg =>
        (hf6 x hx (rfNeOfNotMem (by decide) hn)).trans
          ((hf5 x hx (rfSubMem (by decide) hn) hrg).trans
            (hfr04 x hx (rfSubMem (by decide) hn)))
      have h6_i : u6 dvI = wI dvI :=
        hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))
      have h6_b : u6 dvIBnd = wI dvIBnd :=
        hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))
      have h6_hp : u6 dvHeap = hpV + (pref + fLen) :=
        ((hf6 _ (by decide) (by decide)).trans h5_hp).trans (Nat.add_assoc _ _ _)
      refine ⟨u6, ru6,
        hMemStmt_seq_eq hw1 hwI e1 (hMemStmt_seq_eq hw1 hu1 e2 (hMemStmt_seq_eq hw1 hu2 e3
          (hMemStmt_seq_eq hw1 hu3 e4 (hMemStmt_seq_eq hw1 hu4 e5 e6)))),
        rfTailL hb hr6, h6_i, h6_b, rfSubPredLe hm_le, ?_, ?_, ?_, ?_,
        fun iv hiv q => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (by decide), h6_b, hbi]
      · rw [Function.update_self, hii, hsub]
      · rw [Function.update_of_ne (by decide), h6_hp, hsub, hsucc]
      · rw [Function.update_of_ne (by decide), hv6, hsub, hsucc]
      · have ha300 : 300 ≤ hpV + finPrefixTake sLen iv + q.val := rfGeAdd2 hhp300 _ _
        rw [rfUpdHi (by decide) ha300]
        have hiv' : iv < i.val + 1 := hsub ▸ hiv
        by_cases hlt : iv < i.val
        · have hle_p : finPrefixTake sLen iv + sLen ⟨iv, lt_trans hlt i.isLt⟩ ≤ pref := by
            rw [← finPrefixTake_succ sLen (lt_trans hlt i.isLt)]
            exact finPrefixTake_mono sLen hlt
          have hq_lt : hpV + finPrefixTake sLen iv + q.val < hpI := by
            dsimp only [hpI]
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left (lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) hle_p) hpV
          exact (hfr06 _ (rfGe32 ha300) (rfNotMem300 rfSideIBody_lt300 ha300)
            (Or.inl hq_lt)).trans (hqi iv hlt q)
        · have heq : iv = i.val := rfEqOfLtSucc hiv' hlt
          subst heq
          have hq_fl : q.val < fLen := hseg_len ▸ q.isLt
          have h1 := (rfFrHeap hf6 (by decide) ha300).trans (h5_el ⟨q.val, hq_fl⟩)
          refine h1.trans ?_
          dsimp only [segs, c]
          rw [List.getElem_map, List.getElem_finRange]
          rfl
      · rw [hsub, hsucc] at hrg
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        have hrg1 : x < hpI ∨ hpI + fLen ≤ x :=
          rfRgWiden hhpV_le_I (by dsimp only [hpI]; rw [Nat.add_assoc]) hrg
        have hrg0 : x < hpV ∨ hpI ≤ x :=
          rfRgWiden le_rfl (by dsimp only [hpI]; rw [← Nat.add_assoc]; exact Nat.le_add_right _ _)
            hrg
        exact (hfr06 x hx (rfSubMem (by decide) hn) hrg1).trans (hki x hx hn hrg0))
    hrem
  rcases hI0 with ⟨_, _, _, hhp', ha1', hq', hk'⟩
  rw [Nat.sub_zero, ← hflat_len] at hhp' ha1' hk'
  refine ⟨wm', rem', hev, hr, hwm', hhp', ha1', fun q => ?_, hk'⟩
  obtain ⟨i0, m0, hm0, hq_eq⟩ :=
    fin_finPrefixTake_decomp sLen ⟨q.val, hflat_len ▸ q.isLt⟩
  have hget : flat[q.val]'q.isLt = (segs i0)[m0]'hm0 :=
    list_flatten_finRange_getElem segs deg le_rfl q.val (hflat_len ▸ q.isLt)
      i0.val i0.isLt m0 hm0 hq_eq
  have haddr : hpV + q.val = hpV + finPrefixTake sLen i0.val + m0 := by
    dsimp only at hq_eq; rw [hq_eq, Nat.add_assoc]
  rw [haddr, hget]
  exact hq' i0.val (by rw [Nat.sub_zero]; exact i0.isLt) ⟨m0, hm0⟩

lemma evalMemStmt_hBuildRefineSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrReg side : ℕ) (hside : side = 0 ∨ side = 1) (h32_hdr : 32 ≤ hdrReg ∧ hdrReg < 300)
    (hne_hdr : hdrReg ∉ buildRefineSideClobs ++ [dvWorkG, dvWorkA, dvP2])
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hdrPtr oldVTbl fineHdrPtr numV numA maxOldDeg maxFineLen hpStart : ℕ)
    (degFn : Fin numV → ℕ) (sidePtrFn : Fin numV → ℕ)
    (arcIdxFn : ∀ vIdx : Fin numV, Fin (degFn vIdx) → Fin numA)
    (finePFn : Fin numA → ℕ) (fineLenFn : Fin numA → ℕ)
    (fineElFn : ∀ c : Fin numA, Fin (fineLenFn c) → ℕ)
    (hOldV : ∀ vIdx : Fin numV,
      wm (oldVTbl + 5 * vIdx.val + side) = degFn vIdx ∧
      wm (oldVTbl + 5 * vIdx.val + 3 + side) = sidePtrFn vIdx ∧
      (0 < degFn vIdx → 300 ≤ sidePtrFn vIdx ∧ sidePtrFn vIdx + 2 * degFn vIdx ≤ hdrPtr) ∧
      ∀ i : Fin (degFn vIdx), wm (sidePtrFn vIdx + 2 * i.val) = (arcIdxFn vIdx i).val)
    (hFine : ∀ c : Fin numA,
      wm (fineHdrPtr + 2 * c.val) = finePFn c ∧
      wm (fineHdrPtr + 2 * c.val + 1) = fineLenFn c ∧
      (0 < fineLenFn c → 300 ≤ finePFn c ∧ finePFn c + fineLenFn c ≤ hdrPtr) ∧
      ∀ k : Fin (fineLenFn c), wm (finePFn c + k.val) = fineElFn c k)
    (h32_ov : 300 ≤ oldVTbl) (hOvEnd : oldVTbl + 5 * numV ≤ hdrPtr)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ hdrPtr)
    (h32_hd : 300 ≤ hdrPtr) (hHdEnd : hdrPtr + 2 * numV ≤ hpStart)
    (h32_hp : 300 ≤ hpStart)
    (hDegLe : ∀ vIdx, degFn vIdx ≤ maxOldDeg) (hFineLe : ∀ c, fineLenFn c ≤ maxFineLen)
    (hDeg_half : maxOldDeg < 2 ^ (w - 1)) (hFine_half : maxFineLen < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hHpEnd : hpStart + ∑ vIdx : Fin numV,
      ((List.finRange (degFn vIdx)).map fun i =>
        (List.finRange (fineLenFn (arcIdxFn vIdx i))).map fun k =>
          fineElFn (arcIdxFn vIdx i) k).flatten.length < 2 ^ w)
    (hP2 : wm dvP2 = numV) (hWG : wm dvWorkG = oldVTbl)
    (hWA : wm dvWorkA = fineHdrPtr) (hHdr : wm hdrReg = hdrPtr) (hHp : wm dvHeap = hpStart)
    {rem : ℕ} (hrem : buildRefineSideCost numV maxOldDeg maxFineLen w ≤ rem) :
    let vertFlat : Fin numV → List ℕ := fun vIdx =>
      ((List.finRange (degFn vIdx)).map fun i =>
        (List.finRange (fineLenFn (arcIdxFn vIdx i))).map fun k =>
          fineElFn (arcIdxFn vIdx i) k).flatten
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRefineSide hdrReg side) wm om rem = some (wm', om, rem') ∧
      rem - buildRefineSideCost numV maxOldDeg maxFineLen w ≤ rem' ∧
      wm' dvHeap = hpStart + ∑ vIdx : Fin numV, (vertFlat vIdx).length ∧
      (∀ vIdx : Fin numV, ∃ listPtr,
        wm' (hdrPtr + 2 * vIdx.val) = listPtr ∧
        wm' (hdrPtr + 2 * vIdx.val + 1) = (vertFlat vIdx).length ∧
        hpStart ≤ listPtr ∧ listPtr + (vertFlat vIdx).length ≤ wm' dvHeap ∧
        ∀ k : Fin (vertFlat vIdx).length, wm' (listPtr + k.val) = (vertFlat vIdx)[k.val]'k.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ buildRefineSideClobs → (x < hdrPtr ∨ hdrPtr + 2 * numV ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro vertFlat
  let _ := hFine_half
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hs_lt5 : side < 5 := by rcases hside with rfl | rfl <;> decide
  have h3s_lt5 : 3 + side < 5 := by rcases hside with rfl | rfl <;> decide
  have hhd_le_hp : hdrPtr ≤ hpStart := rfLeOfAddLe hHdEnd
  have hhpS_w : hpStart < 2 ^ w := rfLtOfAddLt hHpEnd
  have hhdr_not_cl : hdrReg ∉ buildRefineSideClobs := rfSubMem (by decide) hne_hdr
  let vLens : Fin numV → ℕ := fun k => (vertFlat k).length
  let InvV : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numV ∧ w0 dvVBnd = numV ∧ w0 dvV = numV - n ∧
    w0 dvHeap = hpStart + finPrefixTake vLens (numV - n) ∧
    (∀ k : Fin numV, k.val < numV - n → ∃ listPtr,
      w0 (hdrPtr + 2 * k.val) = listPtr ∧
      w0 (hdrPtr + 2 * k.val + 1) = (vertFlat k).length ∧
      hpStart ≤ listPtr ∧ listPtr + (vertFlat k).length ≤ hpStart + finPrefixTake vLens (numV - n) ∧
      ∀ q : Fin (vertFlat k).length, w0 (listPtr + q.val) = (vertFlat k)[q.val]'q.isLt) ∧
    (∀ x, 32 ≤ x → x ∉ buildRefineSideClobs → (x < hdrPtr ∨ hdrPtr + 2 * numV ≤ x) →
      (x < hpStart ∨ hpStart + finPrefixTake vLens (numV - n) ≤ x) → w0 x = wm x)
  have hbud := rfRemInit (rfSideSum numV maxOldDeg maxFineLen w) hrem
  obtain ⟨wm', rem', hev, hr, _, hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvV dvVBnd dvP2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (rfSideVBody hdrReg side) (rfSideVBody_noStoreOut hdrReg side)
    (buildRefineSideVCost maxOldDeg maxFineLen w) (rfSideVCost_ge maxOldDeg maxFineLen w)
    om rem numV numV hwm hP2 le_rfl InvV
    (fun _ _ _ heq ⟨hn, hb, hv, hh, hrows, hk⟩ =>
      ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hv,
        (heq _ (by decide)).symm.trans hh,
        fun k hk' =>
          let ⟨lp, h0, h1, hlo, hhi, hq⟩ := hrows k hk'
          ⟨lp, (heq _ (rfGe32 (rfGeAdd h32_hd _))).symm.trans h0,
            (heq _ (rfGe32 (rfGeAdd2 h32_hd _ _))).symm.trans h1, hlo, hhi,
            fun q => (heq _ (rfGe32 (rfGeAdd (le_trans h32_hp hlo) _))).symm.trans (hq q)⟩,
        fun x hx hn1 r1 r2 => (heq x hx).symm.trans (hk x hx hn1 r1 r2)⟩)
    (fun w2 h2 => by
      refine ⟨le_rfl, ?_, ?_, ?_, fun _ hk => by rw [Nat.sub_self] at hk; omega,
        fun x hx hn _ _ => ?_⟩
      · rw [h2 _ (by decide), Function.update_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hHp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
      · rw [h2 x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hn, hb, hv, _⟩ => ⟨hb, hv, fun h0 => hv ▸ rfSubLt h0 hn⟩)
    (fun n w0 o0 r0 hn_pos ⟨hn_le, hbv, hv, hh, hrows, hkeep⟩ hw0 hr0 => by
      let k : Fin numV := ⟨numV - n, rfSubLt hn_pos hn_le⟩
      let pref := finPrefixTake vLens k.val
      let hpV := hpStart + pref
      let deg := degFn k
      let sidePtr := sidePtrFn k
      have hsub : numV - (n - 1) = k.val + 1 := rfSubPred hn_pos hn_le
      have hsucc : finPrefixTake vLens (k.val + 1) = pref + (vertFlat k).length :=
        finPrefixTake_succ vLens k.isLt
      have hpref_le : pref + (vertFlat k).length ≤ ∑ j : Fin numV, vLens j :=
        hsucc ▸ finPrefixTake_le vLens (k.val + 1)
      have hhpV300 : 300 ≤ hpV := rfGeAdd h32_hp _
      have hhpS_le_V : hpStart ≤ hpV := Nat.le_add_right _ _
      have hhd_le_V : hdrPtr ≤ hpV := le_trans hhd_le_hp hhpS_le_V
      have hhpV_end_w : hpV + (vertFlat k).length < 2 ^ w := by
        dsimp only [hpV]; rw [Nat.add_assoc]; exact rfAddLt hHpEnd hpref_le
      have hpres0 : ∀ a, 32 ≤ a → a ∉ buildRefineSideClobs → a < hdrPtr → w0 a = wm a :=
        fun a ha hn hlt => hkeep a ha hn (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt hhd_le_hp))
      have h0_mem : ∀ a, 300 ≤ a → a < hdrPtr → w0 a = wm a := fun a ha hlt =>
        hpres0 a (rfGe32 ha) (rfNotMem300 rfSideClobs_lt300 ha) hlt
      have h0_wg : w0 dvWorkG = oldVTbl :=
        (hpres0 _ (by decide) (by decide) (rfLt300 (by decide) h32_hd)).trans hWG
      have h0_wa : w0 dvWorkA = fineHdrPtr :=
        (hpres0 _ (by decide) (by decide) (rfLt300 (by decide) h32_hd)).trans hWA
      have h0_hdr : w0 hdrReg = hdrPtr :=
        (hpres0 _ h32_hdr.1 hhdr_not_cl (rfLt300 h32_hdr.2 h32_hd)).trans hHdr
      have hk_h : k.val < 2 ^ (w - 1) := lt_trans k.isLt hNumV_half
      have hovk300 : 300 ≤ oldVTbl + 5 * k.val := rfGeAdd h32_ov _
      have hovk_lt : oldVTbl + 5 * k.val < hdrPtr := rfStrideLt0 k.isLt (by decide) hOvEnd
      have hovs_lt : oldVTbl + 5 * k.val + side < hdrPtr := rfStrideLt k.isLt hs_lt5 hOvEnd
      have hov3s_lt : oldVTbl + 5 * k.val + (3 + side) < hdrPtr :=
        rfStrideLt k.isLt h3s_lt5 hOvEnd
      have hhd_w : hdrPtr < 2 ^ w := lt_of_le_of_lt hhd_le_hp hhpS_w
      obtain ⟨hdeg_k, hsp_k, hsp_bd, harc_k⟩ := hOldV k
      have hb := rfRemInit (rfSideVSum hw maxOldDeg maxFineLen) hr0
      obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := rfAssignAddMul R A u Dc hw1 h294
        dvTmp6 dvWorkG 5 dvV (by decide) (by decide) o0 r0 hw0 h0_wg hv (by decide) hk_h
        (lt_trans hovk_lt hhd_w) (rfHeadS hb)
      have hb := rfTailS hb hr1
      have hovs300 : 300 ≤ oldVTbl + 5 * k.val + side := rfGeAdd hovk300 _
      obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := rfAssignLoadAddC R A u Dc hw1 h294
        dvWorkH dvTmp6 side (by decide) o0 r1 hw1' hv1 (rfGe32 hovs300)
        (lt_trans hovs_lt hhd_w)
        ((rfFrHeap hf1 (by decide) hovs300).trans ((h0_mem _ hovs300 hovs_lt).trans hdeg_k))
        (rfHeadS hb)
      have hb := rfTailS hb hr2
      have hov3s300 : 300 ≤ oldVTbl + 5 * k.val + (3 + side) := rfGeAdd hovk300 _
      have h2_sp : w2 (oldVTbl + 5 * k.val + (3 + side)) = sidePtr :=
        (rfFrHeap hf2 (by decide) hov3s300).trans ((rfFrHeap hf1 (by decide) hov3s300).trans
          ((h0_mem _ hov3s300 hov3s_lt).trans (by rw [← Nat.add_assoc]; exact hsp_k)))
      obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := rfAssignLoadAddC R A u Dc hw1 h294
        dvTmp5 dvTmp6 (3 + side) (by decide) o0 r2 hw2'
        ((hf2 _ (by decide) (by decide)).trans hv1) (rfGe32 hov3s300)
        (lt_trans hov3s_lt hhd_w) h2_sp (rfHeadS hb)
      have hb := rfTailS hb hr3
      have h3_hp : w3 dvHeap = hpV :=
        (hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans
          ((hf1 _ (by decide) (by decide)).trans hh))
      obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := rfAssignV R A u Dc hw1 h294
        dvTmp3 dvHeap (by decide) o0 r3 hw3' h3_hp (rfHeadS hb)
      have hb := rfTailS hb hr4
      obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := rfAssignC R A u Dc hw1
        dvAcc1 0 o0 r4 hw4' (Nat.two_pow_pos w) (rfHeadS hb)
      have hb := rfTailS hb hr5
      have hfr05 : ∀ a, 32 ≤ a → a ∉ rfSideV05Clobs → w5 a = w0 a := fun a ha hn =>
        (hf5 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf4 a ha (rfNeOfNotMem (by decide) hn)).trans
            ((hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
              ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
                (hf1 a ha (rfNeOfNotMem (by decide) hn)))))
      have h5_mem : ∀ a, 300 ≤ a → a < hdrPtr → w5 a = wm a := fun a ha hlt =>
        (hfr05 a (rfGe32 ha) (rfNotMem300 rfSideV05_lt300 ha)).trans (h0_mem a ha hlt)
      obtain ⟨w6, r6, e6, hr6, hw6', h6_hp, h6_a1, h6_q, hf6⟩ := rfSideILoop R A u Dc hw
        o0 r5 sidePtr fineHdrPtr deg numA maxOldDeg maxFineLen hpV
        (arcIdxFn k) finePFn fineLenFn fineElFn hw5'
        (fun hpos => let ⟨a, b⟩ := hsp_bd hpos; ⟨a, le_trans b hhd_le_V⟩)
        (fun i => by
          obtain ⟨a, b⟩ := hsp_bd (Nat.zero_lt_of_lt i.isLt)
          exact (h5_mem _ (rfGeAdd a _) (rfStrideLt0 i.isLt (by decide) b)).trans (harc_k i))
        (fun c => by
          have hfh := h32_fh (Nat.zero_lt_of_lt c.isLt)
          obtain ⟨fp, fl, fbd, fel⟩ := hFine c
          refine ⟨(h5_mem _ (rfGeAdd hfh _) (rfStrideLt0 c.isLt (by decide) hFhEnd)).trans fp,
            (h5_mem _ (rfGeAdd2 hfh _ _) (rfStrideLt c.isLt (by decide) hFhEnd)).trans fl,
            fun hpos => let ⟨a, b⟩ := fbd hpos; ⟨a, le_trans b hhd_le_V⟩,
            fun q => by
              obtain ⟨a, b⟩ := fbd (Nat.zero_lt_of_lt q.isLt)
              exact (h5_mem _ (rfGeAdd a _) (rfAddLtOfLe b q.isLt)).trans (fel q)⟩)
        h32_fh (le_trans hFhEnd hhd_le_V) hhpV300 (hDegLe k) hFineLe hDeg_half hNumA_half
        hhpV_end_w
        ((hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
          ((hf3 _ (by decide) (by decide)).trans hv2)))
        ((hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3))
        ((hfr05 _ (by decide) (by decide)).trans h0_wa)
        ((hfr05 _ (by decide) (by decide)).trans hh) hv5 (rfHeadS hb)
      have hb := rfTailS hb hr6
      have h6_hdr : w6 hdrReg = hdrPtr :=
        (hf6 _ h32_hdr.1 (rfSubMem (by decide) hhdr_not_cl)
          (Or.inl (rfLt300 h32_hdr.2 hhpV300))).trans
          ((hfr05 _ h32_hdr.1 (rfSubMem (by decide) hhdr_not_cl)).trans h0_hdr)
      have h6_v : w6 dvV = k.val :=
        (hf6 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpV300))).trans
          ((hfr05 _ (by decide) (by decide)).trans hv)
      have h6_t3 : w6 dvTmp3 = hpV :=
        (hf6 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpV300))).trans
          ((hf5 _ (by decide) (by decide)).trans hv4)
      have hhdk_le : hdrPtr + 2 * k.val + 2 ≤ hpStart := rfStrideLe k.isLt hHdEnd
      have hhdk1_w : hdrPtr + 2 * k.val + 1 < 2 ^ w :=
        lt_trans (rfStrideLt k.isLt (by decide) hHdEnd) hhpS_w
      obtain ⟨w7, r7, e7, hr7, h7_0, h7_1, hf7⟩ := rfStorePairAddMul R A u Dc hw
        hdrReg h32_hdr o0 r6 hw6' h32_hd hk_h hhdk1_w h6_hdr h6_v h6_t3 h6_a1 (rfHeadL hb)
      have hfr07 : ∀ a, 32 ≤ a → a ∉ rfSideVBodyClobs →
          (a < hdrPtr + 2 * k.val ∨ hdrPtr + 2 * k.val + 2 ≤ a) →
          (a < hpV ∨ hpV + (vertFlat k).length ≤ a) → w7 a = w0 a := fun a ha hn r1 r2 =>
        (hf7 a ha r1).trans ((hf6 a ha (rfSubMem (by decide) hn) r2).trans
          (hfr05 a ha (rfSubMem (by decide) hn)))
      have hhdk300 : 300 ≤ hdrPtr + 2 * k.val := rfGeAdd h32_hd _
      have h7_v : w7 dvV = w0 dvV :=
        hfr07 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhdk300))
          (Or.inl (rfLt300 (by decide) hhpV300))
      have h7_b : w7 dvVBnd = w0 dvVBnd :=
        hfr07 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhdk300))
          (Or.inl (rfLt300 (by decide) hhpV300))
      have h7_hp : w7 dvHeap = hpStart + (pref + (vertFlat k).length) :=
        ((rfFrRegRg hf7 hhdk300 (by decide)).trans h6_hp).trans (Nat.add_assoc _ _ _)
      refine ⟨w7, r7,
        hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3
          (hMemStmt_seq_eq hw1 hw3' e4 (hMemStmt_seq_eq hw1 hw4' e5
            (hMemStmt_seq_eq hw1 hw5' e6 e7))))),
        rfTailL hb hr7, h7_v, h7_b, rfSubPredLe hn_le, ?_, ?_, ?_,
        fun k' hk' => ?_, fun x hx hn r1 r2 => ?_⟩
      · rw [Function.update_of_ne (by decide), h7_b, hbv]
      · rw [Function.update_self, hv, hsub]
      · rw [Function.update_of_ne (by decide), h7_hp, hsub, hsucc]
      · rw [hsub] at hk' ⊢; rw [hsucc]
        have hk'0_300 : 300 ≤ hdrPtr + 2 * k'.val := rfGeAdd h32_hd _
        have hk'1_300 : 300 ≤ hdrPtr + 2 * k'.val + 1 := rfGeAdd hk'0_300 1
        by_cases hlt : k'.val < k.val
        · obtain ⟨lp, hlp0, hlp1, hlo, hhi, hq⟩ := hrows k' hlt
          have h0_lt : hdrPtr + 2 * k'.val < hdrPtr + 2 * k.val :=
            rfStridePrev (d := 0) hlt (by decide)
          have h1_lt : hdrPtr + 2 * k'.val + 1 < hdrPtr + 2 * k.val :=
            rfStridePrev hlt (by decide)
          have hhdk_le_V : hdrPtr + 2 * k.val ≤ hpV :=
            le_trans (rfLeOfAddLe hhdk_le) hhpS_le_V
          refine ⟨lp, ?_, ?_, hlo,
            le_trans hhi (Nat.add_le_add_left (Nat.le_add_right _ _) _), fun q => ?_⟩
          · rw [rfUpdHi (by decide) hk'0_300]
            exact (hfr07 _ (rfGe32 hk'0_300) (rfNotMem300 rfSideVBody_lt300 hk'0_300)
              (Or.inl h0_lt) (Or.inl (lt_of_lt_of_le h0_lt hhdk_le_V))).trans hlp0
          · rw [rfUpdHi (by decide) hk'1_300]
            exact (hfr07 _ (rfGe32 hk'1_300) (rfNotMem300 rfSideVBody_lt300 hk'1_300)
              (Or.inl h1_lt) (Or.inl (lt_of_lt_of_le h1_lt hhdk_le_V))).trans hlp1
          · have hlpq300 : 300 ≤ lp + q.val := rfGeAdd (le_trans h32_hp hlo) _
            rw [rfUpdHi (by decide) hlpq300]
            exact (hfr07 _ (rfGe32 hlpq300) (rfNotMem300 rfSideVBody_lt300 hlpq300)
              (Or.inr (rfGeAdd (le_trans hhdk_le hlo) _))
              (Or.inl (rfAddLtOfLe hhi q.isLt))).trans (hq q)
        · have heq : k' = k := Fin.ext (rfEqOfLtSucc hk' hlt)
          subst heq
          refine ⟨hpV, ?_, ?_, hhpS_le_V, by dsimp only [hpV]; rw [Nat.add_assoc], fun q => ?_⟩
          · rw [rfUpdHi (by decide) hhdk300]; exact h7_0
          · rw [rfUpdHi (by decide) (rfGeAdd hhdk300 1)]; exact h7_1
          · have hq300 : 300 ≤ hpV + q.val := rfGeAdd hhpV300 _
            rw [rfUpdHi (by decide) hq300]
            exact (hf7 _ (rfGe32 hq300)
              (Or.inr (rfGeAdd (le_trans hhdk_le hhpS_le_V) _))).trans (h6_q q)
      · rw [hsub, hsucc] at r2
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        have r1' : x < hdrPtr + 2 * k.val ∨ hdrPtr + 2 * k.val + 2 ≤ x :=
          rfRgWiden (Nat.le_add_right _ _) (rfStrideLe k.isLt le_rfl) r1
        have r2' : x < hpV ∨ hpV + (vertFlat k).length ≤ x :=
          rfRgWiden hhpS_le_V (by dsimp only [hpV]; rw [Nat.add_assoc]) r2
        have r20 : x < hpStart ∨ hpV ≤ x :=
          rfRgWiden le_rfl (by dsimp only [hpV]; rw [← Nat.add_assoc]; exact Nat.le_add_right _ _)
            r2
        exact (hfr07 x hx (rfSubMem (by decide) hn) r1' r2').trans (hkeep x hx hn r1 r20))
    (rfHeadL hbud)
  rcases hI0 with ⟨_, _, _, hhp', hrows', hfr'⟩
  rw [Nat.sub_zero] at hhp' hrows' hfr'
  have hhp_full : wm' dvHeap = hpStart + ∑ vIdx : Fin numV, (vertFlat vIdx).length := by
    rw [hhp', finPrefixTake_full]
  refine ⟨wm', rem', hev, rfTailL hbud hr, hhp_full, fun vIdx => ?_,
    fun x hx hn r1 r2 => hfr' x hx hn r1 (hhp' ▸ r2)⟩
  obtain ⟨lp, h0, h1, hlo, hhi, hq⟩ := hrows' vIdx vIdx.isLt
  exact ⟨lp, h0, h1, hlo, hhp'.symm ▸ hhi, hq⟩

/-! ##### Correctness of `hBuildRefineCopySide` -/

private def rfCopyJ03Clobs : List ℕ := [dvTmp4, dvTmp7, dvTmp8]
private def rfCopyJBodyClobs : List ℕ :=
  [dvTmp4, dvTmp7, dvTmp8, dvOpX, dvHeap, dvAcc1, dvAcc2]
private def rfCopyJLoopClobs : List ℕ := [dvJ, dvJBnd] ++ rfCopyJBodyClobs
private def rfCopyI05Clobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvAux0, dvAcc1]
private def rfCopyIBodyClobs : List ℕ := rfCopyI05Clobs ++ rfCopyJLoopClobs
private def rfCopyILoopClobs : List ℕ := [dvI, dvIBnd] ++ rfCopyIBodyClobs
private def rfCopy02Clobs : List ℕ := [dvWorkH, dvTmp5]

private lemma rfCopyJBody_lt300 : ∀ x ∈ rfCopyJBodyClobs, x < 300 := by decide
private lemma rfCopyJLoop_lt300 : ∀ x ∈ rfCopyJLoopClobs, x < 300 := by decide
private lemma rfCopyI05_lt300 : ∀ x ∈ rfCopyI05Clobs, x < 300 := by decide
private lemma rfCopyIBody_lt300 : ∀ x ∈ rfCopyIBodyClobs, x < 300 := by decide
private lemma rfCopyILoop_lt300 : ∀ x ∈ rfCopyILoopClobs, x < 300 := by decide
private lemma rfCopy02_lt300 : ∀ x ∈ rfCopy02Clobs, x < 300 := by decide
private lemma rfCopyClobs_lt300 : ∀ x ∈ buildRefineCopySideClobs, x < 300 := by decide

private lemma rfCopyJCost_ge (w : ℕ) : 174 ≤ buildRefineCopyJCost w := by
  dsimp only [buildRefineCopyJCost]; omega
private lemma rfCopyJSum {w : ℕ} (hw : 9 ≤ w) :
    144 + ((66 * w + 294) + ((66 * w + 294) + (114 + (354 + (108 + (114 + 108)))))) ≤
      buildRefineCopyJCost w - 174 := by
  dsimp only [buildRefineCopyJCost]; omega
private lemma rfCopyICost_ge (m w : ℕ) : 174 ≤ buildRefineCopyICost m w := by
  dsimp only [buildRefineCopyICost]; omega
private lemma rfCopyISum (m w : ℕ) :
    (66 * w + 234) + ((66 * w + 294) + ((66 * w + 234) + ((66 * w + 294) +
      (42 + (126 + m * buildRefineCopyJCost w))))) ≤ buildRefineCopyICost m w - 174 := by
  dsimp only [buildRefineCopyICost]; omega
private lemma rfCopySideSum (d m w : ℕ) :
    138 + (138 + (126 + d * buildRefineCopyICost m w)) ≤ buildRefineCopySideCost d m w := by
  dsimp only [buildRefineCopySideCost]; omega

private lemma rfCopyJLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (side : ℕ) (hside2 : side < 2)
    {wm : ℕ → ℕ} (om : ℕ → ℕ)
    (rem fP fLen maxFineLen oldO arcInPtr naoP numA' hpI cntI : ℕ)
    (elFn : Fin fLen → Fin numA') (widthFn tgtFn : Fin numA' → ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hfp : 0 < fLen → 300 ≤ fP ∧ fP + fLen ≤ hpI)
    (hel : ∀ q : Fin fLen, wm (fP + q.val) = (elFn q).val)
    (hArcW : ∀ e : Fin numA', wm (arcInPtr + 3 * e.val + 2) = widthFn e)
    (hTgt : ∀ e : Fin numA', wm (naoP + 2 * e.val + side) = tgtFn e)
    (h32_ai : 0 < numA' → 300 ≤ arcInPtr) (hAiEnd : arcInPtr + 3 * numA' ≤ hpI)
    (h32_nao : 0 < numA' → 300 ≤ naoP) (hNaoEnd : naoP + 2 * numA' ≤ hpI)
    (hhp300 : 300 ≤ hpI) (hfl_le : fLen ≤ maxFineLen) (hNumA'_half : numA' < 2 ^ (w - 1))
    (hOffEnd : oldO + ∑ q : Fin fLen, widthFn (elFn q) < 2 ^ w)
    (hhp_w : hpI + 3 * fLen < 2 ^ w) (hcnt_w : cntI + fLen < 2 ^ w)
    (ht2 : wm dvTmp2 = oldO) (ht3 : wm dvTmp3 = fP) (ha0 : wm dvAux0 = fLen)
    (hwc : wm dvWorkC = arcInPtr) (hwe : wm dvWorkE = naoP)
    (hhp : wm dvHeap = hpI) (ha1 : wm dvAcc1 = 0) (ha2 : wm dvAcc2 = cntI)
    (hrem : 126 + maxFineLen * buildRefineCopyJCost w ≤ rem) :
    let wLens : Fin fLen → ℕ := fun q => widthFn (elFn q)
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (rfCopyJBody side))
        wm om rem = some (wm', om, rem') ∧
      rem - (126 + maxFineLen * buildRefineCopyJCost w) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvHeap = hpI + 3 * fLen ∧ wm' dvAcc2 = cntI + fLen ∧
      (∀ q : Fin fLen,
        wm' (hpI + 3 * q.val) = oldO + finPrefixTake wLens q.val ∧
        wm' (hpI + 3 * q.val + 1) = tgtFn (elFn q) ∧
        wm' (hpI + 3 * q.val + 2) = widthFn (elFn q)) ∧
      (∀ x, 32 ≤ x → x ∉ rfCopyJLoopClobs →
        (x < hpI ∨ hpI + 3 * fLen ≤ x) → wm' x = wm x) := by
  intro wLens
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hhpI_w : hpI < 2 ^ w := rfLtOfAddLt hhp_w
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun r wJ =>
    r ≤ fLen ∧ wJ dvJBnd = fLen ∧ wJ dvJ = fLen - r ∧
    wJ dvHeap = hpI + 3 * (fLen - r) ∧
    wJ dvAcc1 = finPrefixTake wLens (fLen - r) ∧
    wJ dvAcc2 = cntI + (fLen - r) ∧
    (∀ q : Fin fLen, q.val < fLen - r →
      wJ (hpI + 3 * q.val) = oldO + finPrefixTake wLens q.val ∧
      wJ (hpI + 3 * q.val + 1) = tgtFn (elFn q) ∧
      wJ (hpI + 3 * q.val + 2) = widthFn (elFn q)) ∧
    (∀ x, 32 ≤ x → x ∉ rfCopyJLoopClobs →
      (x < hpI ∨ hpI + 3 * (fLen - r) ≤ x) → wJ x = wm x)
  obtain ⟨wm', rem', hev, hr, hwm', hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (rfCopyJBody side) (rfCopyJBody_noStoreOut side)
    (buildRefineCopyJCost w) (rfCopyJCost_ge w) om rem fLen maxFineLen hwm ha0 hfl_le InvJ
    (fun _ _ _ heq ⟨hr', hb, hj, hh, ha1', ha2', hq, hk⟩ =>
      ⟨hr', (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hj,
        (heq _ (by decide)).symm.trans hh, (heq _ (by decide)).symm.trans ha1',
        (heq _ (by decide)).symm.trans ha2',
        fun q hq' =>
          let ⟨a, b, c⟩ := hq q hq'
          ⟨(heq _ (rfGe32 (rfGeAdd hhp300 _))).symm.trans a,
            (heq _ (rfGe32 (rfGeAdd2 hhp300 _ _))).symm.trans b,
            (heq _ (rfGe32 (rfGeAdd2 hhp300 _ _))).symm.trans c⟩,
        fun x hx hn hrg => (heq x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun w2 h2 => by
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, fun _ hq => by rw [Nat.sub_self] at hq; omega,
        fun x hx hn _ => ?_⟩
      · rw [h2 _ (by decide), Function.update_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hhp, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), ha1, Nat.sub_self, finPrefixTake_zero]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), ha2, Nat.sub_self, Nat.add_zero]
      · rw [h2 x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hr', hb, hj, _⟩ => ⟨hb, hj, fun h0 => hj ▸ rfSubLt h0 hr'⟩)
    (fun r wJ oJ rJ hr_pos ⟨hr_le, hbj, hjj, hhj, ha1j, ha2j, hqj, hkj⟩ hwJ hrJ => by
      let q : Fin fLen := ⟨fLen - r, rfSubLt hr_pos hr_le⟩
      let e : Fin numA' := elFn q
      have hsub : fLen - (r - 1) = q.val + 1 := rfSubPred hr_pos hr_le
      have hsucc : finPrefixTake wLens (q.val + 1) = finPrefixTake wLens q.val + widthFn e :=
        finPrefixTake_succ wLens q.isLt
      have hw_le : finPrefixTake wLens q.val + widthFn e ≤ ∑ k : Fin fLen, wLens k :=
        hsucc ▸ finPrefixTake_le wLens (q.val + 1)
      have hoff_w : oldO + (finPrefixTake wLens q.val + widthFn e) < 2 ^ w :=
        rfAddLt hOffEnd hw_le
      have hJ_mem : ∀ a, 300 ≤ a → a < hpI → wJ a = wm a := fun a ha hlt =>
        hkj a (rfGe32 ha) (rfNotMem300 rfCopyJLoop_lt300 ha) (Or.inl hlt)
      have hj_t3 : wJ dvTmp3 = fP :=
        (hkj _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans ht3
      have hj_t2 : wJ dvTmp2 = oldO :=
        (hkj _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans ht2
      have hj_wc : wJ dvWorkC = arcInPtr :=
        (hkj _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans hwc
      have hj_we : wJ dvWorkE = naoP :=
        (hkj _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhp300))).trans hwe
      obtain ⟨hfp300, hfp_end⟩ := hfp (Nat.zero_lt_of_lt q.isLt)
      have hfq300 : 300 ≤ fP + q.val := rfGeAdd hfp300 _
      have hfq_lt : fP + q.val < hpI := rfAddLtOfLe hfp_end q.isLt
      have he_pos : 0 < numA' := Nat.zero_lt_of_lt e.isLt
      have he_h : e.val < 2 ^ (w - 1) := lt_trans e.isLt hNumA'_half
      have hai300 : 300 ≤ arcInPtr + 3 * e.val + 2 := rfGeAdd2 (h32_ai he_pos) _ _
      have hai_lt : arcInPtr + 3 * e.val + 2 < hpI := rfStrideLt e.isLt (by decide) hAiEnd
      have hna300 : 300 ≤ naoP + 2 * e.val + side := rfGeAdd2 (h32_nao he_pos) _ _
      have hna_lt : naoP + 2 * e.val + side < hpI := rfStrideLt e.isLt hside2 hNaoEnd
      have hhq300 : 300 ≤ hpI + 3 * q.val := rfGeAdd hhp300 _
      have hhq3_w : hpI + 3 * q.val + 3 < 2 ^ w :=
        lt_of_le_of_lt (rfStrideLe q.isLt le_rfl) hhp_w
      have hcq1_w : cntI + q.val + 1 < 2 ^ w := by
        rw [Nat.add_assoc]; exact rfAddLt hcnt_w q.isLt
      have hb := rfRemInit (rfCopyJSum hw) hrJ
      obtain ⟨v1, rv1, e1, hr1, hv1_lt, hvv1, hf1⟩ := rfAssignLoadAddV R A u Dc hw1 h294
        dvTmp4 dvTmp3 dvJ (by decide) (by decide) oJ rJ hwJ hj_t3 hjj (rfGe32 hfq300)
        (lt_trans hfq_lt hhpI_w) ((hJ_mem _ hfq300 hfq_lt).trans (hel q)) (rfHeadS hb)
      have hb := rfTailS hb hr1
      obtain ⟨v2, rv2, e2, hr2, hv2_lt, hvv2, hf2⟩ := rfAssignLoadAddMulC R A u Dc hw1 h294
        dvTmp7 dvWorkC 3 dvTmp4 2 (by decide) (by decide) oJ rv1 hv1_lt
        ((hf1 _ (by decide) (by decide)).trans hj_wc) hvv1 (by decide) he_h
        (rfGe32 hai300) (lt_trans hai_lt hhpI_w)
        ((rfFrHeap hf1 (by decide) hai300).trans ((hJ_mem _ hai300 hai_lt).trans (hArcW e)))
        (rfHeadS hb)
      have hb := rfTailS hb hr2
      obtain ⟨v3, rv3, e3, hr3, hv3_lt, hvv3, hf3⟩ := rfAssignLoadAddMulC R A u Dc hw1 h294
        dvTmp8 dvWorkE 2 dvTmp4 side (by decide) (by decide) oJ rv2 hv2_lt
        ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hj_we))
        ((hf2 _ (by decide) (by decide)).trans hvv1) (by decide) he_h
        (rfGe32 hna300) (lt_trans hna_lt hhpI_w)
        ((rfFrHeap hf2 (by decide) hna300).trans ((rfFrHeap hf1 (by decide) hna300).trans
          ((hJ_mem _ hna300 hna_lt).trans (hTgt e)))) (rfHeadS hb)
      have hb := rfTailS hb hr3
      have hfr03 : ∀ a, 32 ≤ a → a ∉ rfCopyJ03Clobs → v3 a = wJ a := fun a ha hn =>
        (hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
            (hf1 a ha (rfNeOfNotMem (by decide) hn)))
      have h3_a1 : v3 dvAcc1 = finPrefixTake wLens q.val :=
        (hfr03 _ (by decide) (by decide)).trans ha1j
      obtain ⟨v4, rv4, e4, hr4, hv4_lt, hvv4, hf4⟩ := rfAssignAddV R A u Dc hw1 h294
        dvOpX dvTmp2 dvAcc1 (by decide) (by decide) oJ rv3 hv3_lt
        ((hfr03 _ (by decide) (by decide)).trans hj_t2) h3_a1
        (rfAddLt hoff_w (Nat.le_add_right _ _)) (rfHeadS hb)
      have hb := rfTailS hb hr4
      have h4_hp : v4 dvHeap = hpI + 3 * q.val :=
        (hf4 _ (by decide) (by decide)).trans ((hfr03 _ (by decide) (by decide)).trans hhj)
      have h4_t7 : v4 dvTmp7 = widthFn e :=
        (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans hvv2)
      obtain ⟨v5, rv5, e5, hr5, hv5_lt, hv5_0, hv5_1, hv5_2, hf5⟩ :=
        rfStoreTripleVVV R A u Dc hw dvHeap dvOpX dvTmp8 dvTmp7
          (by decide) (by decide) (by decide) (by decide) oJ rv4 hv4_lt hhq300
          (rfAddLt hhq3_w (by decide)) h4_hp hvv4
          ((hf4 _ (by decide) (by decide)).trans hvv3) h4_t7 (rfHeadS hb)
      have hb := rfTailS hb hr5
      obtain ⟨v6, rv6, e6, hr6, hv6_lt, hvv6, hf6⟩ := rfAssignAddC R A u Dc hw1 h294
        dvHeap dvHeap 3 (by decide) oJ rv5 hv5_lt
        ((rfFrRegRg hf5 hhq300 (by decide)).trans h4_hp) hhq3_w (rfHeadS hb)
      have hb := rfTailS hb hr6
      have h6_a1 : v6 dvAcc1 = finPrefixTake wLens q.val :=
        (hf6 _ (by decide) (by decide)).trans ((rfFrRegRg hf5 hhq300 (by decide)).trans
          ((hf4 _ (by decide) (by decide)).trans h3_a1))
      have h6_t7 : v6 dvTmp7 = widthFn e :=
        (hf6 _ (by decide) (by decide)).trans ((rfFrRegRg hf5 hhq300 (by decide)).trans h4_t7)
      obtain ⟨v7, rv7, e7, hr7, hv7_lt, hvv7, hf7⟩ := rfAssignAddV R A u Dc hw1 h294
        dvAcc1 dvAcc1 dvTmp7 (by decide) (by decide) oJ rv6 hv6_lt h6_a1 h6_t7
        (lt_of_le_of_lt (Nat.le_add_left _ oldO) hoff_w) (rfHeadS hb)
      have hb := rfTailS hb hr7
      have h7_a2 : v7 dvAcc2 = cntI + q.val :=
        (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans
          ((rfFrRegRg hf5 hhq300 (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
            ((hfr03 _ (by decide) (by decide)).trans ha2j))))
      obtain ⟨v8, rv8, e8, hr8, _, hvv8, hf8⟩ := rfAssignAddC R A u Dc hw1 h294
        dvAcc2 dvAcc2 1 (by decide) oJ rv7 hv7_lt h7_a2 hcq1_w (rfHeadL hb)
      have hfr08 : ∀ x, 32 ≤ x → x ∉ rfCopyJBodyClobs →
          (x < hpI + 3 * q.val ∨ hpI + 3 * q.val + 3 ≤ x) → v8 x = wJ x := fun x hx hn hrg =>
        (hf8 x hx (rfNeOfNotMem (by decide) hn)).trans
          ((hf7 x hx (rfNeOfNotMem (by decide) hn)).trans
            ((hf6 x hx (rfNeOfNotMem (by decide) hn)).trans
              ((hf5 x hx hrg).trans
                ((hf4 x hx (rfNeOfNotMem (by decide) hn)).trans
                  (hfr03 x hx (rfSubMem (by decide) hn))))))
      have h8_j : v8 dvJ = wJ dvJ :=
        hfr08 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhq300))
      have h8_b : v8 dvJBnd = wJ dvJBnd :=
        hfr08 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhq300))
      have h8_hp : v8 dvHeap = hpI + 3 * (q.val + 1) :=
        ((hf8 _ (by decide) (by decide)).trans
          ((hf7 _ (by decide) (by decide)).trans hvv6)).trans (rfMulStep hpI 3 q.val)
      have h8_a1 : v8 dvAcc1 = finPrefixTake wLens q.val + widthFn e :=
        (hf8 _ (by decide) (by decide)).trans hvv7
      refine ⟨v8, rv8,
        hMemStmt_seq_eq hw1 hwJ e1 (hMemStmt_seq_eq hw1 hv1_lt e2 (hMemStmt_seq_eq hw1 hv2_lt e3
          (hMemStmt_seq_eq hw1 hv3_lt e4 (hMemStmt_seq_eq hw1 hv4_lt e5
            (hMemStmt_seq_eq hw1 hv5_lt e6 (hMemStmt_seq_eq hw1 hv6_lt e7 e8)))))),
        rfTailL hb hr8, h8_j, h8_b, rfSubPredLe hr_le, ?_, ?_, ?_, ?_, ?_,
        fun q' hq' => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (by decide), h8_b, hbj]
      · rw [Function.update_self, hjj, hsub]
      · rw [Function.update_of_ne (by decide), h8_hp, hsub]
      · rw [Function.update_of_ne (by decide), h8_a1, hsub, hsucc]
      · rw [Function.update_of_ne (by decide), hvv8, hsub, Nat.add_assoc]
      · rw [hsub] at hq'
        have hq'0 : 300 ≤ hpI + 3 * q'.val := rfGeAdd hhp300 _
        rw [rfUpdHi (by decide) hq'0, rfUpdHi (by decide) (rfGeAdd hq'0 1),
          rfUpdHi (by decide) (rfGeAdd hq'0 2)]
        by_cases hlt : q'.val < q.val
        · have hm : ∀ d, d < 3 → v8 (hpI + 3 * q'.val + d) = wJ (hpI + 3 * q'.val + d) :=
            fun d hd => hfr08 _ (rfGe32 (rfGeAdd hq'0 d))
              (rfNotMem300 rfCopyJBody_lt300 (rfGeAdd hq'0 d))
              (Or.inl (rfStridePrev hlt hd))
          obtain ⟨a, b, c⟩ := hqj q' hlt
          exact ⟨(hm 0 (by decide)).trans a, (hm 1 (by decide)).trans b,
            (hm 2 (by decide)).trans c⟩
        · have heq : q' = q := Fin.ext (rfEqOfLtSucc hq' hlt)
          subst heq
          have hm : ∀ d, v8 (hpI + 3 * q.val + d) = v5 (hpI + 3 * q.val + d) := fun d =>
            let hd := rfGeAdd hhq300 d
            (rfFrHeap hf8 (by decide) hd).trans
              ((rfFrHeap hf7 (by decide) hd).trans (rfFrHeap hf6 (by decide) hd))
          exact ⟨(hm 0).trans hv5_0, (hm 1).trans hv5_1, (hm 2).trans hv5_2⟩
      · rw [hsub] at hrg
        obtain ⟨hrg1, hrg0⟩ := rfRgStride hrg
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        exact (hfr08 x hx (rfSubMem (by decide) hn) hrg1).trans (hkj x hx hn hrg0))
    hrem
  rcases hI0 with ⟨_, _, _, hhp', _, ha2', hq', hk'⟩
  rw [Nat.sub_zero] at hhp' ha2' hq' hk'
  exact ⟨wm', rem', hev, hr, hwm', hhp', ha2', fun q => hq' q q.isLt, hk'⟩

lemma evalMemStmt_hBuildRefineCopySide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (side : ℕ) (hside : side = 0 ∨ side = 1)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (vRowPtr fineHdrPtr arcInPtr naoP hpStart cnt0 deg numA numA' maxOldDeg maxFineLen : ℕ)
    (sidePtr : ℕ) (arcIdxFn : Fin deg → Fin numA) (oldOffFn : Fin deg → ℕ)
    (finePFn : Fin numA → ℕ) (fineLenFn : Fin numA → ℕ)
    (fineElFn : ∀ c : Fin numA, Fin (fineLenFn c) → Fin numA')
    (widthFn : Fin numA' → ℕ) (tgtFn : Fin numA' → ℕ)
    (hRow : wm (vRowPtr + side) = deg ∧ wm (vRowPtr + 3 + side) = sidePtr ∧
      (0 < deg → 300 ≤ sidePtr ∧ sidePtr + 2 * deg ≤ hpStart) ∧
      ∀ i : Fin deg,
        wm (sidePtr + 2 * i.val) = (arcIdxFn i).val ∧
        wm (sidePtr + 2 * i.val + 1) = oldOffFn i)
    (hFine : ∀ c : Fin numA,
      wm (fineHdrPtr + 2 * c.val) = finePFn c ∧
      wm (fineHdrPtr + 2 * c.val + 1) = fineLenFn c ∧
      (0 < fineLenFn c → 300 ≤ finePFn c ∧ finePFn c + fineLenFn c ≤ hpStart) ∧
      ∀ k : Fin (fineLenFn c), wm (finePFn c + k.val) = (fineElFn c k).val)
    (hArcW : ∀ e : Fin numA', wm (arcInPtr + 3 * e.val + 2) = widthFn e)
    (hTgt : ∀ e : Fin numA', wm (naoP + 2 * e.val + side) = tgtFn e)
    (h32_vr : 300 ≤ vRowPtr) (hVrEnd : vRowPtr + 5 ≤ hpStart)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ hpStart)
    (h32_ai : 0 < numA' → 300 ≤ arcInPtr) (hAiEnd : arcInPtr + 3 * numA' ≤ hpStart)
    (h32_nao : 0 < numA' → 300 ≤ naoP) (hNaoEnd : naoP + 2 * numA' ≤ hpStart)
    (h32_hp : 300 ≤ hpStart)
    (hDegLe : deg ≤ maxOldDeg) (hFineLe : ∀ c, fineLenFn c ≤ maxFineLen)
    (hDeg_half : maxOldDeg < 2 ^ (w - 1)) (hFine_half : maxFineLen < 2 ^ (w - 1))
    (hNumA_half : numA < 2 ^ (w - 1)) (hNumA'_half : numA' < 2 ^ (w - 1))
    (hOffEnd : ∀ i : Fin deg,
      oldOffFn i + ∑ k : Fin (fineLenFn (arcIdxFn i)),
        widthFn (fineElFn (arcIdxFn i) k) < 2 ^ w)
    (hHpEnd : hpStart + 3 * ∑ i : Fin deg, fineLenFn (arcIdxFn i) < 2 ^ w)
    (hCntEnd : cnt0 + ∑ i : Fin deg, fineLenFn (arcIdxFn i) < 2 ^ w)
    (hT6 : wm dvTmp6 = vRowPtr) (hWA : wm dvWorkA = fineHdrPtr) (hWC : wm dvWorkC = arcInPtr)
    (hWE : wm dvWorkE = naoP) (hHp : wm dvHeap = hpStart) (hA2 : wm dvAcc2 = cnt0)
    {rem : ℕ} (hrem : buildRefineCopySideCost maxOldDeg maxFineLen w ≤ rem) :
    let segs : Fin deg → List (ℕ × ℕ × ℕ) := fun i =>
      (List.finRange (fineLenFn (arcIdxFn i))).map fun k =>
        let c := arcIdxFn i
        let e := fineElFn c k
        (oldOffFn i + finPrefixTake (fun q => widthFn (fineElFn c q)) k.val, tgtFn e, widthFn e)
    let cpFlat := ((List.finRange deg).map fun i => segs i).flatten
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRefineCopySide side) wm om rem = some (wm', om, rem') ∧
      rem - buildRefineCopySideCost maxOldDeg maxFineLen w ≤ rem' ∧
      wm' dvHeap = hpStart + 3 * cpFlat.length ∧
      wm' dvAcc2 = cnt0 + cpFlat.length ∧
      (∀ q : Fin cpFlat.length,
        let r := cpFlat[q.val]'q.isLt
        wm' (hpStart + 3 * q.val) = r.1 ∧
        wm' (hpStart + 3 * q.val + 1) = r.2.1 ∧
        wm' (hpStart + 3 * q.val + 2) = r.2.2) ∧
      (∀ x, 32 ≤ x → x ∉ buildRefineCopySideClobs →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro segs cpFlat
  let _ := hFine_half
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hs_lt2 : side < 2 := by rcases hside with rfl | rfl <;> decide
  have hs_lt5 : side < 5 := by rcases hside with rfl | rfl <;> decide
  have h3s_lt5 : 3 + side < 5 := by rcases hside with rfl | rfl <;> decide
  have hhpS_w : hpStart < 2 ^ w := rfLtOfAddLt hHpEnd
  obtain ⟨hdeg_v, hsp_v, hsp_bd, harc_v⟩ := hRow
  have hbud := rfRemInit (rfCopySideSum maxOldDeg maxFineLen w) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1', hv1, hf1⟩ := rfAssignLoadAddC R A u Dc hw1 h294
    dvWorkH dvTmp6 side (by decide) om rem hwm hT6 (rfGe32 (rfGeAdd h32_vr _))
    (lt_trans (rfAddLtOfLe hVrEnd hs_lt5) hhpS_w) hdeg_v (rfHeadS hbud)
  have hbud := rfTailS hbud hr1
  have hvr3s300 : 300 ≤ vRowPtr + (3 + side) := rfGeAdd h32_vr _
  have h1_sp : w1 (vRowPtr + (3 + side)) = sidePtr :=
    (rfFrHeap hf1 (by decide) hvr3s300).trans (by rw [← Nat.add_assoc]; exact hsp_v)
  obtain ⟨w2, r2, ev2, hr2, hw2', hv2, hf2⟩ := rfAssignLoadAddC R A u Dc hw1 h294
    dvTmp5 dvTmp6 (3 + side) (by decide) om r1 hw1'
    ((hf1 _ (by decide) (by decide)).trans hT6) (rfGe32 hvr3s300)
    (lt_trans (rfAddLtOfLe hVrEnd h3s_lt5) hhpS_w) h1_sp (rfHeadS hbud)
  have hbud := rfTailS hbud hr2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ rfCopy02Clobs → w2 a = wm a := fun a ha hn =>
    (hf2 a ha (rfNeOfNotMem (by decide) hn)).trans (hf1 a ha (rfNeOfNotMem (by decide) hn))
  have h2_mem : ∀ a, 300 ≤ a → w2 a = wm a := fun a ha =>
    hfr02 a (rfGe32 ha) (rfNotMem300 rfCopy02_lt300 ha)
  have h2_wh : w2 dvWorkH = deg := (hf2 _ (by decide) (by decide)).trans hv1
  have h2_wa : w2 dvWorkA = fineHdrPtr := (hfr02 _ (by decide) (by decide)).trans hWA
  have h2_wc : w2 dvWorkC = arcInPtr := (hfr02 _ (by decide) (by decide)).trans hWC
  have h2_we : w2 dvWorkE = naoP := (hfr02 _ (by decide) (by decide)).trans hWE
  have h2_hp : w2 dvHeap = hpStart := (hfr02 _ (by decide) (by decide)).trans hHp
  have h2_a2 : w2 dvAcc2 = cnt0 := (hfr02 _ (by decide) (by decide)).trans hA2
  let sLen : Fin deg → ℕ := fun i => (segs i).length
  have hflat_len : cpFlat.length = finPrefixTake sLen deg :=
    list_flatten_finRange_len segs deg le_rfl
  have hflat_sum : cpFlat.length = ∑ i : Fin deg, fineLenFn (arcIdxFn i) := by
    rw [hflat_len, finPrefixTake_full]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [sLen, segs]; rw [List.length_map, List.length_finRange]
  have hHpEnd' : hpStart + 3 * cpFlat.length < 2 ^ w := hflat_sum.symm ▸ hHpEnd
  have hCntEnd' : cnt0 + cpFlat.length < 2 ^ w := hflat_sum.symm ▸ hCntEnd
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun m w0 =>
    m ≤ deg ∧ w0 dvIBnd = deg ∧ w0 dvI = deg - m ∧
    w0 dvHeap = hpStart + 3 * finPrefixTake sLen (deg - m) ∧
    w0 dvAcc2 = cnt0 + finPrefixTake sLen (deg - m) ∧
    (∀ (iv : ℕ) (hi : iv < deg - m)
        (k : Fin (segs ⟨iv, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩).length),
      let r := (segs ⟨iv, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩)[k.val]'k.isLt
      w0 (hpStart + 3 * (finPrefixTake sLen iv + k.val)) = r.1 ∧
      w0 (hpStart + 3 * (finPrefixTake sLen iv + k.val) + 1) = r.2.1 ∧
      w0 (hpStart + 3 * (finPrefixTake sLen iv + k.val) + 2) = r.2.2) ∧
    (∀ x, 32 ≤ x → x ∉ rfCopyILoopClobs →
      (x < hpStart ∨ hpStart + 3 * finPrefixTake sLen (deg - m) ≤ x) → w0 x = w2 x)
  obtain ⟨w3, r3, ev3, hr3, _, hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvI dvIBnd dvWorkH (by decide) (by decide) (by decide) (by decide) (by decide)
    (rfCopyIBody side) (rfCopyIBody_noStoreOut side)
    (buildRefineCopyICost maxFineLen w) (rfCopyICost_ge maxFineLen w)
    om r2 deg maxOldDeg hw2' h2_wh hDegLe InvI
    (fun _ _ _ heq ⟨hm, hb, hi, hh, ha2, hrows, hk⟩ =>
      ⟨hm, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
        (heq _ (by decide)).symm.trans hh, (heq _ (by decide)).symm.trans ha2,
        fun iv hiv k =>
          let ⟨a, b, c⟩ := hrows iv hiv k
          ⟨(heq _ (rfGe32 (rfGeAdd h32_hp _))).symm.trans a,
            (heq _ (rfGe32 (rfGeAdd2 h32_hp _ _))).symm.trans b,
            (heq _ (rfGe32 (rfGeAdd2 h32_hp _ _))).symm.trans c⟩,
        fun x hx hn hrg => (heq x hx).symm.trans (hk x hx hn hrg)⟩)
    (fun wA hA => by
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, fun _ hi => by rw [Nat.sub_self] at hi; omega,
        fun x hx hn _ => ?_⟩
      · rw [hA _ (by decide), Function.update_self]
      · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [hA _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h2_hp, Nat.sub_self, finPrefixTake_zero,
          Nat.mul_zero, Nat.add_zero]
      · rw [hA _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), h2_a2, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
      · rw [hA x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hm, hb, hi, _⟩ => ⟨hb, hi, fun h0 => hi ▸ rfSubLt h0 hm⟩)
    (fun m w0 o0 r0 hm_pos ⟨hm_le, hbi, hii, hh, ha2, hrows, hkeep⟩ hw0 hr0 => by
      let i : Fin deg := ⟨deg - m, rfSubLt hm_pos hm_le⟩
      let c : Fin numA := arcIdxFn i
      let oldO := oldOffFn i
      let fP := finePFn c
      let fLen := fineLenFn c
      let pref := finPrefixTake sLen i.val
      let hpI := hpStart + 3 * pref
      let cntI := cnt0 + pref
      have hsub : deg - (m - 1) = i.val + 1 := rfSubPred hm_pos hm_le
      have hseg_len : sLen i = fLen := by
        dsimp only [sLen, segs, fLen, c]; rw [List.length_map, List.length_finRange]
      have hsucc : finPrefixTake sLen (i.val + 1) = pref + fLen := by
        rw [finPrefixTake_succ sLen i.isLt, hseg_len]
      have hpref_le : pref + fLen ≤ cpFlat.length := by
        rw [← hsucc, hflat_len]; exact finPrefixTake_mono sLen i.isLt
      have hhpI300 : 300 ≤ hpI := rfGeAdd h32_hp _
      have hhpS_le_I : hpStart ≤ hpI := Nat.le_add_right _ _
      have hhpI_end_w : hpI + 3 * fLen < 2 ^ w := by
        dsimp only [hpI]; rw [rfMulD3]
        exact rfAddLt hHpEnd' (Nat.mul_le_mul_left 3 hpref_le)
      have hcntI_end_w : cntI + fLen < 2 ^ w := by
        dsimp only [cntI]; rw [Nat.add_assoc]; exact rfAddLt hCntEnd' hpref_le
      have h0_mem : ∀ a, 300 ≤ a → a < hpStart → w0 a = wm a := fun a ha hlt =>
        (hkeep a (rfGe32 ha) (rfNotMem300 rfCopyILoop_lt300 ha) (Or.inl hlt)).trans (h2_mem a ha)
      have h0_t5 : w0 dvTmp5 = sidePtr :=
        (hkeep _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) h32_hp))).trans hv2
      have h0_wa : w0 dvWorkA = fineHdrPtr :=
        (hkeep _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) h32_hp))).trans h2_wa
      have h0_wc : w0 dvWorkC = arcInPtr :=
        (hkeep _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) h32_hp))).trans h2_wc
      have h0_we : w0 dvWorkE = naoP :=
        (hkeep _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) h32_hp))).trans h2_we
      obtain ⟨hsp300, hsp_end⟩ := hsp_bd (Nat.zero_lt_of_lt i.isLt)
      have hspi0_300 : 300 ≤ sidePtr + 2 * i.val := rfGeAdd hsp300 _
      have hspi1_300 : 300 ≤ sidePtr + 2 * i.val + 1 := rfGeAdd hspi0_300 1
      have hspi0_lt : sidePtr + 2 * i.val < hpStart := rfStrideLt0 i.isLt (by decide) hsp_end
      have hspi1_lt : sidePtr + 2 * i.val + 1 < hpStart := rfStrideLt i.isLt (by decide) hsp_end
      have hi_h : i.val < 2 ^ (w - 1) := (lt_of_lt_of_le i.isLt hDegLe).trans hDeg_half
      have hc_h : c.val < 2 ^ (w - 1) := lt_trans c.isLt hNumA_half
      have hfh300 : 300 ≤ fineHdrPtr := h32_fh (Nat.zero_lt_of_lt c.isLt)
      have hfhc0_300 : 300 ≤ fineHdrPtr + 2 * c.val := rfGeAdd hfh300 _
      have hfhc1_300 : 300 ≤ fineHdrPtr + 2 * c.val + 1 := rfGeAdd hfhc0_300 1
      have hfhc0_lt : fineHdrPtr + 2 * c.val < hpStart := rfStrideLt0 c.isLt (by decide) hFhEnd
      have hfhc1_lt : fineHdrPtr + 2 * c.val + 1 < hpStart := rfStrideLt c.isLt (by decide) hFhEnd
      obtain ⟨hfp_c, hfl_c, hfp_bd, hfel_c⟩ := hFine c
      have hb := rfRemInit (rfCopyISum maxFineLen w) hr0
      obtain ⟨u1, ru1, e1, hr1', hu1, hv1', hf1'⟩ := rfAssignLoadAddMul R A u Dc hw1 h294
        dvTmp1 dvTmp5 2 dvI (by decide) (by decide) o0 r0 hw0 h0_t5 hii (by decide) hi_h
        (rfGe32 hspi0_300) (lt_trans hspi0_lt hhpS_w)
        ((h0_mem _ hspi0_300 hspi0_lt).trans (harc_v i).1) (rfHeadS hb)
      have hb := rfTailS hb hr1'
      obtain ⟨u2, ru2, e2, hr2', hu2, hv2', hf2'⟩ := rfAssignLoadAddMulC R A u Dc hw1 h294
        dvTmp2 dvTmp5 2 dvI 1 (by decide) (by decide) o0 ru1 hu1
        ((hf1' _ (by decide) (by decide)).trans h0_t5)
        ((hf1' _ (by decide) (by decide)).trans hii) (by decide) hi_h
        (rfGe32 hspi1_300) (lt_trans hspi1_lt hhpS_w)
        ((rfFrHeap hf1' (by decide) hspi1_300).trans
          ((h0_mem _ hspi1_300 hspi1_lt).trans (harc_v i).2)) (rfHeadS hb)
      have hb := rfTailS hb hr2'
      have h2_wa' : u2 dvWorkA = fineHdrPtr :=
        (hf2' _ (by decide) (by decide)).trans ((hf1' _ (by decide) (by decide)).trans h0_wa)
      have h2_t1' : u2 dvTmp1 = c.val := (hf2' _ (by decide) (by decide)).trans hv1'
      obtain ⟨u3, ru3, e3, hr3', hu3, hv3', hf3'⟩ := rfAssignLoadAddMul R A u Dc hw1 h294
        dvTmp3 dvWorkA 2 dvTmp1 (by decide) (by decide) o0 ru2 hu2 h2_wa' h2_t1'
        (by decide) hc_h (rfGe32 hfhc0_300) (lt_trans hfhc0_lt hhpS_w)
        ((rfFrHeap hf2' (by decide) hfhc0_300).trans ((rfFrHeap hf1' (by decide) hfhc0_300).trans
          ((h0_mem _ hfhc0_300 hfhc0_lt).trans hfp_c))) (rfHeadS hb)
      have hb := rfTailS hb hr3'
      obtain ⟨u4, ru4, e4, hr4', hu4, hv4', hf4'⟩ := rfAssignLoadAddMulC R A u Dc hw1 h294
        dvAux0 dvWorkA 2 dvTmp1 1 (by decide) (by decide) o0 ru3 hu3
        ((hf3' _ (by decide) (by decide)).trans h2_wa')
        ((hf3' _ (by decide) (by decide)).trans h2_t1') (by decide) hc_h
        (rfGe32 hfhc1_300) (lt_trans hfhc1_lt hhpS_w)
        ((rfFrHeap hf3' (by decide) hfhc1_300).trans ((rfFrHeap hf2' (by decide) hfhc1_300).trans
          ((rfFrHeap hf1' (by decide) hfhc1_300).trans
            ((h0_mem _ hfhc1_300 hfhc1_lt).trans hfl_c)))) (rfHeadS hb)
      have hb := rfTailS hb hr4'
      obtain ⟨u5, ru5, e5, hr5', hu5, hv5', hf5'⟩ := rfAssignC R A u Dc hw1
        dvAcc1 0 o0 ru4 hu4 (Nat.two_pow_pos w) (rfHeadS hb)
      have hb := rfTailS hb hr5'
      have hfr05 : ∀ a, 32 ≤ a → a ∉ rfCopyI05Clobs → u5 a = w0 a := fun a ha hn =>
        (hf5' a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf4' a ha (rfNeOfNotMem (by decide) hn)).trans
            ((hf3' a ha (rfNeOfNotMem (by decide) hn)).trans
              ((hf2' a ha (rfNeOfNotMem (by decide) hn)).trans
                (hf1' a ha (rfNeOfNotMem (by decide) hn)))))
      have h5_mem : ∀ a, 300 ≤ a → a < hpStart → u5 a = wm a := fun a ha hlt =>
        (hfr05 a (rfGe32 ha) (rfNotMem300 rfCopyI05_lt300 ha)).trans (h0_mem a ha hlt)
      obtain ⟨u6, ru6, e6, hr6', _, h6_hp, h6_a2, h6_q, hf6'⟩ := rfCopyJLoop R A u Dc hw
        side hs_lt2 o0 ru5 fP fLen maxFineLen oldO arcInPtr naoP numA' hpI cntI
        (fineElFn c) widthFn tgtFn hu5
        (fun hpos => let ⟨a, b⟩ := hfp_bd hpos; ⟨a, le_trans b hhpS_le_I⟩)
        (fun q => by
          obtain ⟨a, b⟩ := hfp_bd (Nat.zero_lt_of_lt q.isLt)
          exact (h5_mem _ (rfGeAdd a _) (rfAddLtOfLe b q.isLt)).trans (hfel_c q))
        (fun e => (h5_mem _ (rfGeAdd2 (h32_ai (Nat.zero_lt_of_lt e.isLt)) _ _)
          (rfStrideLt e.isLt (by decide) hAiEnd)).trans (hArcW e))
        (fun e => (h5_mem _ (rfGeAdd2 (h32_nao (Nat.zero_lt_of_lt e.isLt)) _ _)
          (rfStrideLt e.isLt hs_lt2 hNaoEnd)).trans (hTgt e))
        h32_ai (le_trans hAiEnd hhpS_le_I) h32_nao (le_trans hNaoEnd hhpS_le_I)
        hhpI300 (hFineLe c) hNumA'_half (hOffEnd i) hhpI_end_w hcntI_end_w
        ((hf5' _ (by decide) (by decide)).trans ((hf4' _ (by decide) (by decide)).trans
          ((hf3' _ (by decide) (by decide)).trans hv2')))
        ((hf5' _ (by decide) (by decide)).trans ((hf4' _ (by decide) (by decide)).trans hv3'))
        ((hf5' _ (by decide) (by decide)).trans hv4')
        ((hfr05 _ (by decide) (by decide)).trans h0_wc)
        ((hfr05 _ (by decide) (by decide)).trans h0_we)
        ((hfr05 _ (by decide) (by decide)).trans hh) hv5'
        ((hfr05 _ (by decide) (by decide)).trans ha2) (rfHeadL hb)
      have hfr06 : ∀ x, 32 ≤ x → x ∉ rfCopyIBodyClobs →
          (x < hpI ∨ hpI + 3 * fLen ≤ x) → u6 x = w0 x := fun x hx hn hrg =>
        (hf6' x hx (rfSubMem (by decide) hn) hrg).trans (hfr05 x hx (rfSubMem (by decide) hn))
      have h6_i : u6 dvI = w0 dvI :=
        hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))
      have h6_b : u6 dvIBnd = w0 dvIBnd :=
        hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hhpI300))
      refine ⟨u6, ru6,
        hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 hu1 e2 (hMemStmt_seq_eq hw1 hu2 e3
          (hMemStmt_seq_eq hw1 hu3 e4 (hMemStmt_seq_eq hw1 hu4 e5 e6)))),
        rfTailL hb hr6', h6_i, h6_b, rfSubPredLe hm_le, ?_, ?_, ?_, ?_,
        fun iv hiv k => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (by decide), h6_b, hbi]
      · rw [Function.update_self, hii, hsub]
      · rw [Function.update_of_ne (by decide), h6_hp, hsub, hsucc]
        exact rfMulD3 hpStart pref fLen
      · rw [Function.update_of_ne (by decide), h6_a2, hsub, hsucc]
        exact Nat.add_assoc cnt0 pref fLen
      · have ha0 : 300 ≤ hpStart + 3 * (finPrefixTake sLen iv + k.val) := rfGeAdd h32_hp _
        dsimp only
        rw [rfUpdHi (by decide) ha0, rfUpdHi (by decide) (rfGeAdd ha0 1),
          rfUpdHi (by decide) (rfGeAdd ha0 2)]
        have hiv' : iv < i.val + 1 := hsub ▸ hiv
        by_cases hlt : iv < i.val
        · have hle_p : finPrefixTake sLen iv + sLen ⟨iv, lt_trans hlt i.isLt⟩ ≤ pref := by
            rw [← finPrefixTake_succ sLen (lt_trans hlt i.isLt)]
            exact finPrefixTake_mono sLen hlt
          have hpk_lt : finPrefixTake sLen iv + k.val < pref :=
            lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hle_p
          have hm : ∀ d, d < 3 →
              u6 (hpStart + 3 * (finPrefixTake sLen iv + k.val) + d) =
                w0 (hpStart + 3 * (finPrefixTake sLen iv + k.val) + d) := fun d hd =>
            hfr06 _ (rfGe32 (rfGeAdd ha0 d)) (rfNotMem300 rfCopyIBody_lt300 (rfGeAdd ha0 d))
              (Or.inl (rfStridePrev hpk_lt hd))
          obtain ⟨a, b, c'⟩ := hrows iv hlt k
          exact ⟨(hm 0 (by decide)).trans a, (hm 1 (by decide)).trans b,
            (hm 2 (by decide)).trans c'⟩
        · have heq : iv = i.val := rfEqOfLtSucc hiv' hlt
          subst heq
          have hk_fl : k.val < fLen := hseg_len ▸ k.isLt
          have haddr : hpStart + 3 * (pref + k.val) = hpI + 3 * k.val :=
            (rfMulD3 hpStart pref k.val).symm
          have hget : (segs i)[k.val]'k.isLt =
              (oldO + finPrefixTake (fun q => widthFn (fineElFn c q)) k.val,
                tgtFn (fineElFn c ⟨k.val, hk_fl⟩), widthFn (fineElFn c ⟨k.val, hk_fl⟩)) := by
            dsimp only [segs, c, oldO]
            rw [List.getElem_map, List.getElem_finRange]
            rfl
          change u6 (hpStart + 3 * (pref + k.val)) = ((segs i)[k.val]'k.isLt).1 ∧
            u6 (hpStart + 3 * (pref + k.val) + 1) = ((segs i)[k.val]'k.isLt).2.1 ∧
            u6 (hpStart + 3 * (pref + k.val) + 2) = ((segs i)[k.val]'k.isLt).2.2
          rw [haddr, hget]
          exact h6_q ⟨k.val, hk_fl⟩
      · rw [hsub, hsucc] at hrg
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        have hrg1 : x < hpI ∨ hpI + 3 * fLen ≤ x :=
          rfRgWiden hhpS_le_I (by dsimp only [hpI]; rw [rfMulD3]) hrg
        have hrg0 : x < hpStart ∨ hpI ≤ x :=
          rfRgWiden le_rfl (by dsimp only [hpI]; rw [← rfMulD3]; exact Nat.le_add_right _ _) hrg
        exact (hfr06 x hx (rfSubMem (by decide) hn) hrg1).trans (hkeep x hx hn hrg0))
    (rfHeadL hbud)
  rcases hI0 with ⟨_, _, _, h3_hp, h3_a2, h3_rows, h3_fr⟩
  rw [Nat.sub_zero, ← hflat_len] at h3_hp h3_a2 h3_fr
  refine ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1' ev2 ev3),
    rfTailL hbud hr3, h3_hp, h3_a2, fun q => ?_, fun x hx hn hrg => ?_⟩
  · obtain ⟨i0, m0, hm0, hq_eq⟩ :=
      fin_finPrefixTake_decomp sLen ⟨q.val, hflat_len ▸ q.isLt⟩
    have hget : cpFlat[q.val]'q.isLt = (segs i0)[m0]'hm0 :=
      list_flatten_finRange_getElem segs deg le_rfl q.val (hflat_len ▸ q.isLt)
        i0.val i0.isLt m0 hm0 hq_eq
    dsimp only at hq_eq ⊢
    rw [hget, hq_eq]
    exact h3_rows i0.val (by rw [Nat.sub_zero]; exact i0.isLt) ⟨m0, hm0⟩
  · exact (h3_fr x hx (rfSubMem (by decide) hn) (h3_hp ▸ hrg)).trans
      (hfr02 x hx (rfSubMem (by decide) hn))

/-! ##### Correctness of `hBuildRefine` -/

private def rfProClobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvWorkG, dvWorkB, dvWorkC, dvHeap]
private def rfMid1Clobs : List ℕ := [dvWorkA, dvWorkB, dvWorkC]
private def rfMid2Clobs : List ℕ := [dvWorkA, dvWorkC, dvWorkG, dvP1, dvHeap]
private def rfDesc04Clobs : List ℕ := [dvTmp6, dvChArrPtr, dvHeap, dvAcc2]
private def rfDescBodyClobs : List ℕ :=
  [dvTmp6, dvChArrPtr, dvHeap, dvAcc2, dvTmp8] ++ buildRefineCopySideClobs
private def rfDescLoopClobs : List ℕ := [dvV, dvVBnd] ++ rfDescBodyClobs
private def rfEpi02Clobs : List ℕ := [dvP0, dvWorkD]

private lemma rfPro_lt300 : ∀ x ∈ rfProClobs, x < 300 := by decide
private lemma rfMid1_lt300 : ∀ x ∈ rfMid1Clobs, x < 300 := by decide
private lemma rfMid2_lt300 : ∀ x ∈ rfMid2Clobs, x < 300 := by decide
private lemma rfDesc04_lt300 : ∀ x ∈ rfDesc04Clobs, x < 300 := by decide
private lemma rfDescBody_lt300 : ∀ x ∈ rfDescBodyClobs, x < 300 := by decide
private lemma rfDescLoop_lt300 : ∀ x ∈ rfDescLoopClobs, x < 300 := by decide
private lemma rfEpi02_lt300 : ∀ x ∈ rfEpi02Clobs, x < 300 := by decide
private lemma rfBFG_lt300 : ∀ x ∈ buildFGFromListsClobs, x < 300 := by decide
private lemma rfExec_lt300 : ∀ x ∈ allocAndExecFlatStepClobs, x < 300 := by decide

private lemma rfSub_head :
    ∀ x ∈ [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvWorkG, dvWorkA, dvWorkB, dvWorkC,
      dvWorkD, dvP1, dvP0, dvChArrPtr, dvCurFg], x ∈ buildRefineClobs := fun _ h => by
  dsimp only [buildRefineClobs]; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))
private lemma rfSub_side : ∀ x ∈ buildRefineSideClobs, x ∈ buildRefineClobs := fun _ h => by
  dsimp only [buildRefineClobs]; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))
private lemma rfSub_bfg : ∀ x ∈ buildFGFromListsClobs, x ∈ buildRefineClobs := fun _ h => by
  dsimp only [buildRefineClobs]; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))
private lemma rfSub_copy : ∀ x ∈ buildRefineCopySideClobs, x ∈ buildRefineClobs := fun _ h => by
  dsimp only [buildRefineClobs]; simp only [List.mem_append]
  exact Or.inl (Or.inr h)
private lemma rfSub_exec : ∀ x ∈ allocAndExecFlatStepClobs, x ∈ buildRefineClobs := fun _ h => by
  dsimp only [buildRefineClobs]; simp only [List.mem_append]
  exact Or.inr h
private lemma rfSub_pro : ∀ x ∈ rfProClobs, x ∈ buildRefineClobs := fun x h => by
  simp only [rfProClobs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_side _ (by decide)
private lemma rfSub_mid1 : ∀ x ∈ rfMid1Clobs, x ∈ buildRefineClobs := fun x h =>
  rfSub_head x ((by decide : ∀ y ∈ rfMid1Clobs, y ∈ _) x h)
private lemma rfSub_mid2 : ∀ x ∈ rfMid2Clobs, x ∈ buildRefineClobs := fun x h => by
  simp only [rfMid2Clobs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_side _ (by decide)
private lemma rfSub_desc : ∀ x ∈ rfDescLoopClobs, x ∈ buildRefineClobs := fun x h => by
  simp only [rfDescLoopClobs, rfDescBodyClobs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) | hc
  · exact rfSub_side _ (by decide)
  · exact rfSub_side _ (by decide)
  · exact rfSub_side _ (by decide)
  · exact rfSub_head _ (by decide)
  · exact rfSub_side _ (by decide)
  · exact rfSub_copy _ (by decide)
  · exact rfSub_copy _ (by decide)
  · exact rfSub_copy x hc
private lemma rfSub_epi : ∀ x ∈ rfEpi02Clobs, x ∈ buildRefineClobs := fun x h =>
  rfSub_head x ((by decide : ∀ y ∈ rfEpi02Clobs, y ∈ _) x h)

private def rfDescVCost (d m w : ℕ) : ℕ :=
  1800 + 400 * w + 2 * buildRefineCopySideCost d m w

private lemma rfDescVCost_ge (d m w : ℕ) : 174 ≤ rfDescVCost d m w := by
  dsimp only [rfDescVCost]; omega

private lemma rfDescVSum {w : ℕ} (hw : 9 ≤ w) (d m : ℕ) :
    (66 * w + 204) + (48 + (108 + (42 + (buildRefineCopySideCost d m w +
      (buildRefineCopySideCost d m w + (414 + (66 * w + 1176))))))) ≤
      rfDescVCost d m w - 174 := by
  dsimp only [rfDescVCost]; omega

private lemma rfProSum (w : ℕ) :
    48 + (48 + (48 + (48 + (48 + (138 + (48 + ((66 * w + 204) + (66 * w + 204)))))))) ≤
      132 * w + 834 := by omega

private lemma rfMid1Sum : 48 + (48 + 96) ≤ 192 := by omega

private lemma rfMid2Sum (w : ℕ) :
    48 + (48 + (138 + (48 + (66 * w + 204)))) ≤ 66 * w + 486 := by omega

private lemma rfTotalSum (numV numA' d m dn sOps mA w : ℕ) :
    (132 * w + 834) + (buildRefineSideCost numV d m w + (buildRefineSideCost numV d m w +
      (192 + (buildFGFromListsCost numV numA' dn w + ((66 * w + 486) +
        ((126 + numV * rfDescVCost d m w) +
          (48 + (48 + (allocAndExecFlatStepCost numV numV sOps mA w (eC 2) + 48))))))))) ≤
      buildRefineCost numV numA' d m dn sOps mA w := by
  dsimp only [buildRefineCost, rfDescVCost]; omega

private lemma rfSumOutDeg_eq {sh' : FGShape} (S' : CanonSlots sh')
    {numV numA' : ℕ} (cW : Fin numV ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc) :
    ∑ k : Fin numV, S'.outDeg (cW k) = numA' := by
  rw [Fintype.sum_equiv cW _ (fun v => S'.outDeg v) (fun _ => rfl)]
  have hc := Fintype.card_congr
    (((Equiv.sigmaCongrRight fun v => S'.outSlots v).trans
      (Equiv.sigmaFiberEquiv sh'.src)).trans cA'.symm)
  simpa [Fintype.card_sigma, Fintype.card_fin] using hc

private lemma rfThreeMulHalf {w n : ℕ} (hw : 1 ≤ w) (h : 6 * n < 2 ^ w) :
    3 * n < 2 ^ (w - 1) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  omega

private lemma rfFlatMapVal_eq {n m : ℕ} (f : Fin n → List (Fin m)) :
    ((List.finRange n).map fun i =>
      (List.finRange (f i).length).map fun k => ((f i)[k.val]'k.isLt).val).flatten =
    ((List.finRange n).map fun i => (f i).map (·.val)).flatten := by
  congr 1; refine List.map_congr_left fun i _ => ?_
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp)

private lemma rfGetMapFinRange {α : Type*} {n : ℕ} {l : List α} {f : Fin n → α}
    (hl : l = (List.finRange n).map f) (j : Fin n) (hj : j.val < l.length) :
    l[j.val]'hj = f j := by
  subst hl
  rw [List.getElem_map, List.getElem_finRange]
  rfl

private lemma rfGetAppendL {α : Type*} {l l1 l2 : List α} (hl : l = l1 ++ l2)
    (j : Fin l.length) (hj : j.val < l1.length) : l[j.val]'j.isLt = l1[j.val]'hj := by
  rcases j with ⟨jv, hjv⟩; dsimp only at hj ⊢; subst hl
  exact List.getElem_append_left hj

private lemma rfGetAppendR {α : Type*} {l l1 l2 : List α} (hl : l = l1 ++ l2)
    (j : Fin l.length) (hj : ¬ j.val < l1.length) (hj2 : j.val - l1.length < l2.length) :
    l[j.val]'j.isLt = l2[j.val - l1.length]'hj2 := by
  rcases j with ⟨jv, hjv⟩; dsimp only at hj hj2 ⊢; subst hl
  exact List.getElem_append_right (Nat.le_of_not_lt hj)

private lemma rfGetSingleton {α : Type*} {l : List α} {a : α}
    (hl : l = [a]) (i : Fin l.length) : l[i.val]'i.isLt = a := by
  rcases i with ⟨iv, hiv⟩; subst hl
  have hi0 : iv = 0 := Nat.lt_one_iff.mp hiv
  subst hi0; rfl

private lemma rfSumIteSlot {α : Type*} [DecidableEq α] {P : α → Prop} {d : ℕ}
    (slots : Fin d ≃ {e : α // P e}) (off : Fin d → ℕ) (j0 : Fin d) (a : α)
    (ha : (slots j0).1 = a) :
    (∑ j : Fin d, if (slots j).1 = a then off j else 0) = off j0 := by
  rw [Finset.sum_eq_single j0]
  · exact if_pos ha
  · intro j _ hne
    exact if_neg fun heq => hne (slots.injective (Subtype.ext (heq.trans ha.symm)))
  · intro h; exact absurd (Finset.mem_univ j0) h

private lemma rfHpArith {hpInit nV nA' sO sI sOI s2 sD sOps W : ℕ}
    (hsOI : sOI = sO + sI) (hsO : sO = nA')
    (h : hpInit + (4 * nV + sOI) + (4 + 5 * nV + 3 * nA' + nV + 2 * nA' + s2) +
      (7 * nV + sD) + (4 * nV + sOps) < W) :
    6 * nA' < W ∧ hpInit + 2 * nV < W ∧ hpInit + 4 * nV < W ∧
    hpInit + 4 * nV + sO < W ∧ hpInit + 4 * nV + sO + sI < W ∧
    hpInit + 4 * nV + sOI + 4 + 5 * nV + 3 * nA' + nV + 2 * nA' + s2 < W := by
  omega

private lemma rfHpArith2 {hpInit hpL2 midFG nV nA' sOI s2 sD sOps W : ℕ}
    (hl2 : hpL2 = hpInit + 4 * nV + sOI)
    (hmid : midFG ≤ hpL2 + 4 + 5 * nV + 3 * nA' + nV + 2 * nA' + s2)
    (h : hpInit + (4 * nV + sOI) + (4 + 5 * nV + 3 * nA' + nV + 2 * nA' + s2) +
      (7 * nV + sD) + (4 * nV + sOps) < W) :
    midFG + 7 * nV < W ∧ midFG + 7 * nV + sD < W ∧
    midFG + 7 * nV + sD + 4 * nV + sOps < W ∧
    midFG + 7 * nV + sD + 4 * nV + sOps ≤
      hpInit + (4 * nV + sOI) + (4 + 5 * nV + 3 * nA' + nV + 2 * nA' + s2) +
        (7 * nV + sD) + (4 * nV + sOps) := by
  omega

private lemma rfPrologue {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ)
    (rem oldFg opsPtr fineHdrPtr arcInPtr hpLo hpInit numV oldVTbl : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hfg300 : 300 ≤ oldFg) (hfg2_w : oldFg + 2 < 2 ^ w)
    (hov : wm (oldFg + 2) = oldVTbl) (hnV_h : numV < 2 ^ (w - 1))
    (hhp4_w : hpInit + 4 * numV < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr)
    (hWA : wm dvWorkA = fineHdrPtr) (hWC : wm dvWorkC = arcInPtr)
    (hWD : wm dvWorkD = hpLo) (hP2 : wm dvP2 = numV) (hHp : wm dvHeap = hpInit)
    (hrem : 132 * w + 834 ≤ rem) :
    ∃ w9 r9,
      (∀ tail wF rF, evalMemStmt w R A u Dc tail w9 om r9 = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvStageM (eV dvCurFg))
          (.seq (hAssign dvStageN (eV dvCurOpsPtr))
          (.seq (hAssign dvRoundK (eV dvWorkA))
          (.seq (hAssign dvCurOps2 (eV dvWorkC))
          (.seq (hAssign dvDescPtr (eV dvWorkD))
          (.seq (hAssign dvWorkG (eLoad (eAdd (eV dvCurFg) (eC 2))))
          (.seq (hAssign dvWorkB (eV dvHeap))
          (.seq (hAssign dvWorkC (eAdd (eV dvHeap) (eMul (eC 2) (eV dvP2))))
          (.seq (hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 4) (eV dvP2)))) tail)))))))))
          wm om rem = some (wF, om, rF)) ∧
      rem - (132 * w + 834) ≤ r9 ∧ (∀ a, w9 a < 2 ^ w) ∧
      w9 dvStageM = oldFg ∧ w9 dvStageN = opsPtr ∧ w9 dvRoundK = fineHdrPtr ∧
      w9 dvCurOps2 = arcInPtr ∧ w9 dvDescPtr = hpLo ∧ w9 dvWorkG = oldVTbl ∧
      w9 dvWorkB = hpInit ∧ w9 dvWorkC = hpInit + 2 * numV ∧
      w9 dvHeap = hpInit + 4 * numV ∧
      (∀ a, 32 ≤ a → a ∉ rfProClobs → w9 a = wm a) := by
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hb := rfRemInit (rfProSum w) hrem
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := rfAssignV R A u Dc hw1 h294
    dvStageM dvCurFg (by decide) om rem hwm hFg (rfHeadS hb)
  have hb := rfTailS hb hr1
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := rfAssignV R A u Dc hw1 h294
    dvStageN dvCurOpsPtr (by decide) om r1 hw1'
    ((hf1 _ (by decide) (by decide)).trans hOps) (rfHeadS hb)
  have hb := rfTailS hb hr2
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := rfAssignV R A u Dc hw1 h294
    dvRoundK dvWorkA (by decide) om r2 hw2'
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hWA))
    (rfHeadS hb)
  have hb := rfTailS hb hr3
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := rfAssignV R A u Dc hw1 h294
    dvCurOps2 dvWorkC (by decide) om r3 hw3'
    ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans
      ((hf1 _ (by decide) (by decide)).trans hWC))) (rfHeadS hb)
  have hb := rfTailS hb hr4
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := rfAssignV R A u Dc hw1 h294
    dvDescPtr dvWorkD (by decide) om r4 hw4'
    ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
      ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hWD))))
    (rfHeadS hb)
  have hb := rfTailS hb hr5
  have hfr05 : ∀ a, 32 ≤ a → a ∉ [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr] →
      w5 a = wm a := fun a ha hn =>
    (hf5 a ha (rfNeOfNotMem (by decide) hn)).trans
      ((hf4 a ha (rfNeOfNotMem (by decide) hn)).trans
        ((hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
            (hf1 a ha (rfNeOfNotMem (by decide) hn)))))
  have hfg2_300 : 300 ≤ oldFg + 2 := rfGeAdd hfg300 2
  obtain ⟨w6, r6, e6, hr6, hw6', hv6, hf6⟩ := rfAssignLoadAddC R A u Dc hw1 h294
    dvWorkG dvCurFg 2 (by decide) om r5 hw5'
    ((hfr05 _ (by decide) (by decide)).trans hFg) (rfGe32 hfg2_300) hfg2_w
    ((hfr05 _ (rfGe32 hfg2_300) (rfNotMem300 (by decide) hfg2_300)).trans hov) (rfHeadS hb)
  have hb := rfTailS hb hr6
  have h6_hp : w6 dvHeap = hpInit :=
    (hf6 _ (by decide) (by decide)).trans ((hfr05 _ (by decide) (by decide)).trans hHp)
  obtain ⟨w7, r7, e7, hr7, hw7', hv7, hf7⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkB dvHeap (by decide) om r6 hw6' h6_hp (rfHeadS hb)
  have hb := rfTailS hb hr7
  have h7_hp : w7 dvHeap = hpInit := (hf7 _ (by decide) (by decide)).trans h6_hp
  have h7_p2 : w7 dvP2 = numV :=
    (hf7 _ (by decide) (by decide)).trans ((hf6 _ (by decide) (by decide)).trans
      ((hfr05 _ (by decide) (by decide)).trans hP2))
  obtain ⟨w8, r8, e8, hr8, hw8', hv8, hf8⟩ := rfAssignAddMul R A u Dc hw1 h294
    dvWorkC dvHeap 2 dvP2 (by decide) (by decide) om r7 hw7' h7_hp h7_p2 (by decide) hnV_h
    (rfAddLt hhp4_w (Nat.mul_le_mul_right numV (by decide))) (rfHeadS hb)
  have hb := rfTailS hb hr8
  obtain ⟨w9, r9, e9, hr9, hw9', hv9, hf9⟩ := rfAssignAddMul R A u Dc hw1 h294
    dvHeap dvHeap 4 dvP2 (by decide) (by decide) om r8 hw8'
    ((hf8 _ (by decide) (by decide)).trans h7_hp)
    ((hf8 _ (by decide) (by decide)).trans h7_p2) (by decide) hnV_h hhp4_w (rfHeadL hb)
  have hfr59 : ∀ a, 32 ≤ a → a ∉ [dvWorkG, dvWorkB, dvWorkC, dvHeap] → w9 a = w5 a :=
    fun a ha hn =>
      (hf9 a ha (rfNeOfNotMem (by decide) hn)).trans
        ((hf8 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf7 a ha (rfNeOfNotMem (by decide) hn)).trans
            (hf6 a ha (rfNeOfNotMem (by decide) hn))))
  refine ⟨w9, r9,
    fun _ _ _ ht =>
      hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 (hMemStmt_seq_eq hw1 hw2' e3
        (hMemStmt_seq_eq hw1 hw3' e4 (hMemStmt_seq_eq hw1 hw4' e5 (hMemStmt_seq_eq hw1 hw5' e6
          (hMemStmt_seq_eq hw1 hw6' e7 (hMemStmt_seq_eq hw1 hw7' e8
            (hMemStmt_seq_eq hw1 hw8' e9 ht)))))))),
    rfTailL hb hr9, hw9',
    (hfr59 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
      ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
        ((hf2 _ (by decide) (by decide)).trans hv1)))),
    (hfr59 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
      ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans hv2))),
    (hfr59 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans
      ((hf4 _ (by decide) (by decide)).trans hv3)),
    (hfr59 _ (by decide) (by decide)).trans ((hf5 _ (by decide) (by decide)).trans hv4),
    (hfr59 _ (by decide) (by decide)).trans hv5,
    (hf9 _ (by decide) (by decide)).trans ((hf8 _ (by decide) (by decide)).trans
      ((hf7 _ (by decide) (by decide)).trans hv6)),
    (hf9 _ (by decide) (by decide)).trans ((hf8 _ (by decide) (by decide)).trans hv7),
    (hf9 _ (by decide) (by decide)).trans hv8,
    hv9,
    fun a ha hn => (hfr59 a ha (rfSubMem (by decide) hn)).trans
      (hfr05 a ha (rfSubMem (by decide) hn))⟩

private lemma rfMid1 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem outHdrPtr inHdrPtr arcInPtr numA' hpL2 : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hwb : wm dvWorkB = outHdrPtr) (hwc : wm dvWorkC = inHdrPtr)
    (hc2 : wm dvCurOps2 = arcInPtr) (htd : wm dvTmpD = numA') (hhp : wm dvHeap = hpL2)
    (hrem : 192 ≤ rem) :
    ∃ wm' rem',
      (∀ tail wF rF, evalMemStmt w R A u Dc tail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvWorkA (eV dvWorkB))
          (.seq (hAssign dvWorkB (eV dvWorkC))
          (.seq (hIfZero (eV dvTmpD) (hAssign dvWorkC (eV dvHeap))
            (hAssign dvWorkC (eV dvCurOps2))) tail)))
          wm om rem = some (wF, om, rF)) ∧
      rem - 192 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvWorkA = outHdrPtr ∧ wm' dvWorkB = inHdrPtr ∧
      wm' dvWorkC = (if numA' = 0 then hpL2 else arcInPtr) ∧
      (∀ a, 32 ≤ a → a ∉ rfMid1Clobs → wm' a = wm a) := by
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hb := rfRemInit rfMid1Sum hrem
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkA dvWorkB (by decide) om rem hwm hwb (rfHeadS hb)
  have hb := rfTailS hb hr1
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkB dvWorkC (by decide) om r1 hw1'
    ((hf1 _ (by decide) (by decide)).trans hwc) (rfHeadS hb)
  have hb := rfTailS hb hr2
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := rfIfZeroAssignV R A u Dc hw1 h294
    dvTmpD dvWorkC dvHeap dvCurOps2 (by decide) (by decide) (by decide) om r2 hw2'
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans htd))
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hhp))
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hc2))
    (rfHeadL hb)
  exact ⟨w3, r3,
    fun _ _ _ ht => hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2
      (hMemStmt_seq_eq hw1 hw2' e3 ht)),
    rfTailL hb hr3, hw3',
    (hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1),
    (hf3 _ (by decide) (by decide)).trans hv2, hv3,
    fun a ha hn => (hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
      ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
        (hf1 a ha (rfNeOfNotMem (by decide) hn)))⟩

private lemma rfMid2 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem oldFg oldVTbl fineHdrPtr arcInPtr midFG numV : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hfg300 : 300 ≤ oldFg) (hfg2_w : oldFg + 2 < 2 ^ w)
    (hov : wm (oldFg + 2) = oldVTbl) (hnV_h : numV < 2 ^ (w - 1))
    (hd0_w : midFG + 7 * numV < 2 ^ w)
    (hrk : wm dvRoundK = fineHdrPtr) (hc2 : wm dvCurOps2 = arcInPtr)
    (hsm : wm dvStageM = oldFg) (hp2 : wm dvP2 = numV) (hhp : wm dvHeap = midFG)
    (hrem : 66 * w + 486 ≤ rem) :
    ∃ wm' rem',
      (∀ tail wF rF, evalMemStmt w R A u Dc tail wm' om rem' = some (wF, om, rF) →
        evalMemStmt w R A u Dc
          (.seq (hAssign dvWorkA (eV dvRoundK))
          (.seq (hAssign dvWorkC (eV dvCurOps2))
          (.seq (hAssign dvWorkG (eLoad (eAdd (eV dvStageM) (eC 2))))
          (.seq (hAssign dvP1 (eV dvHeap))
          (.seq (hAssign dvHeap (eAdd (eV dvHeap) (eMul (eC 7) (eV dvP2)))) tail)))))
          wm om rem = some (wF, om, rF)) ∧
      rem - (66 * w + 486) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvWorkA = fineHdrPtr ∧ wm' dvWorkC = arcInPtr ∧ wm' dvWorkG = oldVTbl ∧
      wm' dvP1 = midFG ∧ wm' dvHeap = midFG + 7 * numV ∧
      (∀ a, 32 ≤ a → a ∉ rfMid2Clobs → wm' a = wm a) := by
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hb := rfRemInit (rfMid2Sum w) hrem
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkA dvRoundK (by decide) om rem hwm hrk (rfHeadS hb)
  have hb := rfTailS hb hr1
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkC dvCurOps2 (by decide) om r1 hw1'
    ((hf1 _ (by decide) (by decide)).trans hc2) (rfHeadS hb)
  have hb := rfTailS hb hr2
  have hfg2_300 : 300 ≤ oldFg + 2 := rfGeAdd hfg300 2
  obtain ⟨w3, r3, e3, hr3, hw3', hv3, hf3⟩ := rfAssignLoadAddC R A u Dc hw1 h294
    dvWorkG dvStageM 2 (by decide) om r2 hw2'
    ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hsm))
    (rfGe32 hfg2_300) hfg2_w
    ((rfFrHeap hf2 (by decide) hfg2_300).trans
      ((rfFrHeap hf1 (by decide) hfg2_300).trans hov)) (rfHeadS hb)
  have hb := rfTailS hb hr3
  have h3_hp : w3 dvHeap = midFG :=
    (hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans
      ((hf1 _ (by decide) (by decide)).trans hhp))
  obtain ⟨w4, r4, e4, hr4, hw4', hv4, hf4⟩ := rfAssignV R A u Dc hw1 h294
    dvP1 dvHeap (by decide) om r3 hw3' h3_hp (rfHeadS hb)
  have hb := rfTailS hb hr4
  obtain ⟨w5, r5, e5, hr5, hw5', hv5, hf5⟩ := rfAssignAddMul R A u Dc hw1 h294
    dvHeap dvHeap 7 dvP2 (by decide) (by decide) om r4 hw4'
    ((hf4 _ (by decide) (by decide)).trans h3_hp)
    ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
      ((hf2 _ (by decide) (by decide)).trans ((hf1 _ (by decide) (by decide)).trans hp2))))
    (by decide) hnV_h hd0_w (rfHeadL hb)
  exact ⟨w5, r5,
    fun _ _ _ ht => hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2
      (hMemStmt_seq_eq hw1 hw2' e3 (hMemStmt_seq_eq hw1 hw3' e4
        (hMemStmt_seq_eq hw1 hw4' e5 ht)))),
    rfTailL hb hr5, hw5',
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans ((hf2 _ (by decide) (by decide)).trans hv1))),
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans
      ((hf3 _ (by decide) (by decide)).trans hv2)),
    (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3),
    (hf5 _ (by decide) (by decide)).trans hv4, hv5,
    fun a ha hn => (hf5 a ha (rfNeOfNotMem (by decide) hn)).trans
      ((hf4 a ha (rfNeOfNotMem (by decide) hn)).trans
        ((hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
          ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
            (hf1 a ha (rfNeOfNotMem (by decide) hn)))))⟩

private def rfDescRowOK (wm : ℕ → ℕ) (descPtr hpLo hpHi kv nb : ℕ)
    (cp : List (ℕ × ℕ × ℕ)) : Prop :=
  let d := descPtr + 7 * kv
  let c := wm (d + 6)
  wm d = nb ∧ wm (d + 1) = 0 ∧ wm (d + 2) = 0 ∧ wm (d + 4) = 0 ∧ wm (d + 5) = 1 ∧
  hpLo ≤ c ∧ c + 3 ≤ hpHi ∧ wm c = kv ∧
  (0 < cp.length → hpLo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ hpHi ∧
    ∀ j : Fin cp.length,
      let r := cp[j.val]'j.isLt
      wm (wm (c + 1) + 3 * j.val) = r.1 ∧
      wm (wm (c + 1) + 3 * j.val + 1) = r.2.1 ∧
      wm (wm (c + 1) + 3 * j.val + 2) = r.2.2) ∧
  wm (c + 2) = cp.length

private lemma rfDescRowOK_frame {w1 w2 : ℕ → ℕ} {descPtr hpLo hi1 hi2 kv nb : ℕ}
    {cp : List (ℕ × ℕ × ℕ)} (hhi : hi1 ≤ hi2)
    (hD : ∀ m, m < 7 → w2 (descPtr + 7 * kv + m) = w1 (descPtr + 7 * kv + m))
    (hH : ∀ x, hpLo ≤ x → x < hi1 → w2 x = w1 x)
    (h : rfDescRowOK w1 descPtr hpLo hi1 kv nb cp) :
    rfDescRowOK w2 descPtr hpLo hi2 kv nb cp := by
  rcases h with ⟨d0, d1, d2, d4, d5, clo, chi, c0, c1, c2⟩
  dsimp only [rfDescRowOK]
  rw [hD 6 (by decide)]
  have hc : ∀ m, m < 3 →
      w2 (w1 (descPtr + 7 * kv + 6) + m) = w1 (w1 (descPtr + 7 * kv + 6) + m) :=
    fun m hm => hH _ (rfGeAdd clo m) (rfAddLtOfLe chi hm)
  refine ⟨(hD 0 (by decide)).trans d0, (hD 1 (by decide)).trans d1,
    (hD 2 (by decide)).trans d2, (hD 4 (by decide)).trans d4,
    (hD 5 (by decide)).trans d5, clo, le_trans chi hhi,
    (hc 0 (by decide)).trans c0, fun hcp => ?_, (hc 2 (by decide)).trans c2⟩
  obtain ⟨plo, phi, pj⟩ := c1 hcp
  rw [hc 1 (by decide)]
  refine ⟨plo, le_trans phi hhi, fun j => ?_⟩
  have hp : ∀ m, m < 3 →
      w2 (w1 (w1 (descPtr + 7 * kv + 6) + 1) + 3 * j.val + m) =
        w1 (w1 (w1 (descPtr + 7 * kv + 6) + 1) + 3 * j.val + m) :=
    fun m hm => hH _ (rfGeAdd2 plo _ _) (rfStrideLt j.isLt hm phi)
  exact ⟨(hp 0 (by decide)).trans (pj j).1, (hp 1 (by decide)).trans (pj j).2.1,
    (hp 2 (by decide)).trans (pj j).2.2⟩

private lemma rfDescStep {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh sh' : FGShape} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {numV numA numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numV ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc)
    (fineList : Fin numA → List (Fin numA'))
    (k : Fin numV) (cp : List (ℕ × ℕ × ℕ))
    (hOutList : (List.finRange (S'.outDeg (cW k))).map
        (fun j => (cA'.symm (S'.outSlots (cW k) j).1).val) =
      ((List.finRange (S.outDeg (cV k))).map fun i =>
        (fineList (cA.symm (S.outSlots (cV k) i).1)).map (·.val)).flatten)
    (hInList : (List.finRange (S'.inDeg (cW k))).map
        (fun j => (cA'.symm (S'.inSlots (cW k) j).1).val) =
      ((List.finRange (S.inDeg (cV k))).map fun i =>
        (fineList (cA.symm (S.inSlots (cV k) i).1)).map (·.val)).flatten)
    (hFineSum : ∀ c : Fin numA, ∑ q : Fin (fineList c).length,
      sh'.b (cA' ((fineList c)[q.val]'q.isLt)) = sh.b (cA c))
    (hCp : cp =
      ((List.finRange (S.outDeg (cV k))).map fun i =>
        (List.finRange (fineList (cA.symm (S.outSlots (cV k) i).1)).length).map fun q =>
          let c := cA.symm (S.outSlots (cV k) i).1
          let e := (fineList c)[q.val]'q.isLt
          (S.outOff (cV k) i + finPrefixTake (fun q' =>
            sh'.b (cA' ((fineList c)[q'.val]'q'.isLt))) q.val,
           ∑ j : Fin (S'.outDeg (cW k)),
             if (S'.outSlots (cW k) j).1 = cA' e then S'.outOff (cW k) j else 0,
           sh'.b (cA' e))).flatten ++
      ((List.finRange (S.inDeg (cV k))).map fun i =>
        (List.finRange (fineList (cA.symm (S.inSlots (cV k) i).1)).length).map fun q =>
          let c := cA.symm (S.inSlots (cV k) i).1
          let e := (fineList c)[q.val]'q.isLt
          (S.inOff (cV k) i + finPrefixTake (fun q' =>
            sh'.b (cA' ((fineList c)[q'.val]'q'.isLt))) q.val,
           ∑ j : Fin (S'.inDeg (cW k)),
             if (S'.inSlots (cW k) j).1 = cA' e then S'.inOff (cW k) j else 0,
           sh'.b (cA' e))).flatten)
    {w0 : ℕ → ℕ} (o0 : ℕ → ℕ)
    (r0 oldVTbl fineHdrPtr arcInPtr nBitsP naoP descPtr hpD maxOldDeg maxFineLen : ℕ)
    (hw0 : ∀ a, w0 a < 2 ^ w)
    (h32_ov : 300 ≤ oldVTbl) (hOvEnd : oldVTbl + 5 * numV ≤ descPtr)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ descPtr)
    (h32_ai : 0 < numA' → 300 ≤ arcInPtr) (hAiEnd : arcInPtr + 3 * numA' ≤ descPtr)
    (h32_nb : 300 ≤ nBitsP) (hNbEnd : nBitsP + numV ≤ descPtr)
    (h32_nao : 300 ≤ naoP) (hNaoEnd : naoP + 2 * numA' ≤ descPtr)
    (h32_desc : 300 ≤ descPtr) (hDesc_le : descPtr + 7 * numV ≤ hpD)
    (hVRow :
      let row := oldVTbl + 5 * k.val
      w0 row = S.outDeg (cV k) ∧ w0 (row + 1) = S.inDeg (cV k) ∧
      w0 (row + 2) = S.nBits (cV k) ∧
      (0 < S.outDeg (cV k) → 300 ≤ w0 (row + 3) ∧
        w0 (row + 3) + 2 * S.outDeg (cV k) ≤ descPtr ∧
        ∀ j : Fin (S.outDeg (cV k)),
          w0 (w0 (row + 3) + 2 * j.val) = (cA.symm (S.outSlots (cV k) j).1).val ∧
          w0 (w0 (row + 3) + 2 * j.val + 1) = S.outOff (cV k) j) ∧
      (0 < S.inDeg (cV k) → 300 ≤ w0 (row + 4) ∧
        w0 (row + 4) + 2 * S.inDeg (cV k) ≤ descPtr ∧
        ∀ j : Fin (S.inDeg (cV k)),
          w0 (w0 (row + 4) + 2 * j.val) = (cA.symm (S.inSlots (cV k) j).1).val ∧
          w0 (w0 (row + 4) + 2 * j.val + 1) = S.inOff (cV k) j))
    (hFine : ∀ c : Fin numA, let fP := w0 (fineHdrPtr + 2 * c.val)
      w0 (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ descPtr) ∧
      ∀ q : Fin (fineList c).length, w0 (fP + q.val) = ((fineList c)[q.val]'q.isLt).val)
    (hArcW : ∀ e : Fin numA', w0 (arcInPtr + 3 * e.val + 2) = sh'.b (cA' e))
    (hNB : w0 (nBitsP + k.val) = S'.nBits (cW k))
    (hNao : ∀ e : Fin numA',
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cW k0))),
        (S'.outSlots (cW k0) j0).1 = cA' e ∧ w0 (naoP + 2 * e.val) = S'.outOff (cW k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cW k1))),
        (S'.inSlots (cW k1) j1).1 = cA' e ∧ w0 (naoP + 2 * e.val + 1) = S'.inOff (cW k1) j1))
    (hMaxOld : S.outDeg (cV k) ≤ maxOldDeg ∧ S.inDeg (cV k) ≤ maxOldDeg)
    (hMaxFine : ∀ c, (fineList c).length ≤ maxFineLen)
    (hMaxOld_h : maxOldDeg < 2 ^ (w - 1)) (hMaxFine_h : maxFineLen < 2 ^ (w - 1))
    (hNumV_h : numV < 2 ^ (w - 1)) (hNumA_h : numA < 2 ^ (w - 1))
    (hNumA'_h : numA' < 2 ^ (w - 1))
    (hHpEnd : hpD + (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k))) < 2 ^ w)
    (hv : w0 dvV = k.val) (hwg : w0 dvWorkG = oldVTbl) (hwa : w0 dvWorkA = fineHdrPtr)
    (hwc : w0 dvWorkC = arcInPtr) (hwd : w0 dvWorkD = nBitsP) (hwe : w0 dvWorkE = naoP)
    (hp1 : w0 dvP1 = descPtr) (hhp : w0 dvHeap = hpD)
    (hr0 : rfDescVCost maxOldDeg maxFineLen w - 174 ≤ r0) :
    let sz := 3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k))
    ∃ u8 ru8,
      evalMemStmt w R A u Dc rfDescBody w0 o0 r0 = some (u8, o0, ru8) ∧
      r0 - (rfDescVCost maxOldDeg maxFineLen w - 174) ≤ ru8 ∧
      u8 dvHeap = hpD + sz ∧
      rfDescRowOK u8 descPtr (descPtr + 7 * numV) (hpD + sz) k.val (S'.nBits (cW k)) cp ∧
      (∀ x, 32 ≤ x → x ∉ rfDescBodyClobs →
        (x < descPtr + 7 * k.val ∨ descPtr + 7 * k.val + 7 ≤ x) →
        (x < hpD ∨ hpD + sz ≤ x) → u8 x = w0 x) := by
  intro sz
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  let v := cV k
  let w' := cW k
  let row := oldVTbl + 5 * k.val
  let cpPtr := hpD + 3
  let oD := S'.outDeg w'
  let iD := S'.inDeg w'
  let fineEl : ∀ c : Fin numA, Fin (fineList c).length → Fin numA' :=
    fun c q => (fineList c)[q.val]'q.isLt
  have hdesc_le_D : descPtr ≤ hpD := le_trans (Nat.le_add_right _ _) hDesc_le
  have hdesc_le_cp : descPtr ≤ cpPtr := le_trans hdesc_le_D (Nat.le_add_right _ _)
  have hcp_le_cp1 : cpPtr ≤ cpPtr + 3 * oD := Nat.le_add_right _ _
  have hdesc_le_cp1 : descPtr ≤ cpPtr + 3 * oD := le_trans hdesc_le_cp hcp_le_cp1
  have hhpD300 : 300 ≤ hpD := le_trans h32_desc hdesc_le_D
  have hcp300 : 300 ≤ cpPtr := rfGeAdd hhpD300 3
  have hcp1_300 : 300 ≤ cpPtr + 3 * oD := rfGeAdd hcp300 _
  have hcp_end_eq : cpPtr + 3 * (oD + iD) = hpD + sz := Nat.add_assoc hpD 3 _
  have hcp_end_w : cpPtr + 3 * (oD + iD) < 2 ^ w := hcp_end_eq.symm ▸ hHpEnd
  have hcp_w : cpPtr < 2 ^ w := rfLtOfAddLt hcp_end_w
  have hdesc_w : descPtr < 2 ^ w := lt_of_le_of_lt hdesc_le_cp hcp_w
  have hdk_le : descPtr + 7 * k.val + 7 ≤ descPtr + 7 * numV := rfStrideLe k.isLt le_rfl
  have hdk_le_D : descPtr + 7 * k.val + 7 ≤ hpD := le_trans hdk_le hDesc_le
  have hdk300 : 300 ≤ descPtr + 7 * k.val := rfGeAdd h32_desc _
  have hk_h : k.val < 2 ^ (w - 1) := lt_trans k.isLt hNumV_h
  have hrow300 : 300 ≤ row := rfGeAdd h32_ov _
  have hrow_end : row + 5 ≤ descPtr := rfStrideLe k.isLt hOvEnd
  have hsum_out : ∑ i : Fin (S.outDeg v), (fineList (cA.symm (S.outSlots v i).1)).length = oD := by
    have hl := congrArg List.length hOutList
    rw [List.length_map, List.length_finRange,
      list_flatten_finRange_len (fun i => (fineList (cA.symm (S.outSlots v i).1)).map (·.val))
        (S.outDeg v) le_rfl, finPrefixTake_full] at hl
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hl.symm
    exact (List.length_map _).symm
  have hsum_in : ∑ i : Fin (S.inDeg v), (fineList (cA.symm (S.inSlots v i).1)).length = iD := by
    have hl := congrArg List.length hInList
    rw [List.length_map, List.length_finRange,
      list_flatten_finRange_len (fun i => (fineList (cA.symm (S.inSlots v i).1)).map (·.val))
        (S.inDeg v) le_rfl, finPrefixTake_full] at hl
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hl.symm
    exact (List.length_map _).symm
  obtain ⟨v_od, v_id, v_nb, v_op, v_ip⟩ := hVRow
  have hnb_old_w : S.nBits v < 2 ^ w := v_nb ▸ hw0 (row + 2)
  have hoff_out : ∀ i : Fin (S.outDeg v),
      S.outOff v i + ∑ q : Fin (fineList (cA.symm (S.outSlots v i).1)).length,
        sh'.b (cA' (fineEl (cA.symm (S.outSlots v i).1) q)) < 2 ^ w := fun i => by
    have hs := hFineSum (cA.symm (S.outSlots v i).1)
    rw [cA.apply_symm_apply] at hs
    dsimp only [fineEl]; rw [hs]
    exact lt_of_le_of_lt (le_trans (S.outOff_add_le v i) (Nat.le_add_right _ _)) hnb_old_w
  have hoff_in : ∀ i : Fin (S.inDeg v),
      S.inOff v i + ∑ q : Fin (fineList (cA.symm (S.inSlots v i).1)).length,
        sh'.b (cA' (fineEl (cA.symm (S.inSlots v i).1) q)) < 2 ^ w := fun i => by
    have hs := hFineSum (cA.symm (S.inSlots v i).1)
    rw [cA.apply_symm_apply] at hs
    dsimp only [fineEl]; rw [hs]
    exact lt_of_le_of_lt (S.inOff_add_le v i) hnb_old_w
  have hfine_lift : ∀ {wm' : ℕ → ℕ} {hi : ℕ}, descPtr ≤ hi →
      (∀ a, 300 ≤ a → a < descPtr → wm' a = w0 a) →
      ∀ c : Fin numA,
        wm' (fineHdrPtr + 2 * c.val) = w0 (fineHdrPtr + 2 * c.val) ∧
        wm' (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
        (0 < (fineList c).length → 300 ≤ w0 (fineHdrPtr + 2 * c.val) ∧
          w0 (fineHdrPtr + 2 * c.val) + (fineList c).length ≤ hi) ∧
        ∀ q : Fin (fineList c).length,
          wm' (w0 (fineHdrPtr + 2 * c.val) + q.val) = (fineEl c q).val := by
    intro wm' hi hle hm c
    have hfh := h32_fh (Nat.zero_lt_of_lt c.isLt)
    obtain ⟨fl, fbd, fel⟩ := hFine c
    exact ⟨hm _ (rfGeAdd hfh _) (rfStrideLt0 c.isLt (by decide) hFhEnd),
      (hm _ (rfGeAdd2 hfh _ _) (rfStrideLt c.isLt (by decide) hFhEnd)).trans fl,
      fun hp => let ⟨a, b⟩ := fbd hp; ⟨a, le_trans b hle⟩,
      fun q =>
        let ⟨a, b⟩ := fbd (Nat.zero_lt_of_lt q.isLt)
        (hm _ (rfGeAdd a _) (rfAddLtOfLe b q.isLt)).trans (fel q)⟩
  have hb := rfRemInit (rfDescVSum hw maxOldDeg maxFineLen) hr0
  obtain ⟨u1, ru1, e1, hr1, hu1, hv1, hf1⟩ := rfAssignAddMul R A u Dc hw1 h294
    dvTmp6 dvWorkG 5 dvV (by decide) (by decide) o0 r0 hw0 hwg hv (by decide) hk_h
    (lt_trans (rfStrideLt0 k.isLt (by decide) hOvEnd) hdesc_w) (rfHeadS hb)
  have hb := rfTailS hb hr1
  have h1_hp : u1 dvHeap = hpD := (hf1 _ (by decide) (by decide)).trans hhp
  obtain ⟨u2, ru2, e2, hr2, hu2, hv2, hf2⟩ := rfAssignV R A u Dc hw1 h294
    dvChArrPtr dvHeap (by decide) o0 ru1 hu1 h1_hp (rfHeadS hb)
  have hb := rfTailS hb hr2
  obtain ⟨u3, ru3, e3, hr3, hu3, hv3, hf3⟩ := rfAssignAddC R A u Dc hw1 h294
    dvHeap dvHeap 3 (by decide) o0 ru2 hu2
    ((hf2 _ (by decide) (by decide)).trans h1_hp) hcp_w (rfHeadS hb)
  have hb := rfTailS hb hr3
  obtain ⟨u4, ru4, e4, hr4, hu4, hv4, hf4⟩ := rfAssignC R A u Dc hw1
    dvAcc2 0 o0 ru3 hu3 (Nat.two_pow_pos w) (rfHeadS hb)
  have hb := rfTailS hb hr4
  have hfr04 : ∀ a, 32 ≤ a → a ∉ rfDesc04Clobs → u4 a = w0 a := fun a ha hn =>
    (hf4 a ha (rfNeOfNotMem (by decide) hn)).trans
      ((hf3 a ha (rfNeOfNotMem (by decide) hn)).trans
        ((hf2 a ha (rfNeOfNotMem (by decide) hn)).trans
          (hf1 a ha (rfNeOfNotMem (by decide) hn))))
  have h4_mem : ∀ a, 300 ≤ a → a < descPtr → u4 a = w0 a := fun a ha _ =>
    hfr04 a (rfGe32 ha) (rfNotMem300 rfDesc04_lt300 ha)
  have h4_t6 : u4 dvTmp6 = row :=
    (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans
      ((hf2 _ (by decide) (by decide)).trans hv1))
  have h4_wa : u4 dvWorkA = fineHdrPtr := (hfr04 _ (by decide) (by decide)).trans hwa
  have h4_wc : u4 dvWorkC = arcInPtr := (hfr04 _ (by decide) (by decide)).trans hwc
  have h4_we : u4 dvWorkE = naoP := (hfr04 _ (by decide) (by decide)).trans hwe
  have h4_hp : u4 dvHeap = cpPtr := (hf4 _ (by decide) (by decide)).trans hv3
  have hoi_lt_w : oD + iD < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      (Nat.le_add_left _ cpPtr)) hcp_end_w
  obtain ⟨u5, ru5, e5, hr5, u5_hp, u5_cnt, u5_cp, uf5⟩ := evalMemStmt_hBuildRefineCopySide
    (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := ru4)
    hw 0 (Or.inl rfl) hu4 row fineHdrPtr arcInPtr naoP cpPtr 0 (S.outDeg v)
    numA numA' maxOldDeg maxFineLen (w0 (row + 3))
    (fun i => cA.symm (S.outSlots v i).1) (fun i => S.outOff v i)
    (fun c => w0 (fineHdrPtr + 2 * c.val)) (fun c => (fineList c).length)
    fineEl (fun e => sh'.b (cA' e)) (fun e => w0 (naoP + 2 * e.val))
    ⟨(h4_mem row hrow300 (rfStrideLt0 k.isLt (by decide) hOvEnd)).trans v_od,
      h4_mem (row + 3) (rfGeAdd hrow300 3) (rfAddLtOfLe hrow_end (by decide)),
      fun hp => let ⟨a, b, _⟩ := v_op hp; ⟨a, le_trans b hdesc_le_cp⟩,
      fun i =>
        let ⟨a, b, hj⟩ := v_op (Nat.zero_lt_of_lt i.isLt)
        ⟨(h4_mem _ (rfGeAdd a _) (rfStrideLt0 i.isLt (by decide) b)).trans (hj i).1,
          (h4_mem _ (rfGeAdd2 a _ _) (rfStrideLt i.isLt (by decide) b)).trans (hj i).2⟩⟩
    (hfine_lift hdesc_le_cp h4_mem)
    (fun e => (h4_mem _ (rfGeAdd2 (h32_ai (Nat.zero_lt_of_lt e.isLt)) _ _)
      (rfStrideLt e.isLt (by decide) hAiEnd)).trans (hArcW e))
    (fun e => h4_mem (naoP + 2 * e.val) (rfGeAdd h32_nao _)
      (rfStrideLt0 e.isLt (by decide) hNaoEnd))
    hrow300 (le_trans hrow_end hdesc_le_cp) h32_fh (le_trans hFhEnd hdesc_le_cp)
    h32_ai (le_trans hAiEnd hdesc_le_cp) (fun _ => h32_nao) (le_trans hNaoEnd hdesc_le_cp)
    hcp300 hMaxOld.1 hMaxFine hMaxOld_h hMaxFine_h hNumA_h hNumA'_h hoff_out
    (by rw [hsum_out]; exact rfAddLt hcp_end_w (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)))
    (by rw [hsum_out, Nat.zero_add]; exact rfLtOfAddLt hoi_lt_w)
    h4_t6 h4_wa h4_wc h4_we h4_hp hv4 (rfHeadS hb)
  have hb := rfTailS hb hr5
  have hu5 := (evalMemStmt_props w R A u Dc hw1 ru4 _ u4 o0 u5 o0 ru5 e5 hu4).2
  let segsOut : Fin (S.outDeg v) → List (ℕ × ℕ × ℕ) := fun i =>
    (List.finRange (fineList (cA.symm (S.outSlots v i).1)).length).map fun q =>
      let c := cA.symm (S.outSlots v i).1
      let e := fineEl c q
      (S.outOff v i + finPrefixTake (fun q' => sh'.b (cA' (fineEl c q'))) q.val,
        w0 (naoP + 2 * e.val), sh'.b (cA' e))
  let cpOut := ((List.finRange (S.outDeg v)).map fun i => segsOut i).flatten
  have hcpOut_len : cpOut.length = oD := by
    rw [list_flatten_finRange_len segsOut (S.outDeg v) le_rfl, finPrefixTake_full]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_out
    dsimp only [segsOut]; rw [List.length_map, List.length_finRange]
  have h5_hp : u5 dvHeap = cpPtr + 3 * oD := u5_hp.trans (congrArg (cpPtr + 3 * ·) hcpOut_len)
  have h5_a2 : u5 dvAcc2 = oD :=
    u5_cnt.trans ((Nat.zero_add _).trans hcpOut_len)
  have hu5_fr : ∀ a, 32 ≤ a → a ∉ buildRefineCopySideClobs →
      (a < cpPtr ∨ cpPtr + 3 * oD ≤ a) → u5 a = u4 a :=
    fun a ha hn hrg => uf5 a ha hn (h5_hp.symm ▸ hrg)
  have h5_mem : ∀ a, 300 ≤ a → a < descPtr → u5 a = w0 a := fun a ha hlt =>
    (hu5_fr a (rfGe32 ha) (rfNotMem300 rfCopyClobs_lt300 ha)
      (Or.inl (lt_of_lt_of_le hlt hdesc_le_cp))).trans (h4_mem a ha hlt)
  obtain ⟨u6, ru6, e6, hr6, u6_hp, u6_cnt, u6_cp, uf6⟩ := evalMemStmt_hBuildRefineCopySide
    (R := R) (A := A) (u := u) (Dc := Dc) (om := o0) (rem := ru5)
    hw 1 (Or.inr rfl) hu5 row fineHdrPtr arcInPtr naoP (cpPtr + 3 * oD) oD (S.inDeg v)
    numA numA' maxOldDeg maxFineLen (w0 (row + 4))
    (fun i => cA.symm (S.inSlots v i).1) (fun i => S.inOff v i)
    (fun c => w0 (fineHdrPtr + 2 * c.val)) (fun c => (fineList c).length)
    fineEl (fun e => sh'.b (cA' e)) (fun e => w0 (naoP + 2 * e.val + 1))
    ⟨(h5_mem (row + 1) (rfGeAdd hrow300 1) (rfAddLtOfLe hrow_end (by decide))).trans v_id,
      h5_mem (row + 4) (rfGeAdd hrow300 4) (rfAddLtOfLe hrow_end (by decide)),
      fun hp => let ⟨a, b, _⟩ := v_ip hp; ⟨a, le_trans b hdesc_le_cp1⟩,
      fun i =>
        let ⟨a, b, hj⟩ := v_ip (Nat.zero_lt_of_lt i.isLt)
        ⟨(h5_mem _ (rfGeAdd a _) (rfStrideLt0 i.isLt (by decide) b)).trans (hj i).1,
          (h5_mem _ (rfGeAdd2 a _ _) (rfStrideLt i.isLt (by decide) b)).trans (hj i).2⟩⟩
    (hfine_lift hdesc_le_cp1 h5_mem)
    (fun e => (h5_mem _ (rfGeAdd2 (h32_ai (Nat.zero_lt_of_lt e.isLt)) _ _)
      (rfStrideLt e.isLt (by decide) hAiEnd)).trans (hArcW e))
    (fun e => h5_mem _ (rfGeAdd2 h32_nao _ _) (rfStrideLt e.isLt (by decide) hNaoEnd))
    hrow300 (le_trans hrow_end hdesc_le_cp1) h32_fh (le_trans hFhEnd hdesc_le_cp1)
    h32_ai (le_trans hAiEnd hdesc_le_cp1) (fun _ => h32_nao) (le_trans hNaoEnd hdesc_le_cp1)
    hcp1_300 hMaxOld.2 hMaxFine hMaxOld_h hMaxFine_h hNumA_h hNumA'_h hoff_in
    (by rw [hsum_in, rfMulD3]; exact hcp_end_w)
    (by rw [hsum_in]; exact hoi_lt_w)
    ((hu5_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans h4_t6)
    ((hu5_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans h4_wa)
    ((hu5_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans h4_wc)
    ((hu5_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans h4_we)
    h5_hp h5_a2 (rfHeadS hb)
  have hb := rfTailS hb hr6
  have hu6 := (evalMemStmt_props w R A u Dc hw1 ru5 _ u5 o0 u6 o0 ru6 e6 hu5).2
  let segsIn : Fin (S.inDeg v) → List (ℕ × ℕ × ℕ) := fun i =>
    (List.finRange (fineList (cA.symm (S.inSlots v i).1)).length).map fun q =>
      let c := cA.symm (S.inSlots v i).1
      let e := fineEl c q
      (S.inOff v i + finPrefixTake (fun q' => sh'.b (cA' (fineEl c q'))) q.val,
        w0 (naoP + 2 * e.val + 1), sh'.b (cA' e))
  let cpIn := ((List.finRange (S.inDeg v)).map fun i => segsIn i).flatten
  have hcpIn_len : cpIn.length = iD := by
    rw [list_flatten_finRange_len segsIn (S.inDeg v) le_rfl, finPrefixTake_full]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_in
    dsimp only [segsIn]; rw [List.length_map, List.length_finRange]
  have h6_hp : u6 dvHeap = hpD + sz :=
    u6_hp.trans ((congrArg (cpPtr + 3 * oD + 3 * ·) hcpIn_len).trans
      ((rfMulD3 cpPtr oD iD).trans hcp_end_eq))
  have h6_a2 : u6 dvAcc2 = oD + iD := u6_cnt.trans (congrArg (oD + ·) hcpIn_len)
  have hu6_fr : ∀ a, 32 ≤ a → a ∉ buildRefineCopySideClobs →
      (a < cpPtr + 3 * oD ∨ hpD + sz ≤ a) → u6 a = u5 a :=
    fun a ha hn hrg => uf6 a ha hn (h6_hp.symm ▸ hrg)
  have hfr06 : ∀ a, 32 ≤ a → a ∉ rfDescBodyClobs →
      (a < cpPtr ∨ hpD + sz ≤ a) → u6 a = w0 a := fun a ha hn hrg =>
    (hu6_fr a ha (rfSubMem (by decide) hn) (rfRgWiden hcp_le_cp1 le_rfl hrg)).trans
      ((hu5_fr a ha (rfSubMem (by decide) hn)
        (rfRgWiden le_rfl (by
          rw [← hcp_end_eq, ← rfMulD3]; exact Nat.le_add_right _ _) hrg)).trans
        (hfr04 a ha (rfSubMem (by decide) hn)))
  have h6_v : u6 dvV = k.val :=
    (hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans hv
  have h6_ch : u6 dvChArrPtr = hpD :=
    (hu6_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp1_300))).trans
      ((hu5_fr _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans
        ((hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans hv2)))
  have h6_p1 : u6 dvP1 = descPtr :=
    (hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans hp1
  have h6_wd : u6 dvWorkD = nBitsP :=
    (hfr06 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hcp300))).trans hwd
  have hnbk300 : 300 ≤ nBitsP + k.val := rfGeAdd h32_nb _
  have hnbk_lt : nBitsP + k.val < descPtr := rfAddLtOfLe hNbEnd k.isLt
  have h6_nb : u6 (nBitsP + k.val) = S'.nBits w' :=
    (hfr06 _ (rfGe32 hnbk300) (rfNotMem300 rfDescBody_lt300 hnbk300)
      (Or.inl (lt_of_lt_of_le hnbk_lt hdesc_le_cp))).trans hNB
  obtain ⟨u7, ru7, e7, hr7, hu7, h7_0, h7_1, h7_2, uf7⟩ := rfStoreTripleCh R A u Dc hw
    o0 ru6 hu6 hhpD300 hcp_w h6_ch h6_v h6_a2 (rfHeadS hb)
  have hb := rfTailS hb hr7
  obtain ⟨u8, ru8, e8, hr8, h8_0, h8_1, h8_2, h8_4, h8_5, h8_6, uf8⟩ := rfWrite7Desc R A u Dc hw
    o0 ru7 hu7 h32_desc h32_nb hk_h
    (lt_of_lt_of_le (rfAddLtOfLe hdk_le_D (by decide)) (Nat.le_of_lt (rfLtOfAddLt hcp_w)))
    (lt_trans hnbk_lt hdesc_w)
    ((rfFrRegRg uf7 hhpD300 (by decide)).trans h6_p1)
    ((rfFrRegRg uf7 hhpD300 (by decide)).trans h6_v)
    ((rfFrRegRg uf7 hhpD300 (by decide)).trans h6_wd)
    ((rfFrRegRg uf7 hhpD300 (by decide)).trans h6_ch)
    ((uf7 _ (rfGe32 hnbk300) (Or.inl (lt_of_lt_of_le hnbk_lt hdesc_le_D))).trans h6_nb)
    (rfHeadL hb)
  have hcp_eq : cp = cpOut ++ cpIn := by
    rw [hCp]
    congr 1
    · congr 1; refine List.map_congr_left fun i _ => List.map_congr_left fun q _ => ?_
      let e := fineEl (cA.symm (S.outSlots v i).1) q
      have hmem : e.val ∈ (List.finRange (S'.outDeg w')).map
          (fun j => (cA'.symm (S'.outSlots w' j).1).val) := by
        rw [hOutList]
        refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨e, List.getElem_mem q.isLt, rfl⟩
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
      have he_eq : (S'.outSlots w' j).1 = cA' e := by
        apply cA'.symm.injective; rw [cA'.symm_apply_apply]; exact Fin.ext hj
      obtain ⟨k0, j0, hk0, hv0⟩ := (hNao e).1
      have hkk : k0 = k := cW.injective
        (((S'.outSlots (cW k0) j0).2.symm.trans (congrArg sh'.src (hk0.trans he_eq.symm))).trans
          (S'.outSlots w' j).2)
      subst k0
      dsimp only [segsOut, fineEl]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact (rfSumIteSlot (S'.outSlots (cW k)) (S'.outOff (cW k)) j0 (cA' e) hk0).trans hv0.symm
    · congr 1; refine List.map_congr_left fun i _ => List.map_congr_left fun q _ => ?_
      let e := fineEl (cA.symm (S.inSlots v i).1) q
      have hmem : e.val ∈ (List.finRange (S'.inDeg w')).map
          (fun j => (cA'.symm (S'.inSlots w' j).1).val) := by
        rw [hInList]
        refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨e, List.getElem_mem q.isLt, rfl⟩
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
      have he_eq : (S'.inSlots w' j).1 = cA' e := by
        apply cA'.symm.injective; rw [cA'.symm_apply_apply]; exact Fin.ext hj
      obtain ⟨k1, j1, hk1, hv1'⟩ := (hNao e).2
      have hkk : k1 = k := cW.injective
        (((S'.inSlots (cW k1) j1).2.symm.trans (congrArg sh'.dst (hk1.trans he_eq.symm))).trans
          (S'.inSlots w' j).2)
      subst k1
      dsimp only [segsIn, fineEl]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact (rfSumIteSlot (S'.inSlots (cW k)) (S'.inOff (cW k)) j1 (cA' e) hk1).trans hv1'.symm
  have hcp_len : cp.length = oD + iD := by
    rw [hcp_eq, List.length_append, hcpOut_len, hcpIn_len]
  have h8_hi : ∀ x, hpD ≤ x → u8 x = u7 x := fun x hx =>
    let hx3 := le_trans hhpD300 hx
    uf8 x (rfGe32 hx3) (rfNe300' (by decide) hx3) (Or.inr (le_trans hdk_le_D hx))
  have h8_hp : u8 dvHeap = hpD + sz :=
    (uf8 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hdk300))).trans
      ((rfFrRegRg uf7 hhpD300 (by decide)).trans h6_hp)
  have hrow_ok : rfDescRowOK u8 descPtr (descPtr + 7 * numV) (hpD + sz) k.val
      (S'.nBits w') cp := by
    dsimp only [rfDescRowOK]
    rw [h8_6]
    have hcp_le_end : cpPtr ≤ hpD + sz := hcp_end_eq ▸ Nat.le_add_right _ _
    refine ⟨h8_0, h8_1, h8_2, h8_4, h8_5, hDesc_le, hcp_le_end,
      (h8_hi hpD le_rfl).trans h7_0, fun _ => ?_,
      ((h8_hi _ (Nat.le_add_right _ _)).trans h7_2).trans hcp_len.symm⟩
    rw [(h8_hi _ (Nat.le_add_right _ _)).trans h7_1]
    refine ⟨le_trans hDesc_le (Nat.le_add_right _ _),
      by rw [hcp_len]; exact le_of_eq hcp_end_eq, fun j => ?_⟩
    have h86 : ∀ m, u8 (cpPtr + 3 * j.val + m) = u6 (cpPtr + 3 * j.val + m) := fun m =>
      let hge : cpPtr ≤ cpPtr + 3 * j.val + m := rfGeAdd2 le_rfl _ _
      (h8_hi _ (le_trans (Nat.le_add_right _ _) hge)).trans
        (uf7 _ (rfGe32 (le_trans hcp300 hge)) (Or.inr hge))
    by_cases hlo : j.val < cpOut.length
    · have hget := rfGetAppendL hcp_eq j hlo
      have hlo' : j.val < oD := hcpOut_len ▸ hlo
      have h65 : ∀ m, m < 3 → u6 (cpPtr + 3 * j.val + m) = u5 (cpPtr + 3 * j.val + m) :=
        fun m hm =>
          let h3 := rfGeAdd2 hcp300 (3 * j.val) m
          hu6_fr _ (rfGe32 h3) (rfNotMem300 rfCopyClobs_lt300 h3)
            (Or.inl (rfStrideLt hlo' hm le_rfl))
      obtain ⟨a, b, c⟩ := u5_cp ⟨j.val, hlo⟩
      rw [hget]
      exact ⟨(h86 0).trans ((h65 0 (by decide)).trans a),
        (h86 1).trans ((h65 1 (by decide)).trans b),
        (h86 2).trans ((h65 2 (by decide)).trans c)⟩
    · have hj_sum : j.val < cpOut.length + cpIn.length :=
        j.isLt.trans_eq ((congrArg List.length hcp_eq).trans List.length_append)
      have hj2 : j.val - cpOut.length < cpIn.length := rfSubDiffLt hj_sum hlo
      have hget := rfGetAppendR hcp_eq j hlo hj2
      have haddr : cpPtr + 3 * j.val = cpPtr + 3 * oD + 3 * (j.val - cpOut.length) := by
        rw [hcpOut_len]; exact rfMulSub3 (hcpOut_len ▸ hlo)
      obtain ⟨a, b, c⟩ := u6_cp ⟨j.val - cpOut.length, hj2⟩
      rw [hget]
      exact ⟨(h86 0).trans (by rw [Nat.add_zero, haddr]; exact a),
        (h86 1).trans (by rw [haddr]; exact b),
        (h86 2).trans (by rw [haddr]; exact c)⟩
  refine ⟨u8, ru8,
    hMemStmt_seq_eq hw1 hw0 e1 (hMemStmt_seq_eq hw1 hu1 e2 (hMemStmt_seq_eq hw1 hu2 e3
      (hMemStmt_seq_eq hw1 hu3 e4 (hMemStmt_seq_eq hw1 hu4 e5 (hMemStmt_seq_eq hw1 hu5 e6
        (hMemStmt_seq_eq hw1 hu6 e7 e8)))))),
    rfTailL hb hr8, h8_hp, hrow_ok, fun x hx hn hrd hrp => ?_⟩
  exact (uf8 x hx (rfNeOfNotMem (by decide) hn) hrd).trans
    ((uf7 x hx (rfRgWiden le_rfl (hcp_end_eq ▸ Nat.le_add_right _ _) hrp)).trans
      (hfr06 x hx hn (rfRgWiden (Nat.le_add_right _ _) le_rfl hrp)))

private lemma rfDescLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (St : FlatStep D S S' lib 2)
    {numV numA numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numV ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc)
    (fineList : Fin numA → List (Fin numA'))
    (hπ : ∀ vIdx : Fin numV, D.π (cV vIdx) = cW vIdx)
    (hOutList : ∀ vIdx : Fin numV,
      (List.finRange (S'.outDeg (cW vIdx))).map
          (fun j => (cA'.symm (S'.outSlots (cW vIdx) j).1).val) =
      ((List.finRange (S.outDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S.outSlots (cV vIdx) i).1)).map (·.val)).flatten)
    (hInList : ∀ vIdx : Fin numV,
      (List.finRange (S'.inDeg (cW vIdx))).map
          (fun j => (cA'.symm (S'.inSlots (cW vIdx) j).1).val) =
      ((List.finRange (S.inDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S.inSlots (cV vIdx) i).1)).map (·.val)).flatten)
    (hFineSum : ∀ c : Fin numA, ∑ q : Fin (fineList c).length,
      sh'.b (cA' ((fineList c)[q.val]'q.isLt)) = sh.b (cA c))
    (hCh : ∀ vIdx : Fin numV, St.children (cW vIdx) = [⟨cV vIdx, hπ vIdx⟩])
    (hTau : ∀ w', St.τ w' = 0)
    (hPK : ∀ w', (St.pK w').numHid = 0 ∧ (St.pK w').ops = [])
    (hCp : ∀ vIdx : Fin numV,
      St.copies (cW vIdx) ⟨0, by rw [hCh vIdx]; simp⟩ =
      ((List.finRange (S.outDeg (cV vIdx))).map fun i =>
        (List.finRange (fineList (cA.symm (S.outSlots (cV vIdx) i).1)).length).map fun q =>
          let c := cA.symm (S.outSlots (cV vIdx) i).1
          let e := (fineList c)[q.val]'q.isLt
          (S.outOff (cV vIdx) i + finPrefixTake (fun q' =>
            sh'.b (cA' ((fineList c)[q'.val]'q'.isLt))) q.val,
           ∑ j : Fin (S'.outDeg (cW vIdx)),
             if (S'.outSlots (cW vIdx) j).1 = cA' e then S'.outOff (cW vIdx) j else 0,
           sh'.b (cA' e))).flatten ++
      ((List.finRange (S.inDeg (cV vIdx))).map fun i =>
        (List.finRange (fineList (cA.symm (S.inSlots (cV vIdx) i).1)).length).map fun q =>
          let c := cA.symm (S.inSlots (cV vIdx) i).1
          let e := (fineList c)[q.val]'q.isLt
          (S.inOff (cV vIdx) i + finPrefixTake (fun q' =>
            sh'.b (cA' ((fineList c)[q'.val]'q'.isLt))) q.val,
           ∑ j : Fin (S'.inDeg (cW vIdx)),
             if (S'.inSlots (cW vIdx) j).1 = cA' e then S'.inOff (cW vIdx) j else 0,
           sh'.b (cA' e))).flatten)
    {wm : ℕ → ℕ} (om : ℕ → ℕ)
    (rem oldFg oldVTbl fineHdrPtr arcInPtr nBitsP naoP hpLo descPtr maxOldDeg maxFineLen : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (h32_lo : 300 ≤ hpLo) (hLoDesc : hpLo ≤ descPtr)
    (hFG : FGMem wm oldFg S cV cA hpLo descPtr) (hov_eq : wm (oldFg + 2) = oldVTbl)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ descPtr)
    (h32_ai : 0 < numA' → 300 ≤ arcInPtr) (hAiEnd : arcInPtr + 3 * numA' ≤ descPtr)
    (h32_nb : 300 ≤ nBitsP) (hNbEnd : nBitsP + numV ≤ descPtr)
    (h32_nao : 300 ≤ naoP) (hNaoEnd : naoP + 2 * numA' ≤ descPtr)
    (hFine : ∀ c : Fin numA, let fP := wm (fineHdrPtr + 2 * c.val)
      wm (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ descPtr) ∧
      ∀ q : Fin (fineList c).length, wm (fP + q.val) = ((fineList c)[q.val]'q.isLt).val)
    (hArcW : ∀ e : Fin numA', wm (arcInPtr + 3 * e.val + 2) = sh'.b (cA' e))
    (hNB : ∀ k : Fin numV, wm (nBitsP + k.val) = S'.nBits (cW k))
    (hNao : ∀ e : Fin numA',
      (∃ (k0 : Fin numV) (j0 : Fin (S'.outDeg (cW k0))),
        (S'.outSlots (cW k0) j0).1 = cA' e ∧ wm (naoP + 2 * e.val) = S'.outOff (cW k0) j0) ∧
      (∃ (k1 : Fin numV) (j1 : Fin (S'.inDeg (cW k1))),
        (S'.inSlots (cW k1) j1).1 = cA' e ∧ wm (naoP + 2 * e.val + 1) = S'.inOff (cW k1) j1))
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxFine : ∀ c, (fineList c).length ≤ maxFineLen)
    (hMaxOld_h : maxOldDeg < 2 ^ (w - 1)) (hMaxFine_h : maxFineLen < 2 ^ (w - 1))
    (hNumV_h : numV < 2 ^ (w - 1)) (hNumA_h : numA < 2 ^ (w - 1))
    (hNumA'_h : numA' < 2 ^ (w - 1))
    (hHpEnd : descPtr + 7 * numV +
      ∑ k : Fin numV, (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k))) < 2 ^ w)
    (hp2 : wm dvP2 = numV) (hwg : wm dvWorkG = oldVTbl) (hwa : wm dvWorkA = fineHdrPtr)
    (hwc : wm dvWorkC = arcInPtr) (hwd : wm dvWorkD = nBitsP) (hwe : wm dvWorkE = naoP)
    (hp1 : wm dvP1 = descPtr) (hhp : wm dvHeap = descPtr + 7 * numV)
    (hrem : 126 + numV * rfDescVCost maxOldDeg maxFineLen w ≤ rem) :
    let hpAfter := descPtr + 7 * numV +
      ∑ k : Fin numV, (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k)))
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange dvV dvVBnd (eC 0) (eV dvP2) rfDescBody)
        wm om rem = some (wm', om, rem') ∧
      rem - (126 + numV * rfDescVCost maxOldDeg maxFineLen w) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧ wm' dvHeap = hpAfter ∧
      StepDescMem wm' descPtr numV St cV cW hpLo hpAfter ∧
      (∀ x, 32 ≤ x → x ∉ rfDescLoopClobs →
        (x < descPtr ∨ hpAfter ≤ x) → wm' x = wm x) := by
  intro hpAfter
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  rcases hFG with ⟨_, _, hf_lo, hf_r0, hf_r1, hf_r2, hfg_v, _⟩
  rw [hov_eq] at hf_r0 hf_r1 hfg_v
  have h32_desc : 300 ≤ descPtr := le_trans h32_lo hLoDesc
  let hpD0 := descPtr + 7 * numV
  have h32_d0 : 300 ≤ hpD0 := rfGeAdd h32_desc _
  have h32_ov : 300 ≤ oldVTbl :=
    le_trans h32_lo (le_trans hf_lo (rfLeOfAddLe hf_r0))
  have hOvEnd : oldVTbl + 5 * numV ≤ descPtr := le_trans hf_r1 (rfLeOfAddLe hf_r2)
  let vSz : Fin numV → ℕ := fun k => 3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k))
  let cpOf : Fin numV → List (ℕ × ℕ × ℕ) :=
    fun k => St.copies (cW k) ⟨0, by rw [hCh k]; simp⟩
  let InvD : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    n ≤ numV ∧ w0 dvVBnd = numV ∧ w0 dvV = numV - n ∧
    w0 dvHeap = hpD0 + finPrefixTake vSz (numV - n) ∧
    (∀ k : Fin numV, k.val < numV - n →
      rfDescRowOK w0 descPtr hpD0 (hpD0 + finPrefixTake vSz (numV - n))
        k.val (S'.nBits (cW k)) (cpOf k)) ∧
    (∀ x, 32 ≤ x → x ∉ rfDescLoopClobs →
      (x < descPtr ∨ hpD0 + finPrefixTake vSz (numV - n) ≤ x) → w0 x = wm x)
  obtain ⟨wm', rem', hev, hr, hwm', hI0⟩ := rfFor0V R A u Dc hw1 h294
    dvV dvVBnd dvP2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfDescBody rfDescBody_noStoreOut (rfDescVCost maxOldDeg maxFineLen w)
    (rfDescVCost_ge maxOldDeg maxFineLen w) om rem numV numV hwm hp2 le_rfl InvD
    (fun _ _ _ heq ⟨hn, hb, hv, hh, hrows, hk⟩ =>
      ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hv,
        (heq _ (by decide)).symm.trans hh,
        fun k hk' => rfDescRowOK_frame le_rfl
          (fun m _ => (heq _ (rfGe32 (rfGeAdd2 h32_desc _ m))).symm)
          (fun x hlo _ => (heq x (rfGe32 (le_trans h32_d0 hlo))).symm) (hrows k hk'),
        fun x hx hn1 hrg => (heq x hx).symm.trans (hk x hx hn1 hrg)⟩)
    (fun w2 h2 => by
      refine ⟨le_rfl, ?_, ?_, ?_, fun _ hk => by rw [Nat.sub_self] at hk; omega,
        fun x hx hn _ => ?_⟩
      · rw [h2 _ (by decide), Function.update_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self,
          Nat.sub_self]
      · rw [h2 _ (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hhp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
      · rw [h2 x hx, Function.update_of_ne (rfNeOfNotMem (by decide) hn),
          Function.update_of_ne (rfNeOfNotMem (by decide) hn)])
    (fun _ _ ⟨hn, hb, hv, _⟩ => ⟨hb, hv, fun h0 => hv ▸ rfSubLt h0 hn⟩)
    (fun n w0 o0 r0 hn_pos ⟨hn_le, hbv, hv, hh, hrows, hkeep⟩ hw0 hr0 => by
      let k : Fin numV := ⟨numV - n, rfSubLt hn_pos hn_le⟩
      let pref := finPrefixTake vSz k.val
      let hpD := hpD0 + pref
      have hsub : numV - (n - 1) = k.val + 1 := rfSubPred hn_pos hn_le
      have hsucc : finPrefixTake vSz (k.val + 1) = pref + vSz k :=
        finPrefixTake_succ vSz k.isLt
      have hpref_le : pref + vSz k ≤ ∑ j : Fin numV, vSz j :=
        hsucc ▸ finPrefixTake_le vSz (k.val + 1)
      have hhpD_end_w : hpD + vSz k < 2 ^ w := by
        dsimp only [hpD]; rw [Nat.add_assoc]; exact rfAddLt hHpEnd hpref_le
      have h0_mem : ∀ a, 300 ≤ a → a < descPtr → w0 a = wm a := fun a ha hlt =>
        hkeep a (rfGe32 ha) (rfNotMem300 rfDescLoop_lt300 ha) (Or.inl hlt)
      have h0_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ rfDescLoopClobs → w0 s = wm s :=
        fun s h1 h2 hn => hkeep s h1 hn (Or.inl (rfLt300 h2 h32_desc))
      have hrow_k : ∀ d, d < 5 → w0 (oldVTbl + 5 * k.val + d) = wm (oldVTbl + 5 * k.val + d) :=
        fun d hd => h0_mem _ (rfGeAdd2 h32_ov _ d) (rfStrideLt k.isLt hd hOvEnd)
      obtain ⟨vo, vi, vn, vop, vip⟩ := hfg_v k
      obtain ⟨u8, ru8, ev8, hr8, h8_hp, h8_row, hf8⟩ := rfDescStep R A u Dc hw
        cV cA cW cA' fineList k (cpOf k) (hOutList k) (hInList k) hFineSum (hCp k)
        o0 r0 oldVTbl fineHdrPtr arcInPtr nBitsP naoP descPtr hpD maxOldDeg maxFineLen hw0
        h32_ov hOvEnd h32_fh hFhEnd h32_ai hAiEnd h32_nb hNbEnd h32_nao hNaoEnd
        h32_desc (Nat.le_add_right _ _)
        (by
          dsimp only
          rw [hrow_k 3 (by decide), hrow_k 4 (by decide)]
          refine ⟨(hrow_k 0 (by decide)).trans vo, (hrow_k 1 (by decide)).trans vi,
            (hrow_k 2 (by decide)).trans vn, fun hp => ?_, fun hp => ?_⟩
          · obtain ⟨a, b, hj⟩ := vop hp
            exact ⟨le_trans h32_lo a, b, fun j =>
              ⟨(h0_mem _ (rfGeAdd (le_trans h32_lo a) _)
                (rfStrideLt0 j.isLt (by decide) b)).trans (hj j).1,
               (h0_mem _ (rfGeAdd2 (le_trans h32_lo a) _ _)
                (rfStrideLt j.isLt (by decide) b)).trans (hj j).2⟩⟩
          · obtain ⟨a, b, hj⟩ := vip hp
            exact ⟨le_trans h32_lo a, b, fun j =>
              ⟨(h0_mem _ (rfGeAdd (le_trans h32_lo a) _)
                (rfStrideLt0 j.isLt (by decide) b)).trans (hj j).1,
               (h0_mem _ (rfGeAdd2 (le_trans h32_lo a) _ _)
                (rfStrideLt j.isLt (by decide) b)).trans (hj j).2⟩⟩)
        (fun c => by
          have hfh := h32_fh (Nat.zero_lt_of_lt c.isLt)
          obtain ⟨fl, fbd, fel⟩ := hFine c
          dsimp only
          rw [h0_mem _ (rfGeAdd hfh _) (rfStrideLt0 c.isLt (by decide) hFhEnd)]
          exact ⟨(h0_mem _ (rfGeAdd2 hfh _ _) (rfStrideLt c.isLt (by decide) hFhEnd)).trans fl,
            fbd, fun q =>
              let ⟨a, b⟩ := fbd (Nat.zero_lt_of_lt q.isLt)
              (h0_mem _ (rfGeAdd a _) (rfAddLtOfLe b q.isLt)).trans (fel q)⟩)
        (fun e => (h0_mem _ (rfGeAdd2 (h32_ai (Nat.zero_lt_of_lt e.isLt)) _ _)
          (rfStrideLt e.isLt (by decide) hAiEnd)).trans (hArcW e))
        ((h0_mem _ (rfGeAdd h32_nb _) (rfAddLtOfLe hNbEnd k.isLt)).trans (hNB k))
        (fun e => by
          rw [h0_mem _ (rfGeAdd h32_nao _) (rfStrideLt0 e.isLt (by decide) hNaoEnd),
            h0_mem _ (rfGeAdd2 h32_nao _ _) (rfStrideLt e.isLt (by decide) hNaoEnd)]
          exact hNao e)
        (hMaxOld (cV k)) hMaxFine hMaxOld_h hMaxFine_h hNumV_h hNumA_h hNumA'_h hhpD_end_w hv
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hwg)
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hwa)
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hwc)
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hwd)
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hwe)
        ((h0_reg _ (by decide) (by decide) (by decide)).trans hp1) hh hr0
      have hdk300 : 300 ≤ descPtr + 7 * k.val := rfGeAdd h32_desc _
      have hhpD300 : 300 ≤ hpD := rfGeAdd h32_d0 _
      have hdk_le_d0 : descPtr + 7 * k.val + 7 ≤ hpD0 := rfStrideLe k.isLt le_rfl
      have h8_v : u8 dvV = w0 dvV :=
        hf8 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hdk300))
          (Or.inl (rfLt300 (by decide) hhpD300))
      have h8_b : u8 dvVBnd = w0 dvVBnd :=
        hf8 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) hdk300))
          (Or.inl (rfLt300 (by decide) hhpD300))
      have hhp_eq : hpD + vSz k = hpD0 + (pref + vSz k) := Nat.add_assoc _ _ _
      refine ⟨u8, ru8, ev8, hr8, h8_v, h8_b, rfSubPredLe hn_le, ?_, ?_, ?_,
        fun k' hk' => ?_, fun x hx hn hrg => ?_⟩
      · rw [Function.update_of_ne (by decide), h8_b, hbv]
      · rw [Function.update_self, hv, hsub]
      · rw [Function.update_of_ne (by decide), h8_hp, hsub, hsucc, hhp_eq]
      · rw [hsub] at hk' ⊢; rw [hsucc, ← hhp_eq]
        by_cases hlt : k'.val < k.val
        · refine rfDescRowOK_frame (Nat.le_add_right _ _) (fun m hm => ?_) (fun x hlo hhi => ?_)
            (hrows k' hlt)
          · have hm3 : 300 ≤ descPtr + 7 * k'.val + m := rfGeAdd2 h32_desc _ m
            have hm_lt : descPtr + 7 * k'.val + m < descPtr + 7 * k.val :=
              rfStridePrev hlt hm
            rw [rfUpdHi (by decide) hm3]
            exact hf8 _ (rfGe32 hm3) (rfNotMem300 rfDescBody_lt300 hm3) (Or.inl hm_lt)
              (Or.inl (lt_of_lt_of_le hm_lt
                (le_trans (rfLeOfAddLe hdk_le_d0) (Nat.le_add_right _ _))))
          · have hx3 : 300 ≤ x := le_trans h32_d0 hlo
            rw [rfUpdHi (by decide) hx3]
            exact hf8 x (rfGe32 hx3) (rfNotMem300 rfDescBody_lt300 hx3)
              (Or.inr (le_trans hdk_le_d0 hlo)) (Or.inl hhi)
        · have heq : k' = k := Fin.ext (rfEqOfLtSucc hk' hlt)
          subst heq
          exact rfDescRowOK_frame le_rfl
            (fun m _ => rfUpdHi (by decide) (rfGeAdd hdk300 m))
            (fun x hlo _ => rfUpdHi (by decide) (le_trans h32_d0 hlo)) h8_row
      · rw [hsub, hsucc, ← hhp_eq] at hrg
        rw [Function.update_of_ne (rfNeOfNotMem (by decide) hn)]
        have hdesc_le_D : descPtr ≤ hpD := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hrd : x < descPtr + 7 * k.val ∨ descPtr + 7 * k.val + 7 ≤ x :=
          rfRgWiden (Nat.le_add_right _ _)
            (le_trans hdk_le_d0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hrg
        have hrp : x < hpD ∨ hpD + vSz k ≤ x := rfRgWiden hdesc_le_D le_rfl hrg
        have hrg0 : x < descPtr ∨ hpD ≤ x := rfRgWiden le_rfl (Nat.le_add_right _ _) hrg
        exact (hf8 x hx (rfSubMem (by decide) hn) hrd hrp).trans (hkeep x hx hn hrg0))
    hrem
  rcases hI0 with ⟨_, _, _, hhp', hrows', hfr'⟩
  rw [Nat.sub_zero, finPrefixTake_full] at hhp' hrows' hfr'
  have hLo_d0 : hpLo ≤ hpD0 := le_trans hLoDesc (Nat.le_add_right _ _)
  refine ⟨wm', rem', hev, hr, hwm', hhp', fun k => ?_, hfr'⟩
  rcases hrows' k k.isLt with ⟨d0, d1, d2, d4, d5, clo, chi, c0, c1, c2⟩
  have hch_len : (St.children (cW k)).length = 1 := by rw [hCh k]; rfl
  refine ⟨d0, d1.trans (hTau (cW k)).symm, d2.trans (hPK (cW k)).1.symm,
    fun hp => by simp [(hPK (cW k)).2] at hp,
    d4.trans (by rw [(hPK (cW k)).2]; rfl), d5.trans hch_len.symm,
    fun _ => ⟨le_trans hLo_d0 clo, by rw [hch_len, Nat.mul_one]; exact chi, fun i => ?_⟩⟩
  have hi0 : i = ⟨0, by rw [hCh k]; simp⟩ := Fin.ext (Nat.lt_one_iff.mp (hch_len ▸ i.isLt))
  subst hi0
  dsimp only
  rw [Nat.mul_zero, Nat.add_zero]
  have hch0 : ((St.children (cW k))[0]'(by rw [hCh k]; simp)).1 = cV k :=
    congrArg Subtype.val (rfGetSingleton (hCh k) ⟨0, by rw [hCh k]; simp⟩)
  refine ⟨c0.trans (by rw [hch0, cV.symm_apply_apply]), fun hcp => ?_, c2⟩
  obtain ⟨plo, phi, pj⟩ := c1 hcp
  exact ⟨le_trans hLo_d0 plo, phi, pj⟩

lemma evalMemStmt_hBuildRefine {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : sh.Factors} (Cf : CanonSymFactors S F lib)
    (St : FlatStep D S S' lib 2)
    {numV numA numA' : ℕ} (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc)
    (cW : Fin numV ≃ sh'.Pos) (cA' : Fin numA' ≃ sh'.Arc)
    (fineList : Fin numA → List (Fin numA'))
    (hπ : ∀ vIdx : Fin numV, D.π (cV vIdx) = cW vIdx)
    (hOutList : ∀ vIdx : Fin numV,
      (List.finRange (S'.outDeg (cW vIdx))).map
          (fun j => (cA'.symm (S'.outSlots (cW vIdx) j).1).val) =
      ((List.finRange (S.outDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S.outSlots (cV vIdx) i).1)).map (·.val)).flatten)
    (hInList : ∀ vIdx : Fin numV,
      (List.finRange (S'.inDeg (cW vIdx))).map
          (fun j => (cA'.symm (S'.inSlots (cW vIdx) j).1).val) =
      ((List.finRange (S.inDeg (cV vIdx))).map fun i =>
        (fineList (cA.symm (S.inSlots (cV vIdx) i).1)).map (·.val)).flatten)
    (hFineSum : ∀ c : Fin numA, ∑ k : Fin (fineList c).length,
      sh'.b (cA' ((fineList c)[k.val]'k.isLt)) = sh.b (cA c))
    (hCh : ∀ vIdx : Fin numV, St.children (cW vIdx) = [⟨cV vIdx, hπ vIdx⟩])
    (hTau : ∀ w', St.τ w' = 0)
    (hPK : ∀ w', (St.pK w').numHid = 0 ∧ (St.pK w').ops = [])
    (hCp : ∀ vIdx : Fin numV,
      St.copies (cW vIdx) ⟨0, by rw [hCh vIdx]; simp⟩ =
      ((List.finRange (S.outDeg (cV vIdx))).map fun i =>
        (List.finRange (fineList (cA.symm (S.outSlots (cV vIdx) i).1)).length).map fun k =>
          let c := cA.symm (S.outSlots (cV vIdx) i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.outOff (cV vIdx) i + finPrefixTake (fun q =>
            sh'.b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.outDeg (cW vIdx)),
             if (S'.outSlots (cW vIdx) j).1 = cA' e then S'.outOff (cW vIdx) j else 0,
           sh'.b (cA' e))).flatten ++
      ((List.finRange (S.inDeg (cV vIdx))).map fun i =>
        (List.finRange (fineList (cA.symm (S.inSlots (cV vIdx) i).1)).length).map fun k =>
          let c := cA.symm (S.inSlots (cV vIdx) i).1
          let e := (fineList c)[k.val]'k.isLt
          (S.inOff (cV vIdx) i + finPrefixTake (fun q =>
            sh'.b (cA' ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S'.inDeg (cW vIdx)),
             if (S'.inSlots (cW vIdx) j).1 = cA' e then S'.inOff (cW vIdx) j else 0,
           sh'.b (cA' e))).flatten)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (oldFg opsPtr fineHdrPtr arcInPtr hpLo mid1 hpInit maxOldDeg maxFineLen maxNewDeg
      maxArgs : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (Cf.p v).ops, op.argsLen ≤ maxArgs)
    (hArgs_half : maxArgs < 2 ^ (w - 1))
    (h32_lo : 300 ≤ hpLo) (hLoMid : hpLo ≤ mid1) (hMidInit : mid1 ≤ hpInit)
    (h32_ops : 300 ≤ opsPtr) (hOpsEnd : opsPtr + 4 * numV ≤ mid1)
    (h32_fh : 0 < numA → 300 ≤ fineHdrPtr) (hFhEnd : fineHdrPtr + 2 * numA ≤ hpInit)
    (h32_ai : 0 < numA' → 300 ≤ arcInPtr) (hAiEnd : arcInPtr + 3 * numA' ≤ hpInit)
    (hFG : FGMem wm oldFg S cV cA hpLo mid1)
    (hOpsArr : OpsArrMem wm opsPtr numV cV Cf hpLo mid1)
    (hFine : ∀ c : Fin numA, let fP := wm (fineHdrPtr + 2 * c.val)
      wm (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
      (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ hpInit) ∧
      ∀ k : Fin (fineList c).length, wm (fP + k.val) = ((fineList c)[k.val]'k.isLt).val)
    (hArcIn : ∀ e : Fin numA',
      wm (arcInPtr + 3 * e.val) = (cW.symm (sh'.src (cA' e))).val ∧
      wm (arcInPtr + 3 * e.val + 1) = (cW.symm (sh'.dst (cA' e))).val ∧
      wm (arcInPtr + 3 * e.val + 2) = sh'.b (cA' e))
    (hMaxOld : ∀ v, S.outDeg v ≤ maxOldDeg ∧ S.inDeg v ≤ maxOldDeg)
    (hMaxFine : ∀ c, (fineList c).length ≤ maxFineLen)
    (hMaxNew : ∀ v, S'.outDeg v ≤ maxNewDeg ∧ S'.inDeg v ≤ maxNewDeg)
    (hMaxOld_half : maxOldDeg < 2 ^ (w - 1)) (hMaxFine_half : maxFineLen < 2 ^ (w - 1))
    (hMaxNew_half : maxNewDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumA'_half : numA' < 2 ^ (w - 1))
    (hNB_w : ∀ v, S'.nBits v < 2 ^ w)
    (hWires : ∀ v, ((applyFlatStep St heqLib hLibOK Cf).p v).numIn +
      ((applyFlatStep St heqLib hLibOK Cf).p v).numHid < 2 ^ w)
    (hHpEnd : hpInit + (4 * numV +
      ∑ vIdx : Fin numV, (S'.outDeg (cW vIdx) + S'.inDeg (cW vIdx))) +
      (4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
        ∑ k : Fin numV, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
      (7 * numV + ∑ vIdx : Fin numV,
        (3 + 3 * (S'.outDeg (cW vIdx) + S'.inDeg (cW vIdx)))) +
      (4 * numV + ∑ vIdx : Fin numV,
        (7 * ((applyFlatStep St heqLib hLibOK Cf).p (cW vIdx)).ops.length +
          2 * (((applyFlatStep St heqLib hLibOK Cf).p (cW vIdx)).ops.map
            (·.argsLen)).sum)) < 2 ^ w)
    (hFg : wm dvCurFg = oldFg) (hOps : wm dvCurOpsPtr = opsPtr)
    (hP2 : wm dvP2 = numV) (hTD : wm dvTmpD = numA')
    (hWA : wm dvWorkA = fineHdrPtr) (hWC : wm dvWorkC = arcInPtr)
    (hWD : wm dvWorkD = hpLo) (hHp : wm dvHeap = hpInit)
    {rem : ℕ}
    (hrem : buildRefineCost numV numA' maxOldDeg maxFineLen maxNewDeg
      (∑ vIdx : Fin numV, ((applyFlatStep St heqLib hLibOK Cf).p (cW vIdx)).ops.length)
      maxArgs w ≤ rem) :
    let Cnext := applyFlatStep St heqLib hLibOK Cf
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildRefine wm om rem = some (wm', om, rem') ∧
      rem - buildRefineCost numV numA' maxOldDeg maxFineLen maxNewDeg
        (∑ vIdx : Fin numV, (Cnext.p (cW vIdx)).ops.length) maxArgs w ≤ rem' ∧
      FGMem wm' (wm' dvCurFg) S' cW cA' hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvCurOpsPtr ∧ wm' dvCurOpsPtr + 4 * numV ≤ wm' dvHeap ∧
      OpsArrMem wm' (wm' dvCurOpsPtr) numV cW Cnext (wm' dvCurOpsPtr + 4 * numV) (wm' dvHeap) ∧
      hpInit ≤ wm' dvHeap ∧
      wm' dvHeap ≤ hpInit + (4 * numV +
        ∑ vIdx : Fin numV, (S'.outDeg (cW vIdx) + S'.inDeg (cW vIdx))) +
        (4 + 5 * numV + 3 * numA' + numV + 2 * numA' +
          ∑ k : Fin numV, 2 * (S'.outDeg (cW k) + S'.inDeg (cW k))) +
        (7 * numV + ∑ vIdx : Fin numV,
          (3 + 3 * (S'.outDeg (cW vIdx) + S'.inDeg (cW vIdx)))) +
        (4 * numV + ∑ vIdx : Fin numV,
          (7 * (Cnext.p (cW vIdx)).ops.length + 2 *
              ((Cnext.p (cW vIdx)).ops.map (·.argsLen)).sum)) ∧
      (∀ x, 32 ≤ x → x ∉ buildRefineClobs → (x < hpInit ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro Cnext
  obtain ⟨hw1, _, _, h294, _⟩ := rfW9 hw
  have hLoInit : hpLo ≤ hpInit := le_trans hLoMid hMidInit
  have h32_init : 300 ≤ hpInit := le_trans h32_lo hLoInit
  have hFG0 := hFG
  rcases hFG0 with ⟨_, _, hf_lo, hf_r0, hf_r1, hf_r2, hfg_v, _⟩
  let oldVTbl := wm (oldFg + 2)
  have hfg300 : 300 ≤ oldFg := le_trans h32_lo hf_lo
  have hov_lo : 300 ≤ oldVTbl := le_trans hfg300 (rfLeOfAddLe hf_r0)
  have hov_hi : oldVTbl + 5 * numV ≤ hpInit :=
    le_trans hf_r1 (le_trans (rfLeOfAddLe hf_r2) hMidInit)
  have hfg2_lt : oldFg + 2 < hpInit :=
    lt_of_lt_of_le (rfAddLtOfLe hf_r0 (by decide)) (rfLeOfAddLe hov_hi)
  let sO := ∑ k : Fin numV, S'.outDeg (cW k)
  let sI := ∑ k : Fin numV, S'.inDeg (cW k)
  let sOI := ∑ k : Fin numV, (S'.outDeg (cW k) + S'.inDeg (cW k))
  have hsOI : sOI = sO + sI := Finset.sum_add_distrib
  obtain ⟨h6A', _, hhp4_w, hhpO_w, hhpOI_w, hhpFG_w⟩ :=
    rfHpArith hsOI (rfSumOutDeg_eq S' cW cA') hHpEnd
  have h3A'_h : 3 * numA' < 2 ^ (w - 1) := rfThreeMulHalf hw1 h6A'
  have hfg2_w : oldFg + 2 < 2 ^ w := lt_trans hfg2_lt (rfLtOfAddLt hhp4_w)
  let outHdrPtr := hpInit
  let inHdrPtr := hpInit + 2 * numV
  let hpL0 := hpInit + 4 * numV
  have hih_end : inHdrPtr + 2 * numV = hpL0 := by
    dsimp only [inHdrPtr, hpL0]; rw [Nat.add_assoc, ← Nat.add_mul]
  have h32_ih : 300 ≤ inHdrPtr := rfGeAdd h32_init _
  have h32_l0 : 300 ≤ hpL0 := rfGeAdd h32_init _
  let outFlat : Fin numV → List ℕ := fun k =>
    ((List.finRange (S.outDeg (cV k))).map fun i =>
      (List.finRange (fineList (cA.symm (S.outSlots (cV k) i).1)).length).map fun q =>
        ((fineList (cA.symm (S.outSlots (cV k) i).1))[q.val]'q.isLt).val).flatten
  let inFlat : Fin numV → List ℕ := fun k =>
    ((List.finRange (S.inDeg (cV k))).map fun i =>
      (List.finRange (fineList (cA.symm (S.inSlots (cV k) i).1)).length).map fun q =>
        ((fineList (cA.symm (S.inSlots (cV k) i).1))[q.val]'q.isLt).val).flatten
  have hout_eq : ∀ k, outFlat k = (List.finRange (S'.outDeg (cW k))).map
      (fun j => (cA'.symm (S'.outSlots (cW k) j).1).val) := fun k =>
    (rfFlatMapVal_eq fun i => fineList (cA.symm (S.outSlots (cV k) i).1)).trans (hOutList k).symm
  have hin_eq : ∀ k, inFlat k = (List.finRange (S'.inDeg (cW k))).map
      (fun j => (cA'.symm (S'.inSlots (cW k) j).1).val) := fun k =>
    (rfFlatMapVal_eq fun i => fineList (cA.symm (S.inSlots (cV k) i).1)).trans (hInList k).symm
  have hout_len : ∀ k, (outFlat k).length = S'.outDeg (cW k) := fun k => by
    rw [hout_eq k, List.length_map, List.length_finRange]
  have hin_len : ∀ k, (inFlat k).length = S'.inDeg (cW k) := fun k => by
    rw [hin_eq k, List.length_map, List.length_finRange]
  have hsum_out : ∑ k : Fin numV, (outFlat k).length = sO :=
    Finset.sum_congr rfl fun k _ => hout_len k
  have hsum_in : ∑ k : Fin numV, (inFlat k).length = sI :=
    Finset.sum_congr rfl fun k _ => hin_len k
  have hfine_lift : ∀ {wm' : ℕ → ℕ} {hi : ℕ}, hpInit ≤ hi →
      (∀ a, 300 ≤ a → a < hpInit → wm' a = wm a) →
      ∀ c : Fin numA,
        wm' (fineHdrPtr + 2 * c.val) = wm (fineHdrPtr + 2 * c.val) ∧
        wm' (fineHdrPtr + 2 * c.val + 1) = (fineList c).length ∧
        (0 < (fineList c).length → 300 ≤ wm (fineHdrPtr + 2 * c.val) ∧
          wm (fineHdrPtr + 2 * c.val) + (fineList c).length ≤ hi) ∧
        ∀ q : Fin (fineList c).length,
          wm' (wm (fineHdrPtr + 2 * c.val) + q.val) = ((fineList c)[q.val]'q.isLt).val := by
    intro wm' hi hle hm c
    have hfh := h32_fh (Nat.zero_lt_of_lt c.isLt)
    obtain ⟨fl, fbd, fel⟩ := hFine c
    exact ⟨hm _ (rfGeAdd hfh _) (rfStrideLt0 c.isLt (by decide) hFhEnd),
      (hm _ (rfGeAdd2 hfh _ _) (rfStrideLt c.isLt (by decide) hFhEnd)).trans fl,
      fun hp => let ⟨a, b⟩ := fbd hp; ⟨a, le_trans b hle⟩,
      fun q =>
        let ⟨a, b⟩ := fbd (Nat.zero_lt_of_lt q.isLt)
        (hm _ (rfGeAdd a _) (rfAddLtOfLe b q.isLt)).trans (fel q)⟩
  let sOps := ∑ k : Fin numV, (Cnext.p (cW k)).ops.length
  have hbud := rfRemInit
    (rfTotalSum numV numA' maxOldDeg maxFineLen maxNewDeg sOps maxArgs w) hrem
  obtain ⟨w9, r9, evPro, hr9, hw9, h9_sm, h9_sn, h9_rk, h9_c2, h9_dp, h9_wg, h9_wb, h9_wc,
      h9_hp, hf09⟩ := rfPrologue R A u Dc hw om rem oldFg opsPtr fineHdrPtr arcInPtr hpLo hpInit
    numV oldVTbl hwm hfg300 hfg2_w rfl hNumV_half hhp4_w hFg hOps hWA hWC hWD hP2 hHp
    (rfHeadS hbud)
  have hbud := rfTailS hbud hr9
  have h9_mem : ∀ a, 300 ≤ a → a < hpInit → w9 a = wm a := fun a ha _ =>
    hf09 a (rfGe32 ha) (rfNotMem300 rfPro_lt300 ha)
  have h9_p2 : w9 dvP2 = numV := (hf09 _ (by decide) (by decide)).trans hP2
  have h9_wa : w9 dvWorkA = fineHdrPtr := (hf09 _ (by decide) (by decide)).trans hWA
  have h9_td : w9 dvTmpD = numA' := (hf09 _ (by decide) (by decide)).trans hTD
  obtain ⟨w10, r10, ev10, hr10, h10_hp, h10_out, hf10⟩ := evalMemStmt_hBuildRefineSide
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r9)
    hw dvWorkB 0 (Or.inl rfl) (by decide) (by decide) hw9 outHdrPtr oldVTbl fineHdrPtr
    numV numA maxOldDeg maxFineLen hpL0 (fun k => S.outDeg (cV k))
    (fun k => wm (oldVTbl + 5 * k.val + 3)) (fun k i => cA.symm (S.outSlots (cV k) i).1)
    (fun c => wm (fineHdrPtr + 2 * c.val)) (fun c => (fineList c).length)
    (fun c q => ((fineList c)[q.val]'q.isLt).val)
    (fun k => by
      obtain ⟨vo, _, _, vop, _⟩ := hfg_v k
      exact ⟨(h9_mem _ (rfGeAdd hov_lo _) (rfStrideLt0 k.isLt (by decide) hov_hi)).trans vo,
        h9_mem _ (rfGeAdd2 hov_lo _ _) (rfStrideLt k.isLt (by decide) hov_hi),
        fun hp => let ⟨a, b, _⟩ := vop hp; ⟨le_trans h32_lo a, le_trans b hMidInit⟩,
        fun i =>
          let ⟨a, b, hj⟩ := vop (Nat.zero_lt_of_lt i.isLt)
          (h9_mem _ (rfGeAdd (le_trans h32_lo a) _)
            (rfStrideLt0 i.isLt (by decide) (le_trans b hMidInit))).trans (hj i).1⟩)
    (hfine_lift le_rfl h9_mem) hov_lo hov_hi h32_fh hFhEnd h32_init
    (by rw [← hih_end]; exact Nat.le_add_right _ _) h32_l0
    (fun k => (hMaxOld (cV k)).1) hMaxFine hMaxOld_half hMaxFine_half hNumV_half hNumA_half
    (by change hpL0 + ∑ k, (outFlat k).length < 2 ^ w; rw [hsum_out]; exact hhpO_w)
    h9_p2 h9_wg h9_wa h9_wb h9_hp (rfHeadS hbud)
  have hbud := rfTailS hbud hr10
  have hw10 := (evalMemStmt_props w R A u Dc hw1 r9 _ w9 om w10 om r10 ev10 hw9).2
  let hpL1 := hpL0 + sO
  have h10_hp' : w10 dvHeap = hpL1 := h10_hp.trans (congrArg (hpL0 + ·) hsum_out)
  have h32_l1 : 300 ≤ hpL1 := rfGeAdd h32_l0 _
  have h10_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildRefineSideClobs → w10 s = w9 s :=
    fun s h1 h2 hn => hf10 s h1 hn (Or.inl (rfLt300 h2 h32_init)) (Or.inl (rfLt300 h2 h32_l0))
  have h10_mem : ∀ a, 300 ≤ a → a < hpInit → w10 a = wm a := fun a ha hlt =>
    (hf10 a (rfGe32 ha) (rfNotMem300 rfSideClobs_lt300 ha) (Or.inl hlt)
      (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans (h9_mem a ha hlt)
  have hinit_le_ih : hpInit ≤ inHdrPtr := Nat.le_add_right _ _
  obtain ⟨w11, r11, ev11, hr11, h11_hp, h11_in, hf11⟩ := evalMemStmt_hBuildRefineSide
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r10)
    hw dvWorkC 1 (Or.inr rfl) (by decide) (by decide) hw10 inHdrPtr oldVTbl fineHdrPtr
    numV numA maxOldDeg maxFineLen hpL1 (fun k => S.inDeg (cV k))
    (fun k => wm (oldVTbl + 5 * k.val + 4)) (fun k i => cA.symm (S.inSlots (cV k) i).1)
    (fun c => wm (fineHdrPtr + 2 * c.val)) (fun c => (fineList c).length)
    (fun c q => ((fineList c)[q.val]'q.isLt).val)
    (fun k => by
      obtain ⟨_, vi, _, _, vip⟩ := hfg_v k
      exact ⟨(h10_mem _ (rfGeAdd2 hov_lo _ _) (rfStrideLt k.isLt (by decide) hov_hi)).trans vi,
        h10_mem (oldVTbl + 5 * k.val + 4) (rfGeAdd2 hov_lo _ 4)
          (rfStrideLt k.isLt (by decide) hov_hi),
        fun hp =>
          let ⟨a, b, _⟩ := vip hp
          ⟨le_trans h32_lo a, le_trans (le_trans b hMidInit) hinit_le_ih⟩,
        fun i =>
          let ⟨a, b, hj⟩ := vip (Nat.zero_lt_of_lt i.isLt)
          (h10_mem _ (rfGeAdd (le_trans h32_lo a) _)
            (rfStrideLt0 i.isLt (by decide) (le_trans b hMidInit))).trans (hj i).1⟩)
    (hfine_lift hinit_le_ih h10_mem) hov_lo (le_trans hov_hi hinit_le_ih)
    h32_fh (le_trans hFhEnd hinit_le_ih) h32_ih
    (by rw [hih_end]; exact Nat.le_add_right _ _) h32_l1
    (fun k => (hMaxOld (cV k)).2) hMaxFine hMaxOld_half hMaxFine_half hNumV_half hNumA_half
    (by change hpL1 + ∑ k, (inFlat k).length < 2 ^ w; rw [hsum_in]; exact hhpOI_w)
    ((h10_reg _ (by decide) (by decide) (by decide)).trans h9_p2)
    ((h10_reg _ (by decide) (by decide) (by decide)).trans h9_wg)
    ((h10_reg _ (by decide) (by decide) (by decide)).trans h9_wa)
    ((h10_reg _ (by decide) (by decide) (by decide)).trans h9_wc) h10_hp' (rfHeadS hbud)
  have hbud := rfTailS hbud hr11
  have hw11 := (evalMemStmt_props w R A u Dc hw1 r10 _ w10 om w11 om r11 ev11 hw10).2
  let hpL2 := hpInit + 4 * numV + sOI
  have h11_hp' : w11 dvHeap = hpL2 := by
    rw [h11_hp]; change hpL0 + sO + ∑ k, (inFlat k).length = hpL0 + sOI
    rw [hsum_in, Nat.add_assoc, ← hsOI]
  have hl0_le_l1 : hpL0 ≤ hpL1 := Nat.le_add_right _ _
  have hl1_le_l2 : hpL1 ≤ hpL2 := by
    dsimp only [hpL1, hpL2, hpL0]; rw [hsOI, ← Nat.add_assoc]; exact Nat.le_add_right _ _
  have hinit_le_l0 : hpInit ≤ hpL0 := Nat.le_add_right _ _
  have hinit_le_l2 : hpInit ≤ hpL2 := le_trans hinit_le_l0 (le_trans hl0_le_l1 hl1_le_l2)
  have h32_l2 : 300 ≤ hpL2 := le_trans h32_init hinit_le_l2
  have h11_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildRefineSideClobs → w11 s = w9 s :=
    fun s h1 h2 hn =>
      (hf11 s h1 hn (Or.inl (rfLt300 h2 h32_ih)) (Or.inl (rfLt300 h2 h32_l1))).trans
        (h10_reg s h1 h2 hn)
  obtain ⟨w14, r14, evM1, hr14, hw14, h14_wa, h14_wb, h14_wc, hf1114⟩ := rfMid1 R A u Dc hw
    om r11 outHdrPtr inHdrPtr arcInPtr numA' hpL2 hw11
    ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_wb)
    ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_wc)
    ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_c2)
    ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_td) h11_hp' (rfHeadS hbud)
  have hbud := rfTailS hbud hr14
  have h14_hi : ∀ a, 300 ≤ a → w14 a = w11 a := fun a ha =>
    hf1114 a (rfGe32 ha) (rfNotMem300 rfMid1_lt300 ha)
  have h14_mem : ∀ a, 300 ≤ a → a < hpInit → w14 a = wm a := fun a ha hlt =>
    (h14_hi a ha).trans ((hf11 a (rfGe32 ha) (rfNotMem300 rfSideClobs_lt300 ha)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_ih))
      (Or.inl (lt_of_lt_of_le hlt (le_trans hinit_le_l0 hl0_le_l1)))).trans (h10_mem a ha hlt))
  let outLP : Fin numV → ℕ := fun k => (h10_out k).choose
  let inLP : Fin numV → ℕ := fun k => (h11_in k).choose
  let arcInEff := if numA' = 0 then hpL2 else arcInPtr
  have h32_aie : 300 ≤ arcInEff := by
    dsimp only [arcInEff]; split_ifs with hz
    · exact h32_l2
    · exact h32_ai (Nat.pos_of_ne_zero hz)
  have haie_end : arcInEff + 3 * numA' ≤ hpL2 := by
    dsimp only [arcInEff]; split_ifs with hz
    · rw [hz, Nat.mul_zero, Nat.add_zero]
    · exact le_trans hAiEnd hinit_le_l2
  have h14_p2 : w14 dvP2 = numV :=
    (hf1114 _ (by decide) (by decide)).trans
      ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_p2)
  have h14_td : w14 dvTmpD = numA' :=
    (hf1114 _ (by decide) (by decide)).trans
      ((h11_reg _ (by decide) (by decide) (by decide)).trans h9_td)
  obtain ⟨w15, r15, ev15, hr15, h15_fg, h15_wd, h15_we, h15_hp_lo, h15_hp_hi, h15_fgm,
      h15_nb, h15_nao, hf15⟩ := evalMemStmt_hBuildFGFromLists
    (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := r14)
    hw S' cW cA' hw14 outHdrPtr inHdrPtr arcInEff hpLo hpL2 maxNewDeg outLP inLP
    h32_lo (le_trans hLoInit hinit_le_l2)
    h32_init (le_trans (by rw [← hih_end]; exact Nat.le_add_right _ _)
      (le_trans hl0_le_l1 hl1_le_l2))
    h32_ih (by rw [hih_end]; exact le_trans hl0_le_l1 hl1_le_l2)
    h32_aie haie_end
    (fun k => by
      obtain ⟨h0, h1, _⟩ := (h10_out k).choose_spec
      have hf : ∀ d, d < 2 → w14 (outHdrPtr + 2 * k.val + d) = w10 (outHdrPtr + 2 * k.val + d) :=
        fun d hd =>
          let h3 := rfGeAdd2 h32_init (2 * k.val) d
          let hlt : outHdrPtr + 2 * k.val + d < inHdrPtr := rfStrideLt k.isLt hd le_rfl
          (h14_hi _ h3).trans (hf11 _ (rfGe32 h3) (rfNotMem300 rfSideClobs_lt300 h3)
            (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt
              (le_trans (by rw [← hih_end]; exact Nat.le_add_right _ _) hl0_le_l1))))
      exact ⟨(hf 0 (by decide)).trans h0,
        ((hf 1 (by decide)).trans h1).trans (hout_len k)⟩)
    (fun k _ => by
      obtain ⟨_, _, hlo, hhi, hq⟩ := (h10_out k).choose_spec
      have hhi' : outLP k + S'.outDeg (cW k) ≤ hpL1 := by
        change outLP k + (outFlat k).length ≤ w10 dvHeap at hhi
        rwa [hout_len k, h10_hp'] at hhi
      refine ⟨le_trans h32_l0 hlo, le_trans hhi' hl1_le_l2, fun j => ?_⟩
      have hj' : j.val < (outFlat k).length := (hout_len k).symm ▸ j.isLt
      have h3 : 300 ≤ outLP k + j.val := rfGeAdd (le_trans h32_l0 hlo) _
      exact ((h14_hi _ h3).trans (hf11 _ (rfGe32 h3) (rfNotMem300 rfSideClobs_lt300 h3)
        (Or.inr (by rw [hih_end]; exact rfGeAdd hlo _))
        (Or.inl (rfAddLtOfLe hhi' j.isLt)))).trans
        ((hq ⟨j.val, hj'⟩).trans (rfGetMapFinRange (hout_eq k) j hj')))
    (fun k => by
      obtain ⟨h0, h1, _⟩ := (h11_in k).choose_spec
      exact ⟨(h14_hi _ (rfGeAdd h32_ih _)).trans h0,
        ((h14_hi _ (rfGeAdd2 h32_ih _ _)).trans h1).trans (hin_len k)⟩)
    (fun k _ => by
      obtain ⟨_, _, hlo, hhi, hq⟩ := (h11_in k).choose_spec
      have hhi' : inLP k + S'.inDeg (cW k) ≤ hpL2 := by
        change inLP k + (inFlat k).length ≤ w11 dvHeap at hhi
        rwa [hin_len k, h11_hp'] at hhi
      refine ⟨le_trans h32_l1 hlo, hhi', fun j => ?_⟩
      have hj' : j.val < (inFlat k).length := (hin_len k).symm ▸ j.isLt
      exact (h14_hi _ (rfGeAdd (le_trans h32_l1 hlo) _)).trans
        ((hq ⟨j.val, hj'⟩).trans (rfGetMapFinRange (hin_eq k) j hj')))
    (fun e => by
      have hpos : 0 < numA' := Nat.zero_lt_of_lt e.isLt
      have heq : arcInEff = arcInPtr := if_neg (Nat.ne_of_gt hpos)
      rw [heq]
      have hai := h32_ai hpos
      obtain ⟨a0, a1, a2⟩ := hArcIn e
      exact ⟨(h14_mem _ (rfGeAdd hai _) (rfStrideLt0 e.isLt (by decide) hAiEnd)).trans a0,
        (h14_mem _ (rfGeAdd2 hai _ _) (rfStrideLt e.isLt (by decide) hAiEnd)).trans a1,
        (h14_mem _ (rfGeAdd2 hai _ _) (rfStrideLt e.isLt (by decide) hAiEnd)).trans a2⟩)
    hMaxNew hMaxNew_half hNumV_half h3A'_h hhpFG_w (fun k => hNB_w (cW k))
    h14_p2 h14_td h14_wa h14_wb h14_wc
    ((hf1114 _ (by decide) (by decide)).trans h11_hp') (rfHeadS hbud)
  have hbud := rfTailS hbud hr15
  have hw15 := (evalMemStmt_props w R A u Dc hw1 r14 _ w14 om w15 om r15 ev15 hw14).2
  let nBitsP := hpL2 + 4 + 5 * numV + 3 * numA'
  let naoP := nBitsP + numV
  let midFG := w15 dvHeap
  have hl2_le_nb : hpL2 ≤ nBitsP :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hnb_le_nao : nBitsP + numV ≤ naoP := le_rfl
  have hnao_le_mid : naoP + 2 * numA' ≤ midFG := h15_hp_lo
  have hnb_le_mid : nBitsP + numV ≤ midFG := le_trans hnb_le_nao (rfLeOfAddLe hnao_le_mid)
  have hl2_le_mid : hpL2 ≤ midFG := le_trans hl2_le_nb (rfLeOfAddLe hnb_le_mid)
  have hinit_le_mid : hpInit ≤ midFG := le_trans hinit_le_l2 hl2_le_mid
  have h32_nb : 300 ≤ nBitsP := le_trans h32_l2 hl2_le_nb
  have h32_nao : 300 ≤ naoP := rfGeAdd h32_nb _
  have h32_mid : 300 ≤ midFG := le_trans h32_l2 hl2_le_mid
  obtain ⟨hd0_w, hdesc_end_w, hexec_end_w, htot_le⟩ :=
    rfHpArith2 (hpL2 := hpL2) rfl h15_hp_hi hHpEnd
  have h15_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ buildFGFromListsClobs →
      s ∉ rfMid1Clobs → s ∉ buildRefineSideClobs → w15 s = w9 s :=
    fun s h1 h2 hn1 hn2 hn3 =>
      (hf15 s h1 hn1 (Or.inl (rfLt300 h2 h32_l2))).trans
        ((hf1114 s h1 hn2).trans (h11_reg s h1 h2 hn3))
  have h15_mem : ∀ a, 300 ≤ a → a < hpInit → w15 a = wm a := fun a ha hlt =>
    (hf15 a (rfGe32 ha) (rfNotMem300 rfBFG_lt300 ha)
      (Or.inl (lt_of_lt_of_le hlt hinit_le_l2))).trans (h14_mem a ha hlt)
  obtain ⟨w20, r20, evM2, hr20, hw20, h20_wa, h20_wc, h20_wg, h20_p1, h20_hp, hf1520⟩ :=
    rfMid2 R A u Dc hw om r15 oldFg oldVTbl fineHdrPtr arcInPtr midFG numV hw15
      hfg300 hfg2_w (h15_mem _ (rfGeAdd hfg300 2) hfg2_lt) hNumV_half hd0_w
      ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_rk)
      ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_c2)
      ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_sm)
      ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_p2)
      rfl (rfHeadS hbud)
  have hbud := rfTailS hbud hr20
  have h20_hi : ∀ a, 300 ≤ a → w20 a = w15 a := fun a ha =>
    hf1520 a (rfGe32 ha) (rfNotMem300 rfMid2_lt300 ha)
  have h20_mem : ∀ a, 300 ≤ a → a < hpInit → w20 a = wm a := fun a ha hlt =>
    (h20_hi a ha).trans (h15_mem a ha hlt)
  have h20_p2 : w20 dvP2 = numV :=
    (hf1520 _ (by decide) (by decide)).trans
      ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_p2)
  have h20_oldFG : FGMem w20 oldFg S cV cA hpLo midFG :=
    fgMem_mono le_rfl (le_trans hMidInit hinit_le_mid)
      (fgMem_frame hFG fun x hlo hhi =>
        h20_mem x (le_trans h32_lo hlo) (lt_of_lt_of_le hhi hMidInit))
  obtain ⟨w21, r21, ev21, hr21, hw21, h21_hp, h21_desc, hf21⟩ := rfDescLoop R A u Dc hw
    St cV cA cW cA' fineList hπ hOutList hInList hFineSum hCh hTau hPK hCp
    om r20 oldFg oldVTbl fineHdrPtr arcInPtr nBitsP naoP hpLo midFG maxOldDeg maxFineLen hw20
    h32_lo (le_trans hLoInit hinit_le_mid) h20_oldFG
    (h20_mem _ (rfGeAdd hfg300 2) hfg2_lt)
    h32_fh (le_trans hFhEnd hinit_le_mid) h32_ai (le_trans hAiEnd hinit_le_mid)
    h32_nb hnb_le_mid h32_nao hnao_le_mid
    (fun c => by
      obtain ⟨h0, h1, h2, h3⟩ := hfine_lift hinit_le_mid h20_mem c
      dsimp only; rw [h0]; exact ⟨h1, h2, h3⟩)
    (fun e => (h20_mem _ (rfGeAdd2 (h32_ai (Nat.zero_lt_of_lt e.isLt)) _ _)
      (rfStrideLt e.isLt (by decide) hAiEnd)).trans (hArcIn e).2.2)
    (fun k => (h20_hi _ (rfGeAdd h32_nb _)).trans (h15_nb k))
    (fun e => by
      rw [h20_hi _ (rfGeAdd h32_nao _), h20_hi _ (rfGeAdd2 h32_nao _ _)]
      exact h15_nao e)
    hMaxOld hMaxFine hMaxOld_half hMaxFine_half hNumV_half hNumA_half hNumA'_half hdesc_end_w
    h20_p2 h20_wg h20_wa h20_wc
    ((hf1520 _ (by decide) (by decide)).trans h15_wd)
    ((hf1520 _ (by decide) (by decide)).trans h15_we) h20_p1 h20_hp (rfHeadS hbud)
  have hbud := rfTailS hbud hr21
  let hpAD := midFG + 7 * numV +
    ∑ k : Fin numV, (3 + 3 * (S'.outDeg (cW k) + S'.inDeg (cW k)))
  have hmid_le_ad : midFG ≤ hpAD := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hinit_le_ad : hpInit ≤ hpAD := le_trans hinit_le_mid hmid_le_ad
  have h32_ad : 300 ≤ hpAD := le_trans h32_mid hmid_le_ad
  have h21_reg : ∀ s, 32 ≤ s → s < 300 → s ∉ rfDescLoopClobs → w21 s = w20 s :=
    fun s h1 h2 hn => hf21 s h1 hn (Or.inl (rfLt300 h2 h32_mid))
  have h21_sn : w21 dvStageN = opsPtr :=
    (h21_reg _ (by decide) (by decide) (by decide)).trans
      ((hf1520 _ (by decide) (by decide)).trans
        ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_sn))
  have h21_dp : w21 dvDescPtr = hpLo :=
    (h21_reg _ (by decide) (by decide) (by decide)).trans
      ((hf1520 _ (by decide) (by decide)).trans
        ((h15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_dp))
  obtain ⟨w22, r22, ev22, hr22, hw22, hv22, hf22⟩ := rfAssignV R A u Dc hw1 h294
    dvP0 dvStageN (by decide) om r21 hw21 h21_sn (rfHeadS hbud)
  have hbud := rfTailS hbud hr22
  obtain ⟨w23, r23, ev23, hr23, hw23, _, hf23⟩ := rfAssignV R A u Dc hw1 h294
    dvWorkD dvDescPtr (by decide) om r22 hw22
    ((hf22 _ (by decide) (by decide)).trans h21_dp) (rfHeadS hbud)
  have hbud := rfTailS hbud hr23
  have hf2123 : ∀ a, 32 ≤ a → a ∉ rfEpi02Clobs → w23 a = w21 a := fun a ha hn =>
    (hf23 a ha (rfNeOfNotMem (by decide) hn)).trans (hf22 a ha (rfNeOfNotMem (by decide) hn))
  have h23_hi : ∀ a, 300 ≤ a → w23 a = w21 a := fun a ha =>
    hf2123 a (rfGe32 ha) (rfNotMem300 rfEpi02_lt300 ha)
  have h23_mid : ∀ a, 300 ≤ a → a < midFG → w23 a = w15 a := fun a ha hlt =>
    (h23_hi a ha).trans ((hf21 a (rfGe32 ha) (rfNotMem300 rfDescLoop_lt300 ha)
      (Or.inl hlt)).trans (h20_hi a ha))
  have h23_ops : OpsArrMem w23 opsPtr numV cV Cf hpLo hpAD :=
    opsArrMem_mono cV le_rfl (le_trans hMidInit hinit_le_ad)
      (opsArrMem_frame cV hOpsArr
        (fun x hlo hhi =>
          let h3 := le_trans h32_ops hlo
          let hlt := lt_of_lt_of_le hhi (le_trans hOpsEnd hMidInit)
          (h23_mid x h3 (lt_of_lt_of_le hlt hinit_le_mid)).trans (h15_mem x h3 hlt))
        (fun x hlo hhi =>
          let h3 := le_trans h32_lo hlo
          let hlt := lt_of_lt_of_le hhi hMidInit
          (h23_mid x h3 (lt_of_lt_of_le hlt hinit_le_mid)).trans (h15_mem x h3 hlt)))
  have h23_desc : StepDescMem w23 midFG numV St cV cW hpLo hpAD :=
    stepDescMem_frame cV cW h21_desc
      (fun x hlo _ => h23_hi x (le_trans h32_mid hlo))
      (fun x hlo _ => h23_hi x (le_trans h32_lo hlo))
  have hch_sum : ∑ k : Fin numV, (St.children (cW k)).length = numV := by simp [hCh]
  obtain ⟨w24, r24, ev24, hr24, h24_ops, h24_hp_lo, h24_hp_hi, h24_opsArr, hf24⟩ :=
    evalMemStmt_hAllocAndRunExecFlatStep (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := r23) hw (eC 2) 2 heqLib hLibOK Cf St cV cW
      opsPtr midFG hpLo hpAD hpAD maxArgs (by decide) trivial hArgsC
      (fun w' op hop => by simp [(hPK w').2] at hop) hArgs_half
      h32_lo (le_trans hLoInit hinit_le_ad) le_rfl
      h32_ops (le_trans hOpsEnd (le_trans hMidInit hinit_le_ad))
      h32_mid (Nat.le_add_right _ _) h32_ad h23_ops h23_desc hNumV_half hWires hexec_end_w hw23
      ((hf23 _ (by decide) (by decide)).trans hv22)
      ((hf2123 _ (by decide) (by decide)).trans
        ((h21_reg _ (by decide) (by decide) (by decide)).trans h20_p1))
      ((hf2123 _ (by decide) (by decide)).trans
        ((h21_reg _ (by decide) (by decide) (by decide)).trans h20_p2))
      ((hf2123 _ (by decide) (by decide)).trans h21_hp)
      (fun _ _ => ⟨trivial, evalHExpr_const (lt_of_lt_of_le (by decide) h294)⟩)
      (by rw [hch_sum]; exact rfHeadS hbud)
  rw [hch_sum] at hr24
  have hbud := rfTailS hbud hr24
  have hw24 := (evalMemStmt_props w R A u Dc hw1 r23 _ w23 om w24 om r24 ev24 hw23).2
  have h24_tfg : w24 dvTmpFg = hpL2 :=
    (hf24 _ (by decide) (by decide) (Or.inl (rfLt300 (by decide) h32_ad))).trans
      ((hf2123 _ (by decide) (by decide)).trans
        ((h21_reg _ (by decide) (by decide) (by decide)).trans
          ((hf1520 _ (by decide) (by decide)).trans h15_fg)))
  obtain ⟨w25, r25, ev25, hr25, _, hv25, hf25⟩ := rfAssignV R A u Dc hw1 h294
    dvCurFg dvTmpFg (by decide) om r24 hw24 h24_tfg (rfHeadL hbud)
  have hev_all : evalMemStmt w R A u Dc hBuildRefine wm om rem = some (w25, om, r25) :=
    evPro _ w25 r25 (hMemStmt_seq_eq hw1 hw9 ev10 (hMemStmt_seq_eq hw1 hw10 ev11
      (evM1 _ w25 r25 (hMemStmt_seq_eq hw1 hw14 ev15
        (evM2 _ w25 r25 (hMemStmt_seq_eq hw1 hw20 ev21
          (hMemStmt_seq_eq hw1 hw21 ev22 (hMemStmt_seq_eq hw1 hw22 ev23
            (hMemStmt_seq_eq hw1 hw23 ev24 ev25)))))))))
  have h25_ops : w25 dvCurOpsPtr = hpAD := (hf25 _ (by decide) (by decide)).trans h24_ops
  have h25_hp : w25 dvHeap = w24 dvHeap := hf25 _ (by decide) (by decide)
  have had_le_24 : hpAD ≤ w24 dvHeap := le_trans (Nat.le_add_right _ _) h24_hp_lo
  have hmid_le_24 : midFG ≤ w24 dvHeap := le_trans hmid_le_ad had_le_24
  have h25_fgm : FGMem w25 (w25 dvCurFg) S' cW cA' hpLo (w25 dvHeap) := by
    rw [hv25, h25_hp]
    refine fgMem_mono le_rfl hmid_le_24 (fgMem_frame h15_fgm fun x hlo hhi => ?_)
    have h3 : 300 ≤ x := le_trans h32_lo hlo
    exact (rfFrHeap hf25 (by decide) h3).trans
      ((hf24 x (rfGe32 h3) (rfNotMem300 rfExec_lt300 h3)
        (Or.inl (lt_of_lt_of_le hhi hmid_le_ad))).trans (h23_mid x h3 hhi))
  have h25_opsArr : OpsArrMem w25 (w25 dvCurOpsPtr) numV cW Cnext
      (w25 dvCurOpsPtr + 4 * numV) (w25 dvHeap) := by
    rw [h25_ops, h25_hp]
    rw [h24_ops] at h24_opsArr
    exact opsArrMem_frame cW h24_opsArr
      (fun x hlo _ => rfFrHeap hf25 (by decide) (le_trans h32_ad hlo))
      (fun x hlo _ => rfFrHeap hf25 (by decide) (le_trans (rfGeAdd h32_ad _) hlo))
  refine ⟨w25, r25, hev_all, rfTailL hbud hr25, h25_fgm,
    h25_ops.symm ▸ h32_ad, by rw [h25_ops, h25_hp]; exact h24_hp_lo, h25_opsArr,
    by rw [h25_hp]; exact le_trans hinit_le_ad had_le_24,
    by rw [h25_hp]; exact le_trans h24_hp_hi htot_le,
    fun x hx hnot hrg => ?_⟩
  rw [h25_hp] at hrg
  have hl2_le_24 : hpL2 ≤ w24 dvHeap := le_trans hl2_le_mid hmid_le_24
  have hl1_le_24 : hpL1 ≤ w24 dvHeap := le_trans hl1_le_l2 hl2_le_24
  have hl0_le_24 : hpL0 ≤ w24 dvHeap := le_trans hl0_le_l1 hl1_le_24
  exact (hf25 x hx (rfNeOfNotMem (rfSub_head _ (by decide)) hnot)).trans
    ((hf24 x hx (rfSubMem rfSub_exec hnot) (rfRgWiden hinit_le_ad le_rfl hrg)).trans
      ((hf2123 x hx (rfSubMem rfSub_epi hnot)).trans
        ((hf21 x hx (rfSubMem rfSub_desc hnot) (rfRgWiden hinit_le_mid had_le_24 hrg)).trans
          ((hf1520 x hx (rfSubMem rfSub_mid2 hnot)).trans
            ((hf15 x hx (rfSubMem rfSub_bfg hnot) (rfRgWiden hinit_le_l2 hmid_le_24 hrg)).trans
              ((hf1114 x hx (rfSubMem rfSub_mid1 hnot)).trans
                ((hf11 x hx (rfSubMem rfSub_side hnot)
                  (rfRgWiden hinit_le_ih (hih_end.symm ▸ hl0_le_24) hrg)
                  (rfRgWiden (le_trans hinit_le_l0 hl0_le_l1) (h11_hp'.symm ▸ hl2_le_24)
                    hrg)).trans
                  ((hf10 x hx (rfSubMem rfSub_side hnot)
                    (rfRgWiden le_rfl
                      (le_trans (by rw [← hih_end]; exact Nat.le_add_right _ _) hl0_le_24) hrg)
                    (rfRgWiden hinit_le_l0 (h10_hp'.symm ▸ hl1_le_24) hrg)).trans
                    (hf09 x hx (rfSubMem rfSub_pro hnot))))))))))

end MemStmtDiag

end Superlinear.CompressionBridge
