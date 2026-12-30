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
public import Superlinear.CompressionBridge.CompressionDiagSubstPlanDef

/-!
# Compression-to-Diag `flatStep_merge` Compiler Helpers (`§4B.3b.2b`, Part 1)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ##### Private micro-lemmas for `AllSlotsLt`, `maxConst`, `NoStoreOut`, and execution -/

private def mgVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => mgVarsInB e1 && mgVarsInB e2
  | .load e => mgVarsInB e
  | .descr e => mgVarsInB e

private lemma mgVi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, mgVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [mgVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [mgVarsInB, Bool.and_eq_true] at h
    exact ⟨mgVi h294 h.1, mgVi h294 h.2⟩
  | .load e, h => mgVi (e := e) h294 h
  | .descr e, h => mgVi (e := e) h294 h

private lemma mgVIn {hi s : ℕ} (hhi : 300 ≤ hi) (hs : 32 ≤ s ∧ s < 300) :
    (eV s).VarsIn 32 hi :=
  ⟨hs.1, lt_of_lt_of_le hs.2 hhi⟩

private lemma mgAllCons {P : MemStmt → Prop} {s : MemStmt} {ss : List MemStmt}
    (h1 : P s) (h2 : ∀ x ∈ ss, P x) : ∀ x ∈ s :: ss, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact h1
  · exact h2 x h

private lemma mgAllNil {P : MemStmt → Prop} : ∀ x ∈ ([] : List MemStmt), P x :=
  fun _ h => nomatch h

private lemma mgAssignSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : dst < 294) (hsp : e.depth ≤ 32) (hv : mgVarsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h294) h32 hsp (mgVi h294 hv)

private lemma mgStoreSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {a v : HExpr} (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : mgVarsInB a = true) (hvv : mgVarsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 h1 h2 (mgVi h294 hva) (mgVi h294 hvv)

private lemma mgForSlt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : bnd < 294)
    (hlo : lo.depth ≤ 32) (hhi : hi.depth ≤ 32)
    (hv1 : mgVarsInB lo = true) (hv2 : mgVarsInB hi = true)
    (hb : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hidx.1, lt_of_lt_of_le hidx.2 h294⟩
    (lt_of_lt_of_le hbnd h294) hlo hhi (mgVi h294 hv1) (mgVi h294 hv2) hb

private lemma mgCompileSlt0 {w : ℕ} (h32 : 32 ≤ 2 ^ w) :
    ∀ (sp : ℕ) (e : HExpr), sp + e.depth ≤ 32 → e.VarsIn 0 (2 ^ w) →
      (compileHExpr sp e).AllSlotsLt (2 ^ w)
  | sp, .const _, hsp, _ => by
    dsimp only [HExpr.depth] at hsp
    simp only [compileHExpr, MemStmt.AllSlotsLt]; omega
  | sp, .var _, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    simp only [compileHExpr, MemStmt.AllSlotsLt]; exact ⟨by omega, hv.2⟩
  | sp, .bin _ e1 e2, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e1.one_le_depth; have := e2.one_le_depth
    refine hAllSlotsLt_mSeqList _ (mgAllCons (mgCompileSlt0 h32 sp e1 (by omega) hv.1)
      (mgAllCons (mgCompileSlt0 h32 (sp + 1) e2 (by omega) hv.2)
        (mgAllCons (by simp only [MemStmt.AllSlotsLt]; omega) mgAllNil)))
  | sp, .load e, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    refine hAllSlotsLt_mSeqList _ (mgAllCons (mgCompileSlt0 h32 sp e hsp hv)
      (mgAllCons (by simp only [MemStmt.AllSlotsLt]; omega) mgAllNil))
  | sp, .descr e, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    refine hAllSlotsLt_mSeqList _ (mgAllCons (mgCompileSlt0 h32 sp e hsp hv)
      (mgAllCons (by simp only [MemStmt.AllSlotsLt]; omega) mgAllNil))

private lemma mgStoreSlt0 {w : ℕ} (h32 : 32 ≤ 2 ^ w) {a v : HExpr}
    (h1 : a.depth ≤ 32) (h2 : 1 + v.depth ≤ 32)
    (hva : a.VarsIn 0 (2 ^ w)) (hvv : v.VarsIn 0 (2 ^ w)) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hAllSlotsLt_mSeqList _ (mgAllCons (mgCompileSlt0 h32 0 a (by omega) hva)
    (mgAllCons (mgCompileSlt0 h32 1 v h2 hvv)
      (mgAllCons ⟨by omega, by omega⟩ mgAllNil)))

private lemma mgExprMc7 {Bnd : ℕ} {e : HExpr} (h8 : 8 ≤ Bnd) (he : e.maxConst ≤ 7) :
    e.maxConst < Bnd := by omega

private lemma mgAssignMc7 {Bnd dst : ℕ} {e : HExpr} (h8 : 8 ≤ Bnd) (he : e.maxConst ≤ 7) :
    (hAssign dst e).maxConst < Bnd := by
  rw [hAssign_maxConst]; omega

private lemma mgStoreMc7 {Bnd : ℕ} {a v : HExpr} (h8 : 8 ≤ Bnd)
    (ha : a.maxConst ≤ 7) (hv : v.maxConst ≤ 7) :
    (hStore a v).maxConst < Bnd := by
  rw [hStore_maxConst]; exact max_lt (by omega) (by omega)

private lemma mgForMc {Bnd idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h8 : 8 ≤ Bnd) (hlo : lo.maxConst ≤ 7) (hhi : hi.maxConst ≤ 7)
    (hb : body.maxConst < Bnd) :
    (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]
  exact max_lt (by omega) (max_lt (by omega) (max_lt (by omega) hb))

private lemma mgIfMc {Bnd : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (he : e.maxConst < Bnd) (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; exact max_lt he (max_lt h1 h2)

private lemma mgNotMem300 {l : List ℕ} (hl : ∀ x ∈ l, x < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

private lemma mgSubMem {l1 l2 : List ℕ} (hsub : ∀ x ∈ l1, x ∈ l2) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h => hx (hsub x h)

private lemma mgNeOfNotMem {l : List ℕ} {x y : ℕ} (hy : y ∈ l) (hx : x ∉ l) : x ≠ y :=
  fun h => hx (h ▸ hy)

private lemma mgW9 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w ∧ 2 ≤ w ∧ 300 ≤ 2 ^ w := by
  have h512 : 512 ≤ 2 ^ w :=
    le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by omega, by omega, by omega⟩

private lemma mgHalfLt {w x : ℕ} (hw : 1 ≤ w) (hx : x < 2 ^ (w - 1)) : x < 2 ^ w :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

private lemma mgGe32 {p : ℕ} (hp : 300 ≤ p) : 32 ≤ p := le_trans (by decide) hp
private lemma mgGeAdd {k a : ℕ} (ha : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans ha (Nat.le_add_right a b)
private lemma mgGeAdd2 {k a : ℕ} (ha : k ≤ a) (b c : ℕ) : k ≤ a + b + c :=
  mgGeAdd (mgGeAdd ha b) c
private lemma mgLt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p :=
  lt_of_lt_of_le hs hp
private lemma mgNe300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s ≠ p :=
  Nat.ne_of_lt (lt_of_lt_of_le hs hp)
private lemma mgNe300' {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)

private lemma mgUpdHi {f : ℕ → ℕ} {s v x : ℕ} (hs : s < 300) (hx : 300 ≤ x) :
    Function.update f s v x = f x :=
  Function.update_of_ne (mgNe300' hs hx) _ _

private lemma mgFrReg {w1 w2 : ℕ → ℕ} {p s : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ p → w2 a = w1 a) (hp : 300 ≤ p)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (mgNe300 hs.2 hp)

private lemma mgFrRegRg {w1 w2 : ℕ → ℕ} {lo hi s : ℕ}
    (hf : ∀ a, 32 ≤ a → (a < lo ∨ hi ≤ a) → w2 a = w1 a) (hlo : 300 ≤ lo)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (Or.inl (mgLt300 hs.2 hlo))

private lemma mgFrHeap {w1 w2 : ℕ → ℕ} {dst x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ dst → w2 a = w1 a) (hdst : dst < 300) (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (mgGe32 hx) (mgNe300' hdst hx)

private lemma mgAddLtOfLe {p a b hi : ℕ} (h : p + b ≤ hi) (hab : a < b) : p + a < hi := by omega
private lemma mgLtOfAddLt {a b hi : ℕ} (h : a + b < hi) : a < hi := by omega
private lemma mgLeOfAddLe {a b hi : ℕ} (h : a + b ≤ hi) : a ≤ hi := by omega
private lemma mgAddNe {p a b : ℕ} (h : a ≠ b) : p + a ≠ p + b := by omega

private lemma mgStrideLe {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have hm : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private lemma mgStrideLt {p s i n d hi : ℕ} (hi_lt : i < n) (hd : d < s)
    (hend : p + s * n ≤ hi) : p + s * i + d < hi :=
  mgAddLtOfLe (mgStrideLe hi_lt hend) hd

private lemma mgStrideLt0 {p s i n hi : ℕ} (hi_lt : i < n) (hs : 0 < s)
    (hend : p + s * n ≤ hi) : p + s * i < hi :=
  mgStrideLt hi_lt hs hend

private lemma mgStridePrev {p s i j d : ℕ} (hij : i < j) (hd : d < s) :
    p + s * i + d < p + s * j :=
  mgStrideLt hij hd le_rfl

private lemma mgRgWiden {x lo1 hi1 lo2 hi2 : ℕ} (h1 : lo1 ≤ lo2) (h2 : hi2 ≤ hi1)
    (h : x < lo1 ∨ hi1 ≤ x) : x < lo2 ∨ hi2 ≤ x := by omega

private lemma mgRgNe {x lo hi p : ℕ} (h1 : lo ≤ p) (h2 : p < hi)
    (h : x < lo ∨ hi ≤ x) : x ≠ p := by omega

private lemma mgRgStep {x p k : ℕ} (h : x < p ∨ p + k + 1 ≤ x) :
    x ≠ p + k ∧ (x < p ∨ p + k ≤ x) := by omega

private lemma mgRgStride {x p s k : ℕ} (h : x < p ∨ p + s * (k + 1) ≤ x) :
    (x < p + s * k ∨ p + s * k + s ≤ x) ∧ (x < p ∨ p + s * k ≤ x) := by
  rw [Nat.mul_add, Nat.mul_one] at h; omega

private lemma mgMulStep (p s k : ℕ) : p + s * k + s = p + s * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private lemma mgSubLt {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) : m - n < m := by omega
private lemma mgSubPred {m n : ℕ} (hn : 0 < n) (hle : n ≤ m) :
    m - (n - 1) = m - n + 1 := by omega
private lemma mgSubPredLe {m n : ℕ} (hle : n ≤ m) : n - 1 ≤ m := by omega
private lemma mgSubZeroSelf (m : ℕ) : 0 = m - (m - 0) := by omega
private lemma mgEqOfLtSucc {a b : ℕ} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b := by omega
private lemma mgSubAdd174 {c : ℕ} (h : 174 ≤ c) : c - 174 + 174 = c := by omega
private lemma mgSideLt2 {s : ℕ} (h : s = 0 ∨ s = 1) : s < 2 := by omega
private lemma mgSide3Lt5 {s : ℕ} (h : s = 0 ∨ s = 1) : 3 + s < 5 := by omega

private lemma mgRemInit {sum tot r0 : ℕ} (hsum : sum ≤ tot) (hrem : tot ≤ r0) :
    sum + (r0 - tot) ≤ r0 := by omega
private lemma mgHeadS {a b s r : ℕ} (h : (a + b) + s ≤ r) : a ≤ r := by omega
private lemma mgTailS {a b s r0 r1 : ℕ} (h : (a + b) + s ≤ r0) (hr : r0 - a ≤ r1) :
    b + s ≤ r1 := by omega
private lemma mgHeadL {a s r : ℕ} (h : a + s ≤ r) : a ≤ r := by omega
private lemma mgTailL {a s r0 r1 : ℕ} (h : a + s ≤ r0) (hr : r0 - a ≤ r1) : s ≤ r1 := by omega
private lemma mgDropL {a s r : ℕ} (h : a + s ≤ r) : s ≤ r := by omega

private lemma mgEvVar {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma mgEvAddC {w R A : ℕ} {Dc wm : ℕ → ℕ} {s c sv : ℕ}
    (hs : wm s = sv) (hc : c < 2 ^ w) (hsum : sv + c < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (sv + c) :=
  evalHExpr_add (mgEvVar hs) (evalHExpr_const hc) hsum

private lemma mgEvAddV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s1 s2 v1 v2 : ℕ}
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (v1 + v2) :=
  evalHExpr_add (mgEvVar h1) (mgEvVar h2) hsum

private lemma mgEvAddMul {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eV b) (eMul (eC c) (eV i))) = some (bv + c * iv) :=
  evalHExpr_add (mgEvVar hb)
    (evalHExpr_mul (evalHExpr_const hc) (mgEvVar hi) (by omega) hiv) hsum

private lemma mgEvAddMulC {w R A : ℕ} {Dc wm : ℕ → ℕ} {b c i d bv iv : ℕ}
    (hb : wm b = bv) (hi : wm i = iv) (hc : c < 2 ^ w) (hd : d < 2 ^ w)
    (hiv : iv < 2 ^ (w - 1)) (hsum : bv + c * iv + d < 2 ^ w) :
    evalHExpr w R A Dc wm (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)) =
      some (bv + c * iv + d) :=
  evalHExpr_add (mgEvAddMul hb hi hc hiv (by omega)) (evalHExpr_const hd) hsum

private lemma mgAssign {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma mgStore {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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

private lemma mgAssignC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (dst c : ℕ) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) (hrem : 42 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eC c)) wm om rem = some (wm', om, rem') ∧
      rem - 42 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eC c) 42 om rem hwm (by simp [HExpr.depth])
    trivial trivial (evalHExpr_const hc) (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val) (hrem : 48 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eV s)) wm om rem = some (wm', om, rem') ∧
      rem - 48 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eV s) 48 om rem hwm (by simp [HExpr.depth])
    (mgVIn h300 hs) trivial (mgEvVar hv) (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hc : c < 2 ^ w) (hsum : sv + c < 2 ^ w)
    (hrem : 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om rem =
        some (wm', om, rem') ∧
      rem - 108 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = sv + c ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eAdd (eV s) (eC c)) 108 om rem hwm (by simp [HExpr.depth])
    ⟨mgVIn h300 hs, trivial⟩ ⟨trivial, trivial⟩ (mgEvAddC hv hc hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hrem : 114 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om rem =
        some (wm', om, rem') ∧
      rem - 114 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = v1 + v2 ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eAdd (eV s1) (eV s2)) 114 om rem hwm (by simp [HExpr.depth])
    ⟨mgVIn h300 hs1, mgVIn h300 hs2⟩ ⟨trivial, trivial⟩ (mgEvAddV h1 h2 hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst b c i : ℕ) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hiv : wm i = iv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hsum : bv + c * iv < 2 ^ w) (hrem : 66 * w + 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV b) (eMul (eC c) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - (66 * w + 204) ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = bv + c * iv ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eAdd (eV b) (eMul (eC c) (eV i))) (66 * w + 204) om rem hwm
    (by simp [HExpr.depth]) ⟨mgVIn h300 hb, ⟨trivial, mgVIn h300 hi⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (mgEvAddMul hbv hiv hc hih hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = addr) (h32 : 32 ≤ addr) (hmem : wm addr = val)
    (hrem : 78 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eV s))) wm om rem = some (wm', om, rem') ∧
      rem - 78 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  mgAssign R A u Dc hw dst (eLoad (eV s)) 78 om rem hwm (by simp [HExpr.depth])
    (mgVIn h300 hs) ⟨trivial, addr, mgEvVar hv, h32⟩
    ((evalHExpr_load (mgEvVar hv)).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s c : ℕ) (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {sv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = sv) (hc : c < 2 ^ w) (h32 : 32 ≤ sv + c)
    (hsum : sv + c < 2 ^ w) (hmem : wm (sv + c) = val) (hrem : 138 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 138 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := mgEvAddC (R := R) (A := A) (Dc := Dc) hv hc hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eV s) (eC c))) 138 om rem hwm (by simp [HExpr.depth])
    ⟨mgVIn h300 hs, trivial⟩ ⟨⟨trivial, trivial⟩, sv + c, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (dst s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2)
    (hsum : v1 + v2 < 2 ^ w) (hmem : wm (v1 + v2) = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have ha := mgEvAddV (R := R) (A := A) (Dc := Dc) h1 h2 hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eV s1) (eV s2))) 144 om rem hwm (by simp [HExpr.depth])
    ⟨mgVIn h300 hs1, mgVIn h300 hs2⟩ ⟨⟨trivial, trivial⟩, v1 + v2, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddMul {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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
  have ha := mgEvAddMul (R := R) (A := A) (Dc := Dc) hbv hiv hc hih hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eV b) (eMul (eC c) (eV i)))) (66 * w + 234) om rem hwm
    (by simp [HExpr.depth]) ⟨mgVIn h300 hb, ⟨trivial, mgVIn h300 hi⟩⟩
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, bv + c * iv, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddMulC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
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
  have ha := mgEvAddMulC (R := R) (A := A) (Dc := Dc) hbv hiv hc hd hih hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eAdd (eV b) (eMul (eC c) (eV i))) (eC d)))
    (66 * w + 294) om rem hwm (by simp [HExpr.depth])
    ⟨⟨mgVIn h300 hb, ⟨trivial, mgVIn h300 hi⟩⟩, trivial⟩
    ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, bv + c * iv + d, ha, h32⟩
    ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddLoadV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst b p : ℕ) (hb : 32 ≤ b ∧ b < 300) (hp : 32 ≤ p ∧ p < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv pv idx val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hpv : wm p = pv)
    (hp32 : 32 ≤ pv) (hmp : wm pv = idx) (hb32 : 32 ≤ bv + idx) (hsum : bv + idx < 2 ^ w)
    (hmb : wm (bv + idx) = val) (hrem : 174 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eLoad (eV p)))))
        wm om rem = some (wm', om, rem') ∧
      rem - 174 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have hlp : evalHExpr w R A Dc wm (eLoad (eV p)) = some idx :=
    (evalHExpr_load (mgEvVar hpv)).trans (congrArg some hmp)
  have ha : evalHExpr w R A Dc wm (eAdd (eV b) (eLoad (eV p))) = some (bv + idx) :=
    evalHExpr_add (mgEvVar hbv) hlp hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eV b) (eLoad (eV p)))) 174 om rem hwm
    (by simp [HExpr.depth]) ⟨mgVIn h300 hb, mgVIn h300 hp⟩
    ⟨⟨trivial, ⟨trivial, pv, mgEvVar hpv, hp32⟩⟩, bv + idx, ha, hb32⟩
    ((evalHExpr_load ha).trans (congrArg some hmb))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignLoadAddLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst b p c : ℕ) (hb : 32 ≤ b ∧ b < 300) (hp : 32 ≤ p ∧ p < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv pv idx val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv : wm b = bv) (hpv : wm p = pv) (hc : c < 2 ^ w)
    (hp32 : 32 ≤ pv + c) (hpc : pv + c < 2 ^ w) (hmp : wm (pv + c) = idx)
    (hb32 : 32 ≤ bv + idx) (hsum : bv + idx < 2 ^ w) (hmb : wm (bv + idx) = val)
    (hrem : 234 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eLoad (eAdd (eV b) (eLoad (eAdd (eV p) (eC c))))))
        wm om rem = some (wm', om, rem') ∧
      rem - 234 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) :=
  have hap := mgEvAddC (R := R) (A := A) (Dc := Dc) hpv hc hpc
  have hlp : evalHExpr w R A Dc wm (eLoad (eAdd (eV p) (eC c))) = some idx :=
    (evalHExpr_load hap).trans (congrArg some hmp)
  have ha : evalHExpr w R A Dc wm (eAdd (eV b) (eLoad (eAdd (eV p) (eC c)))) = some (bv + idx) :=
    evalHExpr_add (mgEvVar hbv) hlp hsum
  mgAssign R A u Dc hw dst (eLoad (eAdd (eV b) (eLoad (eAdd (eV p) (eC c))))) 234 om rem hwm
    (by simp [HExpr.depth]) ⟨mgVIn h300 hb, ⟨mgVIn h300 hp, trivial⟩⟩
    ⟨⟨trivial, ⟨⟨trivial, trivial⟩, pv + c, hap, hp32⟩⟩, bv + idx, ha, hb32⟩
    ((evalHExpr_load ha).trans (congrArg some hmb))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgAssignAddLoadAddC {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (dst a p c : ℕ) (ha : 32 ≤ a ∧ a < 300) (hp : 32 ≤ p ∧ p < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {av pv lv : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hav : wm a = av) (hpv : wm p = pv) (hc : c < 2 ^ w)
    (hp32 : 32 ≤ pv + c) (hpc : pv + c < 2 ^ w) (hmp : wm (pv + c) = lv)
    (hsum : av + lv < 2 ^ w) (hrem : 204 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst (eAdd (eV a) (eLoad (eAdd (eV p) (eC c)))))
        wm om rem = some (wm', om, rem') ∧
      rem - 204 ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ wm' dst = av + lv ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have hap := mgEvAddC (R := R) (A := A) (Dc := Dc) hpv hc hpc
  have hlp : evalHExpr w R A Dc wm (eLoad (eAdd (eV p) (eC c))) = some lv :=
    (evalHExpr_load hap).trans (congrArg some hmp)
  mgAssign R A u Dc hw dst (eAdd (eV a) (eLoad (eAdd (eV p) (eC c)))) 204 om rem hwm
    (by simp [HExpr.depth]) ⟨mgVIn h300 ha, ⟨mgVIn h300 hp, trivial⟩⟩
    ⟨trivial, ⟨⟨trivial, trivial⟩, pv + c, hap, hp32⟩⟩
    (evalHExpr_add (mgEvVar hav) hlp hsum)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgStoreAddVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (a1 a2 vS : ℕ) (ha1 : 32 ≤ a1 ∧ a1 < 300) (ha2 : 32 ≤ a2 ∧ a2 < 300)
    (hvS : 32 ≤ vS ∧ vS < 300) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {v1 v2 val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm a1 = v1) (h2 : wm a2 = v2) (hsum : v1 + v2 < 2 ^ w)
    (hv : wm vS = val) (hrem : 144 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eAdd (eV a1) (eV a2)) (eV vS)) wm om rem =
        some (wm', om, rem') ∧
      rem - 144 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' (v1 + v2) = val ∧
      (∀ a, 32 ≤ a → a ≠ v1 + v2 → wm' a = wm a) :=
  mgStore R A u Dc hw (eAdd (eV a1) (eV a2)) (eV vS) 144 om rem hwm (by simp [HExpr.depth])
    (by simp [HExpr.depth]) ⟨mgVIn h300 ha1, mgVIn h300 ha2⟩ (mgVIn h300 hvS)
    ⟨trivial, trivial⟩ trivial (mgEvAddV h1 h2 hsum) (mgEvVar hv)
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgStoreVLoadAddV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (p b i : ℕ) (hp : 32 ≤ p ∧ p < 300) (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {pv bv iv val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hpv : wm p = pv) (hbv : wm b = bv) (hiv : wm i = iv)
    (h32 : 32 ≤ bv + iv) (hsum : bv + iv < 2 ^ w) (hmem : wm (bv + iv) = val)
    (hrem : 174 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore (eV p) (eLoad (eAdd (eV b) (eV i)))) wm om rem =
        some (wm', om, rem') ∧
      rem - 174 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ wm' pv = val ∧
      (∀ a, 32 ≤ a → a ≠ pv → wm' a = wm a) :=
  have ha := mgEvAddV (R := R) (A := A) (Dc := Dc) hbv hiv hsum
  mgStore R A u Dc hw (eV p) (eLoad (eAdd (eV b) (eV i))) 174 om rem hwm (by simp [HExpr.depth])
    (by simp [HExpr.depth]) (mgVIn h300 hp) ⟨mgVIn h300 hb, mgVIn h300 hi⟩
    trivial ⟨⟨trivial, trivial⟩, bv + iv, ha, h32⟩
    (mgEvVar hpv) ((evalHExpr_load ha).trans (congrArg some hmem))
    (by dsimp only [hExprCost]; omega) hrem

private lemma mgStoreTripleVVVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (p s0 s1 s2 : ℕ)
    (hp : 32 ≤ p ∧ p < 300) (hs0 : 32 ≤ s0 ∧ s0 < 300)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {ptr x0 x1 x2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hptr300 : 300 ≤ ptr) (hptr_w : ptr + 2 < 2 ^ w)
    (hpv : wm p = ptr) (h0 : wm s0 = x0) (h1 : wm s1 = x1) (h2 : wm s2 = x2)
    (hrem : 354 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)) wm om rem =
        some (wm', om, rem') ∧
      rem - 354 ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' ptr = x0 ∧ wm' (ptr + 1) = x1 ∧ wm' (ptr + 2) = x2 ∧
      (∀ x, 32 ≤ x → (x < ptr ∨ ptr + 3 ≤ x) → wm' x = wm x) := by
  obtain ⟨wm', rem', hev, hr, v0, v1, v2, hf⟩ :=
    evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) (mgVIn h300 hp) (mgVIn h300 hs0) (mgVIn h300 hs1) (mgVIn h300 hs2)
      hwm (mgGe32 hptr300) hptr_w trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
      (mgEvVar hpv) (mgEvVar h0)
      (fun _ hfr => mgEvVar ((mgFrReg hfr hptr300 hs1).trans h1))
      (fun _ hfr => mgEvVar ((mgFrRegRg hfr hptr300 hs2).trans h2))
      (fun _ hfr => ⟨trivial, mgEvVar ((mgFrRegRg hfr hptr300 hp).trans hpv)⟩)
      (by dsimp only [hExprCost]; omega)
  have hlt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, by dsimp only [hExprCost] at hr; omega, hlt, v0, v1, v2, hf⟩

private lemma mgSubLeMono {r a b r' : ℕ} (hab : a ≤ b) (hr : r - a ≤ r') :
    r - b ≤ r' := by omega

private lemma mgStorePairAddMulCost (w b c i s0 s1 : ℕ) :
    2 * hExprCost w (eAdd (eV b) (eMul (eC c) (eV i))) +
      hExprCost w (eV s0) + hExprCost w (eV s1) + 120 ≤ 132 * w + 528 := by
  dsimp only [hExprCost]; omega

private lemma mgStorePairAddMulVV {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w)
    (h300 : 300 ≤ 2 ^ w) (b c i s0 s1 : ℕ)
    (hb : 32 ≤ b ∧ b < 300) (hi : 32 ≤ i ∧ i < 300)
    (hs0 : 32 ≤ s0 ∧ s0 < 300) (hs1 : 32 ≤ s1 ∧ s1 < 300)
    {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {bv iv x0 x1 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hbv300 : 300 ≤ bv) (hc : c < 2 ^ w)
    (hih : iv < 2 ^ (w - 1)) (hptr_w : bv + c * iv + 1 < 2 ^ w)
    (hbv : wm b = bv) (hiv : wm i = iv) (h0 : wm s0 = x0) (h1 : wm s1 = x1)
    (hrem : 132 * w + 528 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (hStorePair (eAdd (eV b) (eMul (eC c) (eV i))) (eV s0) (eV s1)) wm om rem =
        some (wm', om, rem') ∧
      rem - (132 * w + 528) ≤ rem' ∧
      wm' (bv + c * iv) = x0 ∧ wm' (bv + c * iv + 1) = x1 ∧
      (∀ x, 32 ≤ x → (x < bv + c * iv ∨ bv + c * iv + 2 ≤ x) → wm' x = wm x) := by
  have hptr300 : 300 ≤ bv + c * iv := mgGeAdd hbv300 _
  have hsum : bv + c * iv < 2 ^ w := mgLtOfAddLt hptr_w
  obtain ⟨wm', rem', hev, hr, v0, v1, hf⟩ :=
    evalMemStmt_hStorePair (R := R) (A := A) (u := u) (Dc := Dc)
      (pE := eAdd (eV b) (eMul (eC c) (eV i))) (v0 := eV s0) (v1 := eV s1)
      (om := om) (rem := rem)
      hw (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨mgVIn h300 hb, ⟨trivial, mgVIn h300 hi⟩⟩ (mgVIn h300 hs0) (mgVIn h300 hs1)
      hwm (mgGe32 hptr300) hptr_w ⟨trivial, ⟨trivial, trivial⟩⟩ trivial (fun _ _ => trivial)
      (mgEvAddMul hbv hiv hc hih hsum) (mgEvVar h0)
      (fun _ hfr => mgEvVar ((mgFrReg hfr hptr300 hs1).trans h1))
      (fun _ hfr => ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
        mgEvAddMul ((mgFrReg hfr hptr300 hb).trans hbv)
          ((mgFrReg hfr hptr300 hi).trans hiv) hc hih hsum⟩)
      (le_trans (mgStorePairAddMulCost w b c i s0 s1) hrem)
  exact ⟨wm', rem', hev, mgSubLeMono (mgStorePairAddMulCost w b c i s0 s1) hr, v0, v1, hf⟩

private lemma mgFor0V {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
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
    rw [Nat.sub_zero, mgSubAdd174 hC]; dsimp only [hExprCost]; omega
  obtain ⟨wm', om', rem', hev, hr, hI0⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) hw idx bnd
      (mgVIn h300 hidx) (mgVIn h300 hbnd) hne (eC 0) (eV hiS) sBody (C - 174)
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial (mgVIn h300 hhiS)
      wm om rem 0 hi hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (fun _ h1 => ⟨trivial, mgEvVar ((h1 hiS hhiS.1 hne_hi).trans hhi_eq)⟩)
      (Nat.zero_le _) hhi_w Inv hInv_frame
      (fun wA hA => by rw [Nat.sub_zero]; exact hInv_init wA hA)
      hInv_lo hStep (hcost.symm ▸ hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw hnso hev
  rw [hom] at hev
  have hlt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' hev hwm).2
  exact ⟨wm', rem', hev, hcost ▸ hr, hlt, hI0⟩

private lemma mgGetEq {α : Type*} {l1 l2 : List α} (hl : l1 = l2) {i : ℕ}
    (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst hl; rfl

private lemma mgGetAppendL {α : Type*} {l l1 : List α} {x : α} (hl : l = l1 ++ [x]) {i : ℕ}
    (h1 : i < l.length) (h2 : i < l1.length) : l[i]'h1 = l1[i]'h2 := by
  subst hl; exact List.getElem_append_left h2

private lemma mgGetAppendLast {α : Type*} {l l1 : List α} {x : α} (hl : l = l1 ++ [x]) {i : ℕ}
    (h1 : i < l.length) (hi : i = l1.length) : l[i]'h1 = x := by
  subst hl; subst hi; simp

/-! ##### Move: `flatStep_merge` (`hBuildMerge`) -/

def hMergeNeqExpr (x y : ℕ) : HExpr :=
  eAdd (eUlt (eV x) (eV y)) (eUlt (eV y) (eV x))

lemma hMergeNeqExpr_eval {w R A : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {wm : ℕ → ℕ} {x y : ℕ} (hx : 32 ≤ x ∧ x < 2 ^ w) (hy : 32 ≤ y ∧ y < 2 ^ w) :
    (hMergeNeqExpr x y).depth ≤ 32 ∧ (hMergeNeqExpr x y).VarsIn 32 (2 ^ w) ∧
    (hMergeNeqExpr x y).LoadsGe 32 w R A Dc wm ∧
    ∃ v, evalHExpr w R A Dc wm (hMergeNeqExpr x y) = some v ∧ (v = 0 ↔ wm x = wm y) := by
  have h4 : 2 < 2 ^ w := by
    calc 2 < 4 := by decide
      _ = 2 ^ 2 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have he1 : evalHExpr w R A Dc wm (eUlt (eV x) (eV y)) =
      some (if wm x < wm y then 1 else 0) :=
    evalHExpr_ult (evalHExpr_var _) (evalHExpr_var _)
  have he2 : evalHExpr w R A Dc wm (eUlt (eV y) (eV x)) =
      some (if wm y < wm x then 1 else 0) :=
    evalHExpr_ult (evalHExpr_var _) (evalHExpr_var _)
  have hsum : (if wm x < wm y then 1 else 0) + (if wm y < wm x then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  refine ⟨by simp [hMergeNeqExpr, HExpr.depth], ⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    _, evalHExpr_add he1 he2 hsum, ?_⟩
  by_cases h1 : wm x < wm y
  · rw [if_pos h1, if_neg (Nat.not_lt.mpr h1.le)]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Nat.ne_of_lt h1)⟩
  · rw [if_neg h1]
    by_cases h2 : wm y < wm x
    · rw [if_pos h2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (Nat.ne_of_gt h2)⟩
    · rw [if_neg h2]
      exact ⟨fun _ => Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1), fun _ => rfl⟩

private lemma mgIfNeq {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 2 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (x y : ℕ) (hx : 32 ≤ x ∧ x < 300) (hy : 32 ≤ y ∧ y < 300)
    (sThen sElse : MemStmt) {wm : ℕ → ℕ} (om : ℕ → ℕ) (rem : ℕ) {vx vy : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hvx : wm x = vx) (hvy : wm y = vy) (hrem : 246 ≤ rem) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero (hMergeNeqExpr x y) sThen sElse) wm om rem =
        evalMemStmt w R A u Dc (if vx = vy then sThen else sElse) wm1 om rem1 ∧
      rem - 246 ≤ rem1 ∧ (∀ a, wm1 a < 2 ^ w) ∧ (∀ a, 32 ≤ a → wm1 a = wm a) := by
  obtain ⟨hd, hv, hl, v, hev, hiff⟩ :=
    hMergeNeqExpr_eval (R := R) (A := A) (Dc := Dc) (wm := wm) hw
      (mgVIn h300 hx) (mgVIn h300 hy)
  obtain ⟨wm1, rem1, he, hr, hlt, hfr⟩ :=
    hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc) (sThen := sThen) (sElse := sElse)
      (om := om) (rem := rem) (by omega) hd hv hwm hl hev
      (by dsimp only [hMergeNeqExpr, hExprCost]; omega)
  have hcond : (if v = 0 then sThen else sElse) = (if vx = vy then sThen else sElse) := by
    by_cases h : vx = vy
    · rw [if_pos h, if_pos (hiff.mpr (by rw [hvx, hvy, h]))]
    · rw [if_neg h, if_neg (fun hz => h (by rw [← hvx, ← hvy]; exact hiff.mp hz))]
  rw [hcond] at he
  exact ⟨wm1, rem1, he, by dsimp only [hMergeNeqExpr, hExprCost] at hr; omega, hlt, hfr⟩

def hBuildMergeArcs : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvTermRet) (mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvRoundK) (eV dvTmp2))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvRoundK) (eV dvTmp3))),
      hIfZero (hMergeNeqExpr dvTmp5 dvTmp6) .nop (mSeqList
        [ hStore (eAdd (eV dvS0Ptr) (eV dvI)) (eV dvTmpD),
          hStoreTriple (eV dvHeap) (eV dvTmp5) (eV dvTmp6) (eV dvTmp4),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
          hAssign dvTmpD (eAdd (eV dvTmpD) (eC 1)) ]) ])

def hBuildMergeFilterSide (hdrReg side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp7 (eV dvHeap),
      hAssign dvAcc1 (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) (mSeqList
        [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
          hAssign dvAux0 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC side))),
          hAssign dvTmp6
            (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC (3 + side)))),
          hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvJ)))),
              hAssign dvTmp2 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp2)))),
              hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp2) (eC 1))))),
              hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) .nop (mSeqList
                [ hStore (eV dvHeap) (eLoad (eAdd (eV dvS0Ptr) (eV dvTmp1))),
                  hAssign dvHeap (eAdd (eV dvHeap) (eC 1)),
                  hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]) ]) ]),
      hStorePair (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))) (eV dvTmp7) (eV dvAcc1) ]

def hBuildMergeInt : MemStmt :=
  mSeqList
    [ hAssign dvAcc1 (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvWorkH) (mSeqList
        [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
          hAssign dvAux0 (eLoad (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5)))),
          hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC 3))),
          hForRange dvJ dvJBnd (eC 0) (eV dvAux0) (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvJ)))),
              hAssign dvTmp2 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
              hAssign dvTmp3 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp2)))),
              hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp2) (eC 1))))),
              hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) (mSeqList
                [ hStore (eAdd (eV dvS0Ptr) (eV dvTmp1)) (eV dvAcc1),
                  hAssign dvAcc1 (eAdd (eV dvAcc1) (eLoad (eAdd (eV dvTmp2) (eC 2)))) ])
                .nop ]) ]),
      hStore (eAdd (eV dvS4Ptr) (eV dvV)) (eV dvAcc1) ]

def hBuildMergeCopySide (side : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvQ (eLoad (eAdd (eV dvTmp6) (eC side))),
      hAssign dvTmp7 (eLoad (eAdd (eV dvTmp6) (eC (3 + side)))),
      hForRange dvJ dvJBnd (eC 0) (eV dvQ) (mSeqList
        [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvJ)))),
          hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvJ))) (eC 1))),
          hAssign dvTmp3 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
          hAssign dvAux0 (eLoad (eAdd (eV dvTmp3) (eC 2))),
          hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp3)))),
          hAssign dvOpX (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp3) (eC 1))))),
          hAssign dvTmp3 (eLoad (eAdd (eV dvS0Ptr) (eV dvTmp1))),
          hIfZero (hMergeNeqExpr dvTmp4 dvOpX)
            (hAssign dvTmp3 (eAdd (eV dvAux2) (eV dvTmp3)))
            (hAssign dvTmp3
              (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp3))) (eC side)))),
          hStoreTriple (eV dvHeap) (eV dvTmp2) (eV dvTmp3) (eV dvAux0),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
          hAssign dvAcc2 (eAdd (eV dvAcc2) (eC 1)) ]) ]

def hBuildMerge : MemStmt :=
  mSeqList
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
          hBuildMergeInt ]),
      hAssign dvWorkA (eV dvS2Ptr),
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

lemma hBuildMergeArcs_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildMergeArcs.AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildMergeArcs]
  refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (mgVi h294 (by decide)) trivial
      (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgStoreSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
    · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
        (mgVi h294 (by decide)) (mgVi h294 (by decide))
        (mgVi h294 (by decide)) (mgVi h294 (by decide))
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildMergeFilterSide_allSlotsLt (w hdrReg side : ℕ)
    (hh : hdrReg < 2 ^ w) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    (hBuildMergeFilterSide hdrReg side).AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildMergeFilterSide]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by simp [HExpr.depth])
        (by dsimp only [mgVarsInB]; decide)
    · exact mgAssignSlt h32 h294 (by decide) (by simp [HExpr.depth])
        (by dsimp only [mgVarsInB]; decide)
    · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (mgVi h294 (by decide)) trivial
          (hAllSlotsLt_mSeqList _ fun u hu => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact mgStoreSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
        · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
        · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · have hpV : (eAdd (eV hdrReg) (eMul (eC 2) (eV dvV))).VarsIn 0 (2 ^ w) :=
      ⟨⟨Nat.zero_le _, hh⟩, ⟨trivial, ⟨Nat.zero_le _, lt_of_lt_of_le (by decide) h294⟩⟩⟩
    have ht7 : (eV dvTmp7).VarsIn 0 (2 ^ w) :=
      ⟨Nat.zero_le _, lt_of_lt_of_le (by decide) h294⟩
    have ha1 : (eV dvAcc1).VarsIn 0 (2 ^ w) :=
      ⟨Nat.zero_le _, lt_of_lt_of_le (by decide) h294⟩
    exact hAllSlotsLt_mSeqList _
      (mgAllCons (mgStoreSlt0 h32 (by simp [HExpr.depth]) (by simp [HExpr.depth]) hpV ht7)
        (mgAllCons (mgStoreSlt0 h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
          ⟨hpV, trivial⟩ ha1) mgAllNil))

lemma hBuildMergeInt_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildMergeInt.AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildMergeInt]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · refine hIfZero_allSlotsLt w _ _ _ h32 (by decide) (mgVi h294 (by decide))
          (hAllSlotsLt_mSeqList _ ?_) trivial
        exact mgAllCons (mgStoreSlt h32 h294 (by decide) (by decide) (by decide) (by decide))
          (mgAllCons (mgAssignSlt h32 h294 (by decide) (by decide) (by decide)) mgAllNil)
  · exact mgStoreSlt h32 h294 (by decide) (by decide) (by decide) (by decide)

lemma hBuildMergeCopySide_allSlotsLt (w side : ℕ) (h32 : 32 ≤ 2 ^ w)
    (h294 : 294 ≤ 2 ^ w) : (hBuildMergeCopySide side).AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildMergeCopySide]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact mgAssignSlt h32 h294 (by decide) (by simp [HExpr.depth])
      (by dsimp only [mgVarsInB]; decide)
  · exact mgAssignSlt h32 h294 (by decide) (by simp [HExpr.depth])
      (by dsimp only [mgVarsInB]; decide)
  · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) (mgVi h294 (by decide))
        (mgAssignSlt h32 h294 (by decide) (by decide) (by decide))
        (mgAssignSlt h32 h294 (by decide) (by simp [HExpr.depth])
          (by dsimp only [mgVarsInB]; decide))
    · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
        (mgVi h294 (by decide)) (mgVi h294 (by decide))
        (mgVi h294 (by decide)) (mgVi h294 (by decide))
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildMerge_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    hBuildMerge.AllSlotsLt (2 ^ w) := by
  dsimp only [hBuildMerge]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact hBuildMergeArcs_allSlotsLt w h32 h294
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact hBuildMergeFilterSide_allSlotsLt w dvS2Ptr 0 (lt_of_lt_of_le (by decide) h294) h32 h294
    · exact hBuildMergeFilterSide_allSlotsLt w dvS3Ptr 1 (lt_of_lt_of_le (by decide) h294) h32 h294
    · exact hBuildMergeInt_allSlotsLt w h32 h294
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact hBuildFGFromLists_allSlotsLt w h32 h294
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
    · refine mgForSlt h32 h294 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (hAllSlotsLt_mSeqList _ fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
      · exact hBuildMergeCopySide_allSlotsLt w 0 h32 h294
      · exact hBuildMergeCopySide_allSlotsLt w 1 h32 h294
      · exact hStoreTriple_allSlotsLt w _ _ _ _ h32 (by decide) (by decide) (by decide) (by decide)
          (mgVi h294 (by decide)) (mgVi h294 (by decide))
          (mgVi h294 (by decide)) (mgVi h294 (by decide))
    · exact hWrite7Row_allSlotsLt w _ _ _ _ _ _ _ _ h32 h294 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (mgVi h294 (by decide)) (mgVi h294 (by decide)) (mgVi h294 (by decide))
        trivial trivial trivial (mgVi h294 (by decide)) (mgVi h294 (by decide))
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)
  · exact hAllocAndRunExecFlatStep_allSlotsLt w (eC 2) h32 h294 (by decide) trivial
  · exact mgAssignSlt h32 h294 (by decide) (by decide) (by decide)

lemma hBuildMergeArcs_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hBuildMergeArcs.maxConst < Bnd := by
  dsimp only [hBuildMergeArcs]
  refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun s hs => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · refine mgIfMc (mgExprMc7 h8 (by decide)) (by dsimp only [MemStmt.maxConst]; omega)
      (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgStoreMc7 h8 (by decide) (by decide)
    · exact hStoreTriple_maxConst (by omega) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
        (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)

lemma hBuildMergeFilterSide_maxConst {Bnd : ℕ} (hdrReg side : ℕ)
    (hs : 3 + side < Bnd) (h8 : 8 ≤ Bnd) :
    (hBuildMergeFilterSide hdrReg side).maxConst < Bnd := by
  dsimp only [hBuildMergeFilterSide]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs1 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
  rcases hs1 with rfl | rfl | rfl | rfl
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgAssignMc7 h8 (by decide)
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]
      exact ⟨⟨by omega, by omega, by omega⟩, hs⟩
    · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · refine mgIfMc (mgExprMc7 h8 (by decide)) (by dsimp only [MemStmt.maxConst]; omega)
          (mSeqList_maxConst_lt _ (by omega) fun u hu => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact mgStoreMc7 h8 (by decide) (by decide)
        · exact mgAssignMc7 h8 (by decide)
        · exact mgAssignMc7 h8 (by decide)
  · exact hStorePair_maxConst (by omega)
      (by simp only [HExpr.maxConst, max_lt_iff]; exact ⟨by omega, by omega, by omega⟩)
      (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))

lemma hBuildMergeInt_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) :
    hBuildMergeInt.maxConst < Bnd := by
  dsimp only [hBuildMergeInt]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact mgAssignMc7 h8 (by decide)
  · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · refine mgIfMc (mgExprMc7 h8 (by decide)) (mSeqList_maxConst_lt _ (by omega) ?_)
          (by dsimp only [MemStmt.maxConst]; omega)
        exact mgAllCons (mgStoreMc7 h8 (by decide) (by decide))
          (mgAllCons (mgAssignMc7 h8 (by decide)) mgAllNil)
  · exact mgStoreMc7 h8 (by decide) (by decide)

lemma hBuildMergeCopySide_maxConst {Bnd : ℕ} (side : ℕ)
    (hs : 3 + side < Bnd) (h8 : 8 ≤ Bnd) :
    (hBuildMergeCopySide side).maxConst < Bnd := by
  dsimp only [hBuildMergeCopySide]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs1 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
  rcases hs1 with rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; exact ⟨by omega, by omega⟩
  · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; exact ⟨by omega, hs⟩
  · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · refine mgIfMc (mgExprMc7 h8 (by decide)) (mgAssignMc7 h8 (by decide)) ?_
      simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · exact hStoreTriple_maxConst (by omega) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
        (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)

lemma hBuildMerge_maxConst {Bnd : ℕ} (h8 : 8 ≤ Bnd) : hBuildMerge.maxConst < Bnd := by
  dsimp only [hBuildMerge]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact hBuildMergeArcs_maxConst h8
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact hBuildMergeFilterSide_maxConst dvS2Ptr 0 (by omega) h8
    · exact hBuildMergeFilterSide_maxConst dvS3Ptr 1 (by omega) h8
    · exact hBuildMergeInt_maxConst h8
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact hBuildFGFromLists_maxConst (by omega)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun t ht => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · exact mgAssignMc7 h8 (by decide)
    · refine mgForMc h8 (by decide) (by decide) (mSeqList_maxConst_lt _ (by omega) fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact mgAssignMc7 h8 (by decide)
      · exact hBuildMergeCopySide_maxConst 0 (by omega) h8
      · exact hBuildMergeCopySide_maxConst 1 (by omega) h8
      · exact hStoreTriple_maxConst (by omega) (mgExprMc7 h8 (by decide))
          (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
    · exact hWrite7Row_maxConst (by omega) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
        (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
        (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide)) (mgExprMc7 h8 (by decide))
  · exact mgAssignMc7 h8 (by decide)
  · exact mgAssignMc7 h8 (by decide)
  · exact hAllocAndRunExecFlatStep_maxConst h8 (mgExprMc7 h8 (by decide))
  · exact mgAssignMc7 h8 (by decide)

lemma hBuildMergeArcs_noStoreOut : hBuildMergeArcs.NoStoreOut = true := by
  dsimp only [hBuildMergeArcs]
  refine hForRange_noStoreOut _ _ _ _ ?_
  dsimp only [mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ rfl ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hStoreTriple_noStoreOut,
    hAssign_noStoreOut, and_self]

lemma hBuildMergeFilterSide_noStoreOut (hdrReg side : ℕ) :
    (hBuildMergeFilterSide hdrReg side).NoStoreOut = true := by
  dsimp only [hBuildMergeFilterSide, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStorePair_noStoreOut,
    true_and, and_true]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ rfl ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hAssign_noStoreOut, and_self]

lemma hBuildMergeInt_noStoreOut : hBuildMergeInt.NoStoreOut = true := by
  dsimp only [hBuildMergeInt, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStore_noStoreOut,
    true_and, and_true]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ ?_ rfl
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hAssign_noStoreOut, and_self]

lemma hBuildMergeCopySide_noStoreOut (side : ℕ) :
    (hBuildMergeCopySide side).NoStoreOut = true := by
  dsimp only [hBuildMergeCopySide, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hForRange_noStoreOut _ _ _ _ ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStoreTriple_noStoreOut,
    true_and, and_true]
  exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)

lemma hBuildMerge_noStoreOut : hBuildMerge.NoStoreOut = true := by
  dsimp only [hBuildMerge, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hBuildMergeArcs_noStoreOut,
    hBuildFGFromLists_noStoreOut, hAllocAndRunExecFlatStep_noStoreOut, true_and, and_true]
  constructor
  · refine hForRange_noStoreOut _ _ _ _ ?_
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
      hBuildMergeFilterSide_noStoreOut, hBuildMergeInt_noStoreOut, and_self]
  · refine hForRange_noStoreOut _ _ _ _ ?_
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hWrite7Row_noStoreOut,
      true_and, and_true]
    refine hForRange_noStoreOut _ _ _ _ ?_
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut,
      hBuildMergeCopySide_noStoreOut, hStoreTriple_noStoreOut, and_self]

def buildMergeArcStepCost (w : ℕ) : ℕ := 700 * w + 2500
def buildMergeArcsCost (numA w : ℕ) : ℕ := 300 + numA * buildMergeArcStepCost w

def buildMergeFilterJCost (w : ℕ) : ℕ := 450 * w + 1500
def buildMergeFilterICost (maxOldDeg w : ℕ) : ℕ :=
  600 + 250 * w + maxOldDeg * buildMergeFilterJCost w
def buildMergeFilterSideCost (maxChLen maxOldDeg w : ℕ) : ℕ :=
  500 + 200 * w + maxChLen * buildMergeFilterICost maxOldDeg w

def buildMergeIntJCost (w : ℕ) : ℕ := 450 * w + 1400
def buildMergeIntICost (maxOldDeg w : ℕ) : ℕ :=
  600 + 250 * w + maxOldDeg * buildMergeIntJCost w
def buildMergeIntCost (maxChLen maxOldDeg w : ℕ) : ℕ :=
  400 + maxChLen * buildMergeIntICost maxOldDeg w

def buildMergeCopyJCost (w : ℕ) : ℕ := 600 * w + 2200
def buildMergeCopySideCost (maxOldDeg w : ℕ) : ℕ :=
  450 + 200 * w + maxOldDeg * buildMergeCopyJCost w

def buildMergeCost (numA numA' numW maxChLen maxOldDeg maxNewDeg sumCh sumNextOps
    maxArgs w : ℕ) : ℕ :=
  4000 + 600 * w + buildMergeArcsCost numA w +
    numW * (1000 + 300 * w + 2 * buildMergeFilterSideCost maxChLen maxOldDeg w +
      buildMergeIntCost maxChLen maxOldDeg w) +
    buildFGFromListsCost numW numA' maxNewDeg w +
    numW * (2500 + 400 * w +
      maxChLen * (1200 + 300 * w + 2 * buildMergeCopySideCost maxOldDeg w)) +
    allocAndExecFlatStepCost numW sumCh sumNextOps maxArgs w (eC 2)

def buildMergeArcsClobs : List ℕ :=
  [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvHeap, dvTmpD]
def buildMergeFilterClobs : List ℕ :=
  [dvTmp7, dvAcc1, dvI, dvIBnd, dvTmp5, dvAux0, dvTmp6, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3,
    dvTmp4, dvHeap]
def buildMergeIntClobs : List ℕ :=
  [dvAcc1, dvI, dvIBnd, dvTmp5, dvAux0, dvTmp6, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4]
def buildMergeCopyClobs : List ℕ :=
  [dvQ, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp7, dvAux0, dvOpX, dvHeap, dvAcc2]
def buildMergeClobs : List ℕ :=
  [dvStageM, dvStageN, dvRoundK, dvCurOps2, dvDescPtr, dvTermRet, dvWorkG, dvWorkF, dvS0Ptr,
    dvS1Ptr, dvHeap, dvTmpD, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvV, dvVBnd, dvTmp8, dvWorkH, dvWorkA,
    dvWorkB, dvWorkC, dvP1, dvChArrPtr, dvAux2, dvAux1, dvP0, dvWorkD, dvCurFg] ++
    buildMergeArcsClobs ++ buildMergeFilterClobs ++ buildMergeIntClobs ++
    buildFGFromListsClobs ++ buildMergeCopyClobs ++ allocAndExecFlatStepClobs

private def mgArcsPreClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6]
private def mgArcsBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvHeap, dvTmpD]
private lemma mgArcsClobs_lt300 : ∀ x ∈ buildMergeArcsClobs, x < 300 := by decide
private lemma mgArcsPre_lt300 : ∀ x ∈ mgArcsPreClobs, x < 300 := by decide
private lemma mgArcsBody_lt300 : ∀ x ∈ mgArcsBodyClobs, x < 300 := by decide

private lemma mgArcStepSum (w : ℕ) :
    (66 * w + 204) + (78 + (138 + (138 + (144 + (144 + (246 +
      (144 + (354 + (108 + 108))))))))) ≤ buildMergeArcStepCost w - 174 := by
  dsimp only [buildMergeArcStepCost]; omega

private lemma mgArcsCostSum (numA w : ℕ) :
    126 + numA * buildMergeArcStepCost w ≤ buildMergeArcsCost numA w := by
  dsimp only [buildMergeArcsCost]; omega

private lemma mgArcStepGe174 (w : ℕ) : 174 ≤ buildMergeArcStepCost w := by
  dsimp only [buildMergeArcStepCost]; omega
private lemma mgFilterJGe174 (w : ℕ) : 174 ≤ buildMergeFilterJCost w := by
  dsimp only [buildMergeFilterJCost]; omega
private lemma mgFilterIGe174 (d w : ℕ) : 174 ≤ buildMergeFilterICost d w := by
  dsimp only [buildMergeFilterICost]; omega
private lemma mgIntJGe174 (w : ℕ) : 174 ≤ buildMergeIntJCost w := by
  dsimp only [buildMergeIntJCost]; omega
private lemma mgIntIGe174 (d w : ℕ) : 174 ≤ buildMergeIntICost d w := by
  dsimp only [buildMergeIntICost]; omega
private lemma mgCopyJGe174 (w : ℕ) : 174 ≤ buildMergeCopyJCost w := by
  dsimp only [buildMergeCopyJCost]; omega

private lemma mgExtArcLenMono {numA : ℕ} (ps pd : Fin numA → ℕ) {a b : ℕ}
    (hab : a ≤ b) : (mergeExtArcList ps pd a).length ≤ (mergeExtArcList ps pd b).length := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    dsimp only [mergeExtArcList]
    split_ifs
    · rw [List.length_append, List.length_singleton]; omega
    · exact ih
    · exact ih

private def mgArcsBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvTmp5 (eLoad (eAdd (eV dvRoundK) (eV dvTmp2))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvRoundK) (eV dvTmp3))),
      hIfZero (hMergeNeqExpr dvTmp5 dvTmp6) .nop (mSeqList
        [ hStore (eAdd (eV dvS0Ptr) (eV dvI)) (eV dvTmpD),
          hStoreTriple (eV dvHeap) (eV dvTmp5) (eV dvTmp6) (eV dvTmp4),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
          hAssign dvTmpD (eAdd (eV dvTmpD) (eC 1)) ]) ]

private lemma mgArcsBody_nso : mgArcsBody.NoStoreOut = true := by
  dsimp only [mgArcsBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ rfl ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hStoreTriple_noStoreOut,
    hAssign_noStoreOut, and_self]

lemma evalMemStmt_hBuildMergeArcs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (numA oldATbl piPtr arcMapPtr arcInPtr : ℕ)
    (srcFn dstFn widFn : Fin numA → ℕ) (psFn pdFn : Fin numA → ℕ)
    (hATbl : ∀ e : Fin numA, wm (oldATbl + 3 * e.val) = srcFn e ∧
      wm (oldATbl + 3 * e.val + 1) = dstFn e ∧ wm (oldATbl + 3 * e.val + 2) = widFn e)
    (hPi : ∀ e : Fin numA, wm (piPtr + srcFn e) = psFn e ∧ wm (piPtr + dstFn e) = pdFn e)
    (hSrcBd : ∀ e : Fin numA, srcFn e < 2 ^ w ∧ dstFn e < 2 ^ w)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ arcMapPtr)
    (h32_pi : 0 < numA → 300 ≤ piPtr) (hPiEnd : ∀ e : Fin numA,
      piPtr + srcFn e < arcMapPtr ∧ piPtr + dstFn e < arcMapPtr)
    (h32_am : 300 ≤ arcMapPtr) (hAmEnd : arcMapPtr + numA ≤ arcInPtr)
    (hNumA_half : numA < 2 ^ (w - 1))
    (hHpEnd : arcInPtr + 3 * (mergeExtArcList psFn pdFn numA).length < 2 ^ w)
    (hTR : wm dvTermRet = numA) (hWF : wm dvWorkF = oldATbl) (hRK : wm dvRoundK = piPtr)
    (hS0 : wm dvS0Ptr = arcMapPtr) (hHp : wm dvHeap = arcInPtr) (hTD : wm dvTmpD = 0)
    {rem : ℕ} (hrem : buildMergeArcsCost numA w ≤ rem) :
    let extL := mergeExtArcList psFn pdFn numA
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildMergeArcs wm om rem = some (wm', om, rem') ∧
      rem - buildMergeArcsCost numA w ≤ rem' ∧
      wm' dvTmpD = extL.length ∧
      wm' dvHeap = arcInPtr + 3 * extL.length ∧
      (∀ idx : Fin extL.length, let e := extL[idx.val]'idx.isLt
        wm' (arcMapPtr + e.val) = idx.val ∧
        wm' (arcInPtr + 3 * idx.val) = psFn e ∧
        wm' (arcInPtr + 3 * idx.val + 1) = pdFn e ∧
        wm' (arcInPtr + 3 * idx.val + 2) = widFn e) ∧
      (∀ x, 32 ≤ x → x ∉ buildMergeArcsClobs →
        (x < arcMapPtr ∨ arcMapPtr + numA ≤ x) →
        (x < arcInPtr ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro extL
  have _ := hSrcBd
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have ham_le_ai : arcMapPtr ≤ arcInPtr := mgLeOfAddLe hAmEnd
  have h32_ai : 300 ≤ arcInPtr := le_trans h32_am ham_le_ai
  have hai_w : arcInPtr < 2 ^ w := mgLtOfAddLt hHpEnd
  have ham_w : arcMapPtr < 2 ^ w := lt_of_le_of_lt ham_le_ai hai_w
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w0 =>
    let curL := mergeExtArcList psFn pdFn (numA - n)
    n ≤ numA ∧ w0 dvIBnd = numA ∧ w0 dvI = numA - n ∧
    w0 dvTmpD = curL.length ∧
    w0 dvHeap = arcInPtr + 3 * curL.length ∧
    (∀ idx : Fin curL.length, let e := curL[idx.val]'idx.isLt
      w0 (arcMapPtr + e.val) = idx.val ∧
      w0 (arcInPtr + 3 * idx.val) = psFn e ∧
      w0 (arcInPtr + 3 * idx.val + 1) = pdFn e ∧
      w0 (arcInPtr + 3 * idx.val + 2) = widFn e) ∧
    (∀ x, 32 ≤ x → x ∉ buildMergeArcsClobs →
      (x < arcMapPtr ∨ arcMapPtr + numA ≤ x) →
      (x < arcInPtr ∨ w0 dvHeap ≤ x) → w0 x = wm x)
  have hfr : ∀ n wA wB, (∀ x, 32 ≤ x → wA x = wB x) → Inv n wA → Inv n wB := by
    intro n wA wB heq ⟨hn, hb, hi, htd, hhp, hrows, hk⟩
    have hhp_eq : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hn, (heq dvIBnd (by decide)).symm.trans hb,
      (heq dvI (by decide)).symm.trans hi,
      (heq dvTmpD (by decide)).symm.trans htd, hhp_eq.trans hhp, fun idx => ?_,
      fun x hx hn1 r1 r2 => (heq x hx).symm.trans (hk x hx hn1 r1 (hhp_eq ▸ r2))⟩
    obtain ⟨m0, a0, a1, a2⟩ := hrows idx
    exact ⟨(heq _ (mgGe32 (mgGeAdd h32_am _))).symm.trans m0,
      (heq _ (mgGe32 (mgGeAdd h32_ai _))).symm.trans a0,
      (heq _ (mgGe32 (mgGeAdd2 h32_ai _ _))).symm.trans a1,
      (heq _ (mgGe32 (mgGeAdd2 h32_ai _ _))).symm.trans a2⟩
  have hinit : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update wm dvI 0) dvIBnd numA x) → Inv numA wA := by
    intro wA hA
    dsimp only [Inv]
    rw [Nat.sub_self]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, fun idx => absurd idx.isLt (Nat.not_lt_zero _),
      fun x hx hn _ _ => ?_⟩
    · rw [hA dvIBnd (by decide), Function.update_self]
    · rw [hA dvI (by decide), Function.update_of_ne (by decide), Function.update_self]
    · rw [hA dvTmpD (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hTD]; rfl
    · rw [hA dvHeap (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hHp]; rfl
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hlo : ∀ n w0, Inv n w0 → w0 dvIBnd = numA ∧ w0 dvI = numA - n ∧
      (0 < n → w0 dvI < numA) := fun _ _ ⟨hn, hb, hi, _⟩ =>
    ⟨hb, hi, fun h0 => hi.symm ▸ mgSubLt h0 hn⟩
  have hstep : ∀ n w0 o0 r0, 0 < n → Inv n w0 → (∀ a, w0 a < 2 ^ w) →
      buildMergeArcStepCost w - 174 ≤ r0 → ∃ w1 o1 r1,
        evalMemStmt w R A u Dc mgArcsBody w0 o0 r0 = some (w1, o1, r1) ∧
        r0 - (buildMergeArcStepCost w - 174) ≤ r1 ∧
        w1 dvI = w0 dvI ∧ w1 dvIBnd = w0 dvIBnd ∧
        Inv (n - 1) (Function.update w1 dvI (w0 dvI + 1)) := by
    intro n w0 o0 r0 hn_pos ⟨hn_le, hb, hi, htd, hhp, hrows, hkeep⟩ hw0 hr0
    let e : Fin numA := ⟨numA - n, mgSubLt hn_pos hn_le⟩
    let curL := mergeExtArcList psFn pdFn e.val
    have hsub1 : numA - (n - 1) = e.val + 1 := mgSubPred hn_pos hn_le
    have hposA : 0 < numA := Nat.zero_lt_of_lt e.isLt
    have hat300 : 300 ≤ oldATbl := h32_at hposA
    have hpi300 : 300 ≤ piPtr := h32_pi hposA
    have he_half : e.val < 2 ^ (w - 1) := lt_trans e.isLt hNumA_half
    have hlow : ∀ a, 32 ≤ a → a ∉ buildMergeArcsClobs → a < arcMapPtr → w0 a = wm a :=
      fun a ha hn hlt => hkeep a ha hn (Or.inl hlt) (Or.inl (lt_of_lt_of_le hlt ham_le_ai))
    have hlowH : ∀ a, 300 ≤ a → a < arcMapPtr → w0 a = wm a :=
      fun a ha hlt => hlow a (mgGe32 ha) (mgNotMem300 mgArcsClobs_lt300 ha) hlt
    have h0_wf : w0 dvWorkF = oldATbl :=
      (hlow dvWorkF (by decide) (by decide) (mgLt300 (by decide) h32_am)).trans hWF
    have h0_rk : w0 dvRoundK = piPtr :=
      (hlow dvRoundK (by decide) (by decide) (mgLt300 (by decide) h32_am)).trans hRK
    have h0_s0 : w0 dvS0Ptr = arcMapPtr :=
      (hlow dvS0Ptr (by decide) (by decide) (mgLt300 (by decide) h32_am)).trans hS0
    have hat0_300 : 300 ≤ oldATbl + 3 * e.val := mgGeAdd hat300 _
    have hat0_lt : oldATbl + 3 * e.val < arcMapPtr := mgStrideLt0 e.isLt (by decide) hAtEnd
    have hat1_lt : oldATbl + 3 * e.val + 1 < arcMapPtr := mgStrideLt e.isLt (by decide) hAtEnd
    have hat2_lt : oldATbl + 3 * e.val + 2 < arcMapPtr := mgStrideLt e.isLt (by decide) hAtEnd
    obtain ⟨ha0, ha1, ha2⟩ := hATbl e
    obtain ⟨hps, hpd⟩ := hPi e
    obtain ⟨hps_lt, hpd_lt⟩ := hPiEnd e
    have hps_300 : 300 ≤ piPtr + srcFn e := mgGeAdd hpi300 _
    have hpd_300 : 300 ≤ piPtr + dstFn e := mgGeAdd hpi300 _
    have hbud := mgRemInit (mgArcStepSum w) hr0
    obtain ⟨w1, r1, ev1, hr1, hw1_lt, hv1, hf1⟩ :=
      mgAssignAddMul R A u Dc hw1 h300 dvTmp1 dvWorkF 3 dvI (by decide) (by decide) o0 r0 hw0
        h0_wf hi h3_w he_half (lt_trans hat0_lt ham_w) (mgHeadS hbud)
    have hbud := mgTailS hbud hr1
    obtain ⟨w2, r2, ev2, hr2, hw2_lt, hv2, hf2⟩ :=
      mgAssignLoadV R A u Dc hw1 h300 dvTmp2 dvTmp1 (by decide) o0 r1 hw1_lt hv1
        (mgGe32 hat0_300)
        ((mgFrHeap hf1 (by decide) hat0_300).trans ((hlowH _ hat0_300 hat0_lt).trans ha0))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hr2
    have h2_t1 : w2 dvTmp1 = oldATbl + 3 * e.val := (hf2 _ (by decide) (by decide)).trans hv1
    have hat1_300 : 300 ≤ oldATbl + 3 * e.val + 1 := mgGeAdd hat0_300 1
    obtain ⟨w3, r3, ev3, hr3, hw3_lt, hv3, hf3⟩ :=
      mgAssignLoadAddC R A u Dc hw1 h300 dvTmp3 dvTmp1 1 (by decide) o0 r2 hw2_lt h2_t1 h1_w
        (mgGe32 hat1_300) (lt_trans hat1_lt ham_w)
        ((mgFrHeap hf2 (by decide) hat1_300).trans ((mgFrHeap hf1 (by decide) hat1_300).trans
          ((hlowH _ hat1_300 hat1_lt).trans ha1))) (mgHeadS hbud)
    have hbud := mgTailS hbud hr3
    have h3_t1 : w3 dvTmp1 = oldATbl + 3 * e.val := (hf3 _ (by decide) (by decide)).trans h2_t1
    have hat2_300 : 300 ≤ oldATbl + 3 * e.val + 2 := mgGeAdd hat0_300 2
    obtain ⟨w4, r4, ev4, hr4, hw4_lt, hv4, hf4⟩ :=
      mgAssignLoadAddC R A u Dc hw1 h300 dvTmp4 dvTmp1 2 (by decide) o0 r3 hw3_lt h3_t1 h2_w
        (mgGe32 hat2_300) (lt_trans hat2_lt ham_w)
        ((mgFrHeap hf3 (by decide) hat2_300).trans ((mgFrHeap hf2 (by decide) hat2_300).trans
          ((mgFrHeap hf1 (by decide) hat2_300).trans ((hlowH _ hat2_300 hat2_lt).trans ha2))))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hr4
    have hfr04 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → w4 a = w0 a :=
      fun a ha hn => (hf4 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hf3 a ha (mgNeOfNotMem (by decide) hn)).trans
          ((hf2 a ha (mgNeOfNotMem (by decide) hn)).trans
            (hf1 a ha (mgNeOfNotMem (by decide) hn))))
    have h4_rk : w4 dvRoundK = piPtr := (hfr04 _ (by decide) (by decide)).trans h0_rk
    have h4_t2 : w4 dvTmp2 = srcFn e :=
      (hf4 _ (by decide) (by decide)).trans ((hf3 _ (by decide) (by decide)).trans hv2)
    obtain ⟨w5, r5, ev5, hr5, hw5_lt, hv5, hf5⟩ :=
      mgAssignLoadAddV R A u Dc hw1 h300 dvTmp5 dvRoundK dvTmp2 (by decide) (by decide) o0 r4
        hw4_lt h4_rk h4_t2 (mgGe32 hps_300) (lt_trans hps_lt ham_w)
        ((hfr04 _ (mgGe32 hps_300) (mgNotMem300 (by decide) hps_300)).trans
          ((hlowH _ hps_300 hps_lt).trans hps)) (mgHeadS hbud)
    have hbud := mgTailS hbud hr5
    have h5_rk : w5 dvRoundK = piPtr := (hf5 _ (by decide) (by decide)).trans h4_rk
    have h5_t3 : w5 dvTmp3 = dstFn e :=
      (hf5 _ (by decide) (by decide)).trans ((hf4 _ (by decide) (by decide)).trans hv3)
    obtain ⟨w6, r6, ev6, hr6, hw6_lt, hv6, hf6⟩ :=
      mgAssignLoadAddV R A u Dc hw1 h300 dvTmp6 dvRoundK dvTmp3 (by decide) (by decide) o0 r5
        hw5_lt h5_rk h5_t3 (mgGe32 hpd_300) (lt_trans hpd_lt ham_w)
        ((mgFrHeap hf5 (by decide) hpd_300).trans
          ((hfr04 _ (mgGe32 hpd_300) (mgNotMem300 (by decide) hpd_300)).trans
            ((hlowH _ hpd_300 hpd_lt).trans hpd))) (mgHeadS hbud)
    have hbud := mgTailS hbud hr6
    have hfr06 : ∀ a, 32 ≤ a → a ∉ mgArcsPreClobs → w6 a = w0 a := fun a ha hn =>
      (hf6 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hf5 a ha (mgNeOfNotMem (by decide) hn)).trans
          (hfr04 a ha (mgSubMem (by decide) hn)))
    have h6_t5 : w6 dvTmp5 = psFn e := (hf6 _ (by decide) (by decide)).trans hv5
    let sElse := mSeqList
      [ hStore (eAdd (eV dvS0Ptr) (eV dvI)) (eV dvTmpD),
        hStoreTriple (eV dvHeap) (eV dvTmp5) (eV dvTmp6) (eV dvTmp4),
        hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
        hAssign dvTmpD (eAdd (eV dvTmpD) (eC 1)) ]
    obtain ⟨w7, r7, hev_if, hr7, hw7_lt, hf67⟩ :=
      mgIfNeq R A u Dc hw2 h300 dvTmp5 dvTmp6 (by decide) (by decide) .nop sElse o0 r6
        hw6_lt h6_t5 hv6 (mgHeadS hbud)
    have hbud := mgTailS hbud hr7
    have hfr07 : ∀ a, 32 ≤ a → a ∉ mgArcsPreClobs → w7 a = w0 a := fun a ha hn =>
      (hf67 a ha).trans (hfr06 a ha hn)
    have hcur_succ : mergeExtArcList psFn pdFn (numA - (n - 1)) =
        if psFn e ≠ pdFn e then curL ++ [e] else curL := by
      rw [hsub1]; dsimp only [mergeExtArcList, curL]; rw [dif_pos e.isLt]
    have hmk : ∀ {wf rf},
        evalMemStmt w R A u Dc (hIfZero (hMergeNeqExpr dvTmp5 dvTmp6) .nop sElse) w6 o0 r6 =
          some (wf, o0, rf) →
        evalMemStmt w R A u Dc (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvI))),
            hAssign dvTmp2 (eLoad (eV dvTmp1)),
            hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
            hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC 2))),
            hAssign dvTmp5 (eLoad (eAdd (eV dvRoundK) (eV dvTmp2))),
            hAssign dvTmp6 (eLoad (eAdd (eV dvRoundK) (eV dvTmp3))),
            hIfZero (hMergeNeqExpr dvTmp5 dvTmp6) .nop sElse ]) w0 o0 r0 = some (wf, o0, rf) :=
      fun h7 => hMemStmt_seq_eq hw1 hw0 ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2
        (hMemStmt_seq_eq hw1 hw2_lt ev3 (hMemStmt_seq_eq hw1 hw3_lt ev4
          (hMemStmt_seq_eq hw1 hw4_lt ev5 (hMemStmt_seq_eq hw1 hw5_lt ev6 h7)))))
    by_cases heq : psFn e = pdFn e
    · rw [if_pos heq, evalMemStmt] at hev_if
      have hcur_eq : mergeExtArcList psFn pdFn (numA - (n - 1)) = curL := by
        rw [hcur_succ, if_neg (not_not.mpr heq)]
      have h7_i : w7 dvI = w0 dvI := hfr07 _ (by decide) (by decide)
      have h7_b : w7 dvIBnd = w0 dvIBnd := hfr07 _ (by decide) (by decide)
      have h7_hp : w7 dvHeap = arcInPtr + 3 * curL.length :=
        (hfr07 _ (by decide) (by decide)).trans hhp
      have h7_td : w7 dvTmpD = curL.length :=
        (hfr07 _ (by decide) (by decide)).trans htd
      have h7H : ∀ a, 300 ≤ a → w7 a = w0 a := fun a ha =>
        hfr07 a (mgGe32 ha) (mgNotMem300 mgArcsPre_lt300 ha)
      refine ⟨w7, o0, r7, hmk hev_if, mgDropL hbud, h7_i, h7_b,
        mgSubPredLe hn_le, ?_, ?_, ?_, ?_, fun idx => ?_, fun x hx hn r1' r2' => ?_⟩
      · rw [Function.update_of_ne (by decide), h7_b, hb]
      · rw [Function.update_self, hi, hsub1]
      · rw [Function.update_of_ne (by decide), hcur_eq, h7_td]
      · rw [Function.update_of_ne (by decide), hcur_eq, h7_hp]
      · dsimp only
        have hlt' : idx.val < curL.length := hcur_eq ▸ idx.isLt
        rw [mgGetEq hcur_eq idx.isLt hlt',
          mgUpdHi (by decide) (mgGeAdd h32_am _),
          mgUpdHi (by decide) (mgGeAdd h32_ai _),
          mgUpdHi (by decide) (mgGeAdd2 h32_ai _ _),
          mgUpdHi (by decide) (mgGeAdd2 h32_ai _ _)]
        obtain ⟨m0, a0, a1, a2⟩ := hrows ⟨idx.val, hlt'⟩
        exact ⟨(h7H _ (mgGeAdd h32_am _)).trans m0,
          (h7H _ (mgGeAdd h32_ai _)).trans a0,
          (h7H _ (mgGeAdd2 h32_ai _ _)).trans a1,
          (h7H _ (mgGeAdd2 h32_ai _ _)).trans a2⟩
      · rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        rw [Function.update_of_ne (by decide), h7_hp, ← hhp] at r2'
        exact (hfr07 x hx (mgSubMem (by decide) hn)).trans (hkeep x hx hn r1' r2')
    · rw [if_neg heq] at hev_if
      have hcur_eq : mergeExtArcList psFn pdFn (numA - (n - 1)) = curL ++ [e] := by
        rw [hcur_succ, if_pos heq]
      have hcur_len : (mergeExtArcList psFn pdFn (numA - (n - 1))).length = curL.length + 1 := by
        rw [hcur_eq, List.length_append, List.length_singleton]
      have hnext_le : curL.length + 1 ≤ extL.length := by
        have hm := mgExtArcLenMono psFn pdFn (show e.val + 1 ≤ numA from e.isLt)
        rwa [← hsub1, hcur_len] at hm
      have hhp3_w : arcInPtr + 3 * curL.length + 3 < 2 ^ w := by
        rw [mgMulStep]
        exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnext_le) _) hHpEnd
      have hhp2_w : arcInPtr + 3 * curL.length + 2 < 2 ^ w :=
        lt_trans (Nat.add_lt_add_left (by decide) _) hhp3_w
      have hcur_w : curL.length + 1 < 2 ^ w :=
        lt_of_le_of_lt hnext_le (lt_of_le_of_lt (mergeExtArcList_length_le psFn pdFn numA)
          (mgHalfLt hw1 hNumA_half))
      have hame_300 : 300 ≤ arcMapPtr + e.val := mgGeAdd h32_am _
      have hame_lt : arcMapPtr + e.val < arcInPtr := mgAddLtOfLe hAmEnd e.isLt
      have hptr_300 : 300 ≤ arcInPtr + 3 * curL.length := mgGeAdd h32_ai _
      have h7_s0 : w7 dvS0Ptr = arcMapPtr := (hfr07 _ (by decide) (by decide)).trans h0_s0
      have h7_i : w7 dvI = e.val := (hfr07 _ (by decide) (by decide)).trans hi
      have h7_td : w7 dvTmpD = curL.length := (hfr07 _ (by decide) (by decide)).trans htd
      have h7_hp : w7 dvHeap = arcInPtr + 3 * curL.length :=
        (hfr07 _ (by decide) (by decide)).trans hhp
      have h7_t4 : w7 dvTmp4 = widFn e :=
        (hf67 _ (by decide)).trans ((hf6 _ (by decide) (by decide)).trans
          ((hf5 _ (by decide) (by decide)).trans hv4))
      have h7_t5 : w7 dvTmp5 = psFn e := (hf67 _ (by decide)).trans h6_t5
      have h7_t6 : w7 dvTmp6 = pdFn e := (hf67 _ (by decide)).trans hv6
      obtain ⟨v1, rv1, ev_1, hrv1, hv1_lt, hvv1, hfv1⟩ :=
        mgStoreAddVV R A u Dc hw1 h300 dvS0Ptr dvI dvTmpD (by decide) (by decide) (by decide)
          o0 r7 hw7_lt h7_s0 h7_i (lt_trans hame_lt hai_w) h7_td (mgHeadS hbud)
      have hbud := mgTailS hbud hrv1
      obtain ⟨v2, rv2, ev_2, hrv2, hv2_lt, hv2_0, hv2_1, hv2_2, hfv2⟩ :=
        mgStoreTripleVVVV R A u Dc hw2 h300 dvHeap dvTmp5 dvTmp6 dvTmp4
          (by decide) (by decide) (by decide) (by decide) o0 rv1 hv1_lt hptr_300 hhp2_w
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_hp)
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_t5)
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_t6)
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_t4) (mgHeadS hbud)
      have hbud := mgTailS hbud hrv2
      have h2_hp : v2 dvHeap = arcInPtr + 3 * curL.length :=
        (mgFrRegRg hfv2 hptr_300 (by decide)).trans
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_hp)
      obtain ⟨v3, rv3, ev_3, hrv3, hv3_lt, hvv3, hfv3⟩ :=
        mgAssignAddC R A u Dc hw1 h300 dvHeap dvHeap 3 (by decide) o0 rv2 hv2_lt h2_hp
          h3_w hhp3_w (mgHeadS hbud)
      have hbud := mgTailS hbud hrv3
      have h3_td : v3 dvTmpD = curL.length :=
        (hfv3 _ (by decide) (by decide)).trans ((mgFrRegRg hfv2 hptr_300 (by decide)).trans
          ((mgFrReg hfv1 hame_300 (by decide)).trans h7_td))
      obtain ⟨v4, rv4, ev_4, hrv4, _, hvv4, hfv4⟩ :=
        mgAssignAddC R A u Dc hw1 h300 dvTmpD dvTmpD 1 (by decide) o0 rv3 hv3_lt h3_td
          h1_w hcur_w (mgHeadL hbud)
      have hrem_end := mgTailL hbud hrv4
      have ev_else : evalMemStmt w R A u Dc sElse w7 o0 r7 = some (v4, o0, rv4) :=
        hMemStmt_seq_eq hw1 hw7_lt ev_1 (hMemStmt_seq_eq hw1 hv1_lt ev_2
          (hMemStmt_seq_eq hw1 hv2_lt ev_3 ev_4))
      have hfr04v : ∀ x, 32 ≤ x → x ∉ mgArcsBodyClobs → x ≠ arcMapPtr + e.val →
          (x < arcInPtr + 3 * curL.length ∨ arcInPtr + 3 * curL.length + 3 ≤ x) →
          v4 x = w0 x := fun x hx hn hne hrg =>
        (hfv4 x hx (mgNeOfNotMem (by decide) hn)).trans
          ((hfv3 x hx (mgNeOfNotMem (by decide) hn)).trans
            ((hfv2 x hx hrg).trans ((hfv1 x hx hne).trans
              (hfr07 x hx (mgSubMem (by decide) hn)))))
      have h4_i : v4 dvI = w0 dvI :=
        hfr04v _ (by decide) (by decide) (mgNe300 (by decide) hame_300)
          (Or.inl (mgLt300 (by decide) hptr_300))
      have h4_b : v4 dvIBnd = w0 dvIBnd :=
        hfr04v _ (by decide) (by decide) (mgNe300 (by decide) hame_300)
          (Or.inl (mgLt300 (by decide) hptr_300))
      have h4_hp : v4 dvHeap = arcInPtr + 3 * (curL.length + 1) := by
        rw [hfv4 _ (by decide) (by decide), hvv3, mgMulStep]
      refine ⟨v4, o0, rv4, hmk (hev_if.trans ev_else), hrem_end, h4_i, h4_b,
        mgSubPredLe hn_le, ?_, ?_, ?_, ?_, fun idx => ?_, fun x hx hn r1' r2' => ?_⟩
      · rw [Function.update_of_ne (by decide), h4_b, hb]
      · rw [Function.update_self, hi, hsub1]
      · rw [Function.update_of_ne (by decide), hcur_len, hvv4]
      · rw [Function.update_of_ne (by decide), hcur_len, h4_hp]
      · dsimp only
        rw [mgUpdHi (by decide) (mgGeAdd h32_am _),
          mgUpdHi (by decide) (mgGeAdd h32_ai _),
          mgUpdHi (by decide) (mgGeAdd2 h32_ai _ _),
          mgUpdHi (by decide) (mgGeAdd2 h32_ai _ _)]
        have hlt_len : idx.val < curL.length + 1 := hcur_len ▸ idx.isLt
        by_cases hlt : idx.val < curL.length
        · rw [mgGetAppendL hcur_eq idx.isLt hlt]
          obtain ⟨m0, a0, a1, a2⟩ := hrows ⟨idx.val, hlt⟩
          have he_lt : (curL[idx.val]'hlt).val < e.val :=
            ((mergeExtArcList_mem_iff psFn pdFn e.val e.isLt.le _).mp
              (List.getElem_mem hlt)).1
          have hfrH : ∀ a, 300 ≤ a → a ≠ arcMapPtr + e.val →
              a < arcInPtr + 3 * curL.length → v4 a = w0 a := fun a ha hne h1 =>
            hfr04v a (mgGe32 ha) (mgNotMem300 mgArcsBody_lt300 ha) hne (Or.inl h1)
          have hne_ai : ∀ d, arcInPtr + 3 * idx.val + d ≠ arcMapPtr + e.val := fun d =>
            Nat.ne_of_gt (lt_of_lt_of_le hame_lt (mgGeAdd2 le_rfl _ d))
          exact ⟨(hfrH _ (mgGeAdd h32_am _) (mgAddNe (Nat.ne_of_lt he_lt))
              (lt_of_lt_of_le (mgAddLtOfLe hAmEnd (curL[idx.val]'hlt).isLt)
                (Nat.le_add_right _ _))).trans m0,
            (hfrH _ (mgGeAdd h32_ai _) (hne_ai 0)
              (mgStridePrev (d := 0) hlt (by decide))).trans a0,
            (hfrH _ (mgGeAdd2 h32_ai _ _) (hne_ai 1)
              (mgStridePrev hlt (by decide))).trans a1,
            (hfrH _ (mgGeAdd2 h32_ai _ _) (hne_ai 2)
              (mgStridePrev hlt (by decide))).trans a2⟩
        · have heqi : idx.val = curL.length := mgEqOfLtSucc hlt_len hlt
          rw [mgGetAppendLast hcur_eq idx.isLt heqi, heqi]
          have h24 : ∀ a, 300 ≤ a → v4 a = v2 a := fun a ha =>
            (mgFrHeap hfv4 (by decide) ha).trans (mgFrHeap hfv3 (by decide) ha)
          refine ⟨?_, (h24 _ hptr_300).trans hv2_0,
            (h24 _ (mgGeAdd hptr_300 1)).trans hv2_1,
            (h24 _ (mgGeAdd hptr_300 2)).trans hv2_2⟩
          exact (h24 _ hame_300).trans ((hfv2 _ (mgGe32 hame_300)
            (Or.inl (lt_of_lt_of_le hame_lt (Nat.le_add_right _ _)))).trans hvv1)
      · rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        rw [Function.update_of_ne (by decide), h4_hp] at r2'
        obtain ⟨hr_cur, hr_prev⟩ := mgRgStride r2'
        have hne_e : x ≠ arcMapPtr + e.val :=
          mgRgNe (Nat.le_add_right _ _) (Nat.add_lt_add_left e.isLt _) r1'
        exact (hfr04v x hx (mgSubMem (by decide) hn) hne_e hr_cur).trans
          (hkeep x hx hn r1' (hhp.symm ▸ hr_prev))
  have hbud0 := mgRemInit (mgArcsCostSum numA w) hrem
  obtain ⟨wm', rem', hev, hr, _, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvI dvIBnd dvTermRet (by decide) (by decide) (by decide)
      (by decide) (by decide) mgArcsBody mgArcsBody_nso (buildMergeArcStepCost w)
      (mgArcStepGe174 w) om rem numA hwm hTR
      (mgHalfLt hw1 hNumA_half) Inv hfr hinit hlo hstep (mgHeadL hbud0)
  rcases hI0 with ⟨_, _, _, htd_f, hhp_f, hrows_f, hfr_f⟩
  rw [Nat.sub_zero] at htd_f hhp_f hrows_f
  exact ⟨wm', rem', hev, mgTailL hbud0 hr, htd_f, hhp_f, hrows_f, hfr_f⟩

def listFilterMapPrefix {α : Type*} {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → α) : ℕ → List α
  | 0 => []
  | m + 1 =>
    if h : m < n then
      if P ⟨m, h⟩ then listFilterMapPrefix P f m ++ [f ⟨m, h⟩]
      else listFilterMapPrefix P f m
    else listFilterMapPrefix P f m

private lemma mgLfmpLenMono {α : Type*} {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → α) {a b : ℕ} (hab : a ≤ b) :
    (listFilterMapPrefix P f a).length ≤ (listFilterMapPrefix P f b).length := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    dsimp only [listFilterMapPrefix]
    split_ifs
    · rw [List.length_append, List.length_singleton]; omega
    · exact ih
    · exact ih

lemma listFilterMapPrefix_take_eq {α : Type*} {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → α) :
    ∀ m (hm : m ≤ n),
      listFilterMapPrefix P f m =
        ((List.finRange m).filterMap fun j =>
          if P ⟨j.val, by omega⟩ then some (f ⟨j.val, by omega⟩) else none)
  | 0, _ => by simp [listFilterMapPrefix]
  | m + 1, hm => by
    dsimp only [listFilterMapPrefix]
    rw [dif_pos (by omega), List.finRange_succ_last, List.filterMap_append,
      List.filterMap_map]
    simp only [Function.comp_def, Fin.val_castSucc, List.filterMap_cons, Fin.val_last,
      List.filterMap_nil]
    rw [← listFilterMapPrefix_take_eq P f m (by omega)]
    split_ifs with hP
    · rfl
    · rw [List.append_nil]

lemma listFilterMapPrefix_full {α : Type*} {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → α) :
    listFilterMapPrefix P f n =
      (List.finRange n).filterMap fun j => if P j then some (f j) else none :=
  listFilterMapPrefix_take_eq P f n le_rfl

lemma listFilterMapPrefix_map_sum {α : Type*} {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → α) (w : α → ℕ) :
    ∀ m, m ≤ n →
      ((listFilterMapPrefix P f m).map w).sum =
        finPrefixTake (fun j : Fin n => if P j then w (f j) else 0) m
  | 0, _ => by simp [listFilterMapPrefix, finPrefixTake_zero]
  | m + 1, hm => by
    dsimp only [listFilterMapPrefix]
    rw [dif_pos (by omega), finPrefixTake_succ _ (by omega)]
    split_ifs with hP
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        listFilterMapPrefix_map_sum P f w m (by omega)]
    · rw [listFilterMapPrefix_map_sum P f w m (by omega), Nat.add_zero]

lemma listFilterMapPrefix_getElem_of_pos {α : Type*} {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → α) {m : ℕ} (hm : m < n) (hP : P ⟨m, hm⟩) :
    (listFilterMapPrefix P f (m + 1))[(listFilterMapPrefix P f m).length]'(by
      dsimp only [listFilterMapPrefix]
      rw [dif_pos hm, if_pos hP, List.length_append, List.length_singleton]; omega) =
      f ⟨m, hm⟩ := by
  have hdef : listFilterMapPrefix P f (m + 1) = listFilterMapPrefix P f m ++ [f ⟨m, hm⟩] := by
    dsimp only [listFilterMapPrefix]; rw [dif_pos hm, if_pos hP]
  exact mgGetAppendLast hdef _ rfl

lemma listFilterMapPrefix_take_succ_of_pos {α : Type*} {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → α) :
    ∀ k, k ≤ n → ∀ m, m < k →
      (listFilterMapPrefix P f k).take (listFilterMapPrefix P f m).length =
        listFilterMapPrefix P f m
  | 0, _, _, hm => by omega
  | k + 1, hk, m, hm => by
    have hle : (listFilterMapPrefix P f m).length ≤ (listFilterMapPrefix P f k).length :=
      mgLfmpLenMono P f (by omega)
    have hprev : (listFilterMapPrefix P f k).take (listFilterMapPrefix P f m).length =
        listFilterMapPrefix P f m := by
      by_cases hmk : m = k
      · subst hmk; exact List.take_length
      · exact listFilterMapPrefix_take_succ_of_pos P f k (by omega) m (by omega)
    dsimp only [listFilterMapPrefix]
    rw [dif_pos (by omega)]
    split_ifs
    · rw [List.take_append_of_le_length hle]; exact hprev
    · exact hprev

private def mgTmp14 : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4]
private lemma mgTmp14_lt300 : ∀ x ∈ mgTmp14, x < 300 := by decide

private lemma mgLoadArc4Sum (w : ℕ) :
    (66 * w + 234) + ((66 * w + 204) + (174 + 234)) ≤ 132 * w + 846 := by omega

private lemma mgLoadArc4 {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw1 : 1 ≤ w) (h300 : 300 ≤ 2 ^ w)
    (sTail : MemStmt) {w0 : ℕ → ℕ} (o0 : ℕ → ℕ) (r0 : ℕ)
    {sidePtr oldATbl piPtr jv ev sv dv ps pd : ℕ}
    (hw0 : ∀ a, w0 a < 2 ^ w)
    (ht6 : w0 dvTmp6 = sidePtr) (hj : w0 dvJ = jv)
    (hwf : w0 dvWorkF = oldATbl) (hrk : w0 dvRoundK = piPtr)
    (hjh : jv < 2 ^ (w - 1)) (heh : ev < 2 ^ (w - 1))
    (hsp300 : 300 ≤ sidePtr) (hsp_w : sidePtr + 2 * jv < 2 ^ w)
    (hat300 : 300 ≤ oldATbl) (hat1_w : oldATbl + 3 * ev + 1 < 2 ^ w)
    (hpi300 : 300 ≤ piPtr) (hps_w : piPtr + sv < 2 ^ w) (hpd_w : piPtr + dv < 2 ^ w)
    (hm_e : w0 (sidePtr + 2 * jv) = ev)
    (hm_s : w0 (oldATbl + 3 * ev) = sv) (hm_d : w0 (oldATbl + 3 * ev + 1) = dv)
    (hm_ps : w0 (piPtr + sv) = ps) (hm_pd : w0 (piPtr + dv) = pd)
    (hrem : 132 * w + 846 ≤ r0) :
    ∃ y4 ry4,
      r0 - (132 * w + 846) ≤ ry4 ∧ (∀ a, y4 a < 2 ^ w) ∧
      y4 dvTmp1 = ev ∧ y4 dvTmp2 = oldATbl + 3 * ev ∧
      y4 dvTmp3 = ps ∧ y4 dvTmp4 = pd ∧
      (∀ a, 32 ≤ a → a ∉ mgTmp14 → y4 a = w0 a) ∧
      (∀ yf rf, evalMemStmt w R A u Dc sTail y4 o0 ry4 = some (yf, o0, rf) →
        evalMemStmt w R A u Dc (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvJ)))),
            hAssign dvTmp2 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
            hAssign dvTmp3 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp2)))),
            hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp2) (eC 1))))),
            sTail ]) w0 o0 r0 = some (yf, o0, rf)) := by
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hbud := mgRemInit (mgLoadArc4Sum w) hrem
  obtain ⟨y1, ry1, ey1, hry1, hy1_lt, hy1, hfy1⟩ :=
    mgAssignLoadAddMul R A u Dc hw1 h300 dvTmp1 dvTmp6 2 dvJ (by decide) (by decide) o0 r0 hw0
      ht6 hj h2_w hjh (mgGe32 (mgGeAdd hsp300 _)) hsp_w hm_e (mgHeadS hbud)
  have hbud := mgTailS hbud hry1
  obtain ⟨y2, ry2, ey2, hry2, hy2_lt, hy2, hfy2⟩ :=
    mgAssignAddMul R A u Dc hw1 h300 dvTmp2 dvWorkF 3 dvTmp1 (by decide) (by decide) o0 ry1 hy1_lt
      ((hfy1 _ (by decide) (by decide)).trans hwf) hy1 h3_w heh (mgLtOfAddLt hat1_w)
      (mgHeadS hbud)
  have hbud := mgTailS hbud hry2
  have h2H : ∀ a, 300 ≤ a → y2 a = w0 a := fun a ha =>
    (mgFrHeap hfy2 (by decide) ha).trans (mgFrHeap hfy1 (by decide) ha)
  have h2_rk : y2 dvRoundK = piPtr :=
    (hfy2 _ (by decide) (by decide)).trans ((hfy1 _ (by decide) (by decide)).trans hrk)
  have hat0_300 : 300 ≤ oldATbl + 3 * ev := mgGeAdd hat300 _
  have hps_300 : 300 ≤ piPtr + sv := mgGeAdd hpi300 _
  obtain ⟨y3, ry3, ey3, hry3, hy3_lt, hy3, hfy3⟩ :=
    mgAssignLoadAddLoadV R A u Dc hw1 h300 dvTmp3 dvRoundK dvTmp2 (by decide) (by decide) o0 ry2
      hy2_lt h2_rk hy2 (mgGe32 hat0_300) ((h2H _ hat0_300).trans hm_s)
      (mgGe32 hps_300) hps_w ((h2H _ hps_300).trans hm_ps) (mgHeadS hbud)
  have hbud := mgTailS hbud hry3
  have h3H : ∀ a, 300 ≤ a → y3 a = w0 a := fun a ha =>
    (mgFrHeap hfy3 (by decide) ha).trans (h2H a ha)
  have hat1_300 : 300 ≤ oldATbl + 3 * ev + 1 := mgGeAdd hat0_300 1
  have hpd_300 : 300 ≤ piPtr + dv := mgGeAdd hpi300 _
  obtain ⟨y4, ry4, ey4, hry4, hy4_lt, hy4, hfy4⟩ :=
    mgAssignLoadAddLoadAddC R A u Dc hw1 h300 dvTmp4 dvRoundK dvTmp2 1 (by decide) (by decide)
      o0 ry3 hy3_lt ((hfy3 _ (by decide) (by decide)).trans h2_rk)
      ((hfy3 _ (by decide) (by decide)).trans hy2) h1_w (mgGe32 hat1_300) hat1_w
      ((h3H _ hat1_300).trans hm_d) (mgGe32 hpd_300) hpd_w ((h3H _ hpd_300).trans hm_pd)
      (mgHeadL hbud)
  refine ⟨y4, ry4, mgTailL hbud hry4, hy4_lt,
    (hfy4 _ (by decide) (by decide)).trans ((hfy3 _ (by decide) (by decide)).trans
      ((hfy2 _ (by decide) (by decide)).trans hy1)),
    (hfy4 _ (by decide) (by decide)).trans ((hfy3 _ (by decide) (by decide)).trans hy2),
    (hfy4 _ (by decide) (by decide)).trans hy3, hy4,
    fun a ha hn => (hfy4 a ha (mgNeOfNotMem (by decide) hn)).trans
      ((hfy3 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hfy2 a ha (mgNeOfNotMem (by decide) hn)).trans
          (hfy1 a ha (mgNeOfNotMem (by decide) hn)))),
    fun _ _ h5 => hMemStmt_seq_eq hw1 hw0 ey1 (hMemStmt_seq_eq hw1 hy1_lt ey2
      (hMemStmt_seq_eq hw1 hy2_lt ey3 (hMemStmt_seq_eq hw1 hy3_lt ey4 h5)))⟩

private def mgFilterJBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvJ)))),
      hAssign dvTmp2 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp2)))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp2) (eC 1))))),
      hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) .nop (mSeqList
        [ hStore (eV dvHeap) (eLoad (eAdd (eV dvS0Ptr) (eV dvTmp1))),
          hAssign dvHeap (eAdd (eV dvHeap) (eC 1)),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]) ]

private lemma mgFilterJBody_nso : mgFilterJBody.NoStoreOut = true := by
  dsimp only [mgFilterJBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ rfl ?_
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hAssign_noStoreOut, and_self]

private def mgFilterJBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvHeap, dvAcc1]
private def mgFilterJClobs : List ℕ := dvJ :: dvJBnd :: mgFilterJBodyClobs
private def mgFilterIBodyClobs : List ℕ := [dvTmp5, dvAux0, dvTmp6] ++ mgFilterJClobs
private def mgFilterIClobs : List ℕ := dvI :: dvIBnd :: mgFilterIBodyClobs
private lemma mgFilterJBody_lt300 : ∀ x ∈ mgFilterJBodyClobs, x < 300 := by decide
private lemma mgFilterJ_lt300 : ∀ x ∈ mgFilterJClobs, x < 300 := by decide
private lemma mgFilterIBody_lt300 : ∀ x ∈ mgFilterIBodyClobs, x < 300 := by decide
private lemma mgFilterI_lt300 : ∀ x ∈ mgFilterIClobs, x < 300 := by decide

private lemma mgFilterJSum {w : ℕ} (hw : 9 ≤ w) :
    (132 * w + 846) + (246 + (174 + (108 + 108))) ≤ buildMergeFilterJCost w - 174 := by
  dsimp only [buildMergeFilterJCost]; omega

private lemma mgFilterISum {w deg maxOldDeg : ℕ} (hw : 9 ≤ w) (hd : deg ≤ maxOldDeg) :
    144 + ((66 * w + 294) + ((66 * w + 294) + (126 + deg * buildMergeFilterJCost w))) ≤
      buildMergeFilterICost maxOldDeg w - 174 := by
  have hm := Nat.mul_le_mul_right (buildMergeFilterJCost w) hd
  dsimp only [buildMergeFilterICost]; omega

private lemma mgFilterSideSum {w chLen maxChLen maxOldDeg : ℕ} (hw : 9 ≤ w)
    (hc : chLen ≤ maxChLen) :
    48 + (42 + ((126 + chLen * buildMergeFilterICost maxOldDeg w) + (132 * w + 528))) ≤
      buildMergeFilterSideCost maxChLen maxOldDeg w := by
  have hm := Nat.mul_le_mul_right (buildMergeFilterICost maxOldDeg w) hc
  dsimp only [buildMergeFilterSideCost]; omega

private lemma mgFilterJLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {u3 : ℕ → ℕ} (oI : ℕ → ℕ) (ru3 : ℕ) (hu3 : ∀ a, u3 a < 2 ^ w)
    (deg numA sidePtr oldATbl piPtr arcMapPtr hpI accI : ℕ)
    (arcFn : Fin deg → Fin numA) (srcFn dstFn psFn pdFn extIdxFn : Fin numA → ℕ)
    (hsp_bd : 0 < deg → 300 ≤ sidePtr ∧ sidePtr + 2 * deg ≤ hpI)
    (harc : ∀ j : Fin deg, u3 (sidePtr + 2 * j.val) = (arcFn j).val)
    (hATbl : ∀ e : Fin numA, u3 (oldATbl + 3 * e.val) = srcFn e ∧
      u3 (oldATbl + 3 * e.val + 1) = dstFn e)
    (hPi : ∀ e : Fin numA, u3 (piPtr + srcFn e) = psFn e ∧ u3 (piPtr + dstFn e) = pdFn e)
    (hArcMap : ∀ e : Fin numA, psFn e ≠ pdFn e → u3 (arcMapPtr + e.val) = extIdxFn e)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ hpI)
    (h32_pi : 0 < numA → 300 ≤ piPtr)
    (hPiEnd : ∀ e : Fin numA, piPtr + srcFn e < hpI ∧ piPtr + dstFn e < hpI)
    (h32_am : 0 < numA → 300 ≤ arcMapPtr) (hAmEnd : arcMapPtr + numA ≤ hpI)
    (h32_hpI : 300 ≤ hpI) (hdeg_half : deg < 2 ^ (w - 1)) (hnumA_half : numA < 2 ^ (w - 1))
    (hHpEnd : hpI + (listFilterMapPrefix (fun j => psFn (arcFn j) ≠ pdFn (arcFn j))
      (fun j => extIdxFn (arcFn j)) deg).length < 2 ^ w)
    (hAccEnd : accI + (listFilterMapPrefix (fun j => psFn (arcFn j) ≠ pdFn (arcFn j))
      (fun j => extIdxFn (arcFn j)) deg).length < 2 ^ w)
    (hA0 : u3 dvAux0 = deg) (hT6 : u3 dvTmp6 = sidePtr) (hWF : u3 dvWorkF = oldATbl)
    (hRK : u3 dvRoundK = piPtr) (hS0 : u3 dvS0Ptr = arcMapPtr)
    (hHp : u3 dvHeap = hpI) (hA1 : u3 dvAcc1 = accI)
    (hrem : 126 + deg * buildMergeFilterJCost w ≤ ru3) :
    let seg := listFilterMapPrefix (fun j => psFn (arcFn j) ≠ pdFn (arcFn j))
      (fun j => extIdxFn (arcFn j)) deg
    ∃ u4 ru4,
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvAux0) mgFilterJBody)
        u3 oI ru3 = some (u4, oI, ru4) ∧
      ru3 - (126 + deg * buildMergeFilterJCost w) ≤ ru4 ∧
      u4 dvHeap = hpI + seg.length ∧ u4 dvAcc1 = accI + seg.length ∧
      (∀ r : Fin seg.length, u4 (hpI + r.val) = seg[r.val]'r.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ mgFilterJClobs → (x < hpI ∨ hpI + seg.length ≤ x) → u4 x = u3 x) := by
  intro seg
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hhpI_w : hpI < 2 ^ w := mgLtOfAddLt hHpEnd
  let jP : Fin deg → Prop := fun j => psFn (arcFn j) ≠ pdFn (arcFn j)
  let jF : Fin deg → ℕ := fun j => extIdxFn (arcFn j)
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun q wJ =>
    let curL := listFilterMapPrefix jP jF (deg - q)
    q ≤ deg ∧ wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
    wJ dvHeap = hpI + curL.length ∧ wJ dvAcc1 = accI + curL.length ∧
    (∀ r : Fin curL.length, wJ (hpI + r.val) = curL[r.val]'r.isLt) ∧
    (∀ x, 32 ≤ x → x ∉ mgFilterJClobs → (x < hpI ∨ wJ dvHeap ≤ x) → wJ x = u3 x)
  have hfrJ : ∀ q wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvJ q wA → InvJ q wB := by
    intro q wA wB heq ⟨hq, hbj, hjj, hhj, haj, hrj, hkj⟩
    have hhp : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    exact ⟨hq, (heq _ (by decide)).symm.trans hbj, (heq _ (by decide)).symm.trans hjj,
      hhp.trans hhj, (heq _ (by decide)).symm.trans haj,
      fun r => (heq _ (mgGe32 (mgGeAdd h32_hpI _))).symm.trans (hrj r),
      fun x hx hn r1 => (heq x hx).symm.trans (hkj x hx hn (hhp ▸ r1))⟩
  have hinitJ : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update u3 dvJ 0) dvJBnd deg x) → InvJ deg wA := by
    intro wA hA; dsimp only [InvJ]; rw [Nat.sub_self]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, fun r => absurd r.isLt (Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hHp]; rfl
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hA1]; rfl
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hloJ : ∀ q wJ, InvJ q wJ → wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
      (0 < q → wJ dvJ < deg) := fun _ _ ⟨hq, hbj, hjj, _⟩ =>
    ⟨hbj, hjj, fun h0 => hjj.symm ▸ mgSubLt h0 hq⟩
  have hstepJ : ∀ q wJ oJ rJ, 0 < q → InvJ q wJ → (∀ a, wJ a < 2 ^ w) →
      buildMergeFilterJCost w - 174 ≤ rJ → ∃ wJ' oJ' rJ',
        evalMemStmt w R A u Dc mgFilterJBody wJ oJ rJ = some (wJ', oJ', rJ') ∧
        rJ - (buildMergeFilterJCost w - 174) ≤ rJ' ∧
        wJ' dvJ = wJ dvJ ∧ wJ' dvJBnd = wJ dvJBnd ∧
        InvJ (q - 1) (Function.update wJ' dvJ (wJ dvJ + 1)) := by
    intro q wJ oJ rJ hq_pos ⟨hq_le, hbj, hjj, hhj, haj, hrj, hkj⟩ hwJ hrJ
    let j : Fin deg := ⟨deg - q, mgSubLt hq_pos hq_le⟩
    let curL := listFilterMapPrefix jP jF j.val
    let e := arcFn j
    have hsub1 : deg - (q - 1) = j.val + 1 := mgSubPred hq_pos hq_le
    obtain ⟨hsp300, hspEnd⟩ := hsp_bd (Nat.zero_lt_of_lt j.isLt)
    have hposA : 0 < numA := Nat.zero_lt_of_lt e.isLt
    have hat300 := h32_at hposA
    have hpi300 := h32_pi hposA
    have hlowH : ∀ a, 300 ≤ a → a < hpI → wJ a = u3 a := fun a ha hlt =>
      hkj a (mgGe32 ha) (mgNotMem300 mgFilterJ_lt300 ha) (Or.inl hlt)
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mgFilterJClobs → wJ s = u3 s := fun s hs hn =>
      hkj s hs.1 hn (Or.inl (mgLt300 hs.2 h32_hpI))
    have hsp_lt : sidePtr + 2 * j.val < hpI := mgStrideLt0 j.isLt (by decide) hspEnd
    have hat0_lt : oldATbl + 3 * e.val < hpI := mgStrideLt0 e.isLt (by decide) hAtEnd
    have hat1_lt : oldATbl + 3 * e.val + 1 < hpI := mgStrideLt e.isLt (by decide) hAtEnd
    obtain ⟨hps_lt, hpd_lt⟩ := hPiEnd e
    let sElse := mSeqList
      [ hStore (eV dvHeap) (eLoad (eAdd (eV dvS0Ptr) (eV dvTmp1))),
        hAssign dvHeap (eAdd (eV dvHeap) (eC 1)),
        hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]
    have hbud := mgRemInit (mgFilterJSum hw) hrJ
    obtain ⟨y4, ry4, hry4, hy4_lt, hy4_1, _, hy4_3, hy4_4, hfr04, hmk⟩ :=
      mgLoadArc4 R A u Dc hw1 h300 (hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) .nop sElse)
        oJ rJ hwJ
        ((hreg _ (by decide) (by decide)).trans hT6) hjj
        ((hreg _ (by decide) (by decide)).trans hWF)
        ((hreg _ (by decide) (by decide)).trans hRK)
        (lt_trans j.isLt hdeg_half) (lt_trans e.isLt hnumA_half)
        hsp300 (lt_trans hsp_lt hhpI_w) hat300 (lt_trans hat1_lt hhpI_w)
        hpi300 (lt_trans hps_lt hhpI_w) (lt_trans hpd_lt hhpI_w)
        ((hlowH _ (mgGeAdd hsp300 _) hsp_lt).trans (harc j))
        ((hlowH _ (mgGeAdd hat300 _) hat0_lt).trans (hATbl e).1)
        ((hlowH _ (mgGeAdd2 hat300 _ 1) hat1_lt).trans (hATbl e).2)
        ((hlowH _ (mgGeAdd hpi300 _) hps_lt).trans (hPi e).1)
        ((hlowH _ (mgGeAdd hpi300 _) hpd_lt).trans (hPi e).2) (mgHeadS hbud)
    have hbud := mgTailS hbud hry4
    obtain ⟨y5, ry5, hev_if, hry5, hy5_lt, hf45⟩ :=
      mgIfNeq R A u Dc hw2 h300 dvTmp3 dvTmp4 (by decide) (by decide) .nop sElse oJ ry4
        hy4_lt hy4_3 hy4_4 (mgHeadS hbud)
    have hbud := mgTailS hbud hry5
    have hfr05 : ∀ a, 32 ≤ a → a ∉ mgTmp14 → y5 a = wJ a := fun a ha hn =>
      (hf45 a ha).trans (hfr04 a ha hn)
    have hcur_succ : listFilterMapPrefix jP jF (deg - (q - 1)) =
        if psFn e ≠ pdFn e then curL ++ [extIdxFn e] else curL := by
      rw [hsub1]; dsimp only [listFilterMapPrefix, curL, jP, jF, e]; rw [dif_pos j.isLt]
    by_cases hpeq : psFn e = pdFn e
    · rw [if_pos hpeq, evalMemStmt] at hev_if
      have hcur_eq : listFilterMapPrefix jP jF (deg - (q - 1)) = curL := by
        rw [hcur_succ, if_neg (not_not.mpr hpeq)]
      have h5_hp : y5 dvHeap = hpI + curL.length := (hfr05 _ (by decide) (by decide)).trans hhj
      refine ⟨y5, oJ, ry5, hmk y5 ry5 hev_if, mgDropL hbud,
        hfr05 _ (by decide) (by decide), hfr05 _ (by decide) (by decide),
        mgSubPredLe hq_le, ?_, ?_, ?_, ?_, fun r => ?_, fun x hx hn r1' => ?_⟩
      · rw [Function.update_of_ne (by decide), hfr05 _ (by decide) (by decide), hbj]
      · rw [Function.update_self, hjj, hsub1]
      · rw [Function.update_of_ne (by decide), hcur_eq, h5_hp]
      · rw [Function.update_of_ne (by decide), hcur_eq, hfr05 _ (by decide) (by decide), haj]
      · rw [mgUpdHi (by decide) (mgGeAdd h32_hpI _)]
        have hlt' : r.val < curL.length := hcur_eq ▸ r.isLt
        rw [mgGetEq hcur_eq r.isLt hlt']
        exact (hfr05 _ (mgGe32 (mgGeAdd h32_hpI _))
          (mgNotMem300 mgTmp14_lt300 (mgGeAdd h32_hpI _))).trans (hrj ⟨r.val, hlt'⟩)
      · rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        rw [Function.update_of_ne (by decide), h5_hp, ← hhj] at r1'
        exact (hfr05 x hx (mgSubMem (by decide) hn)).trans (hkj x hx hn r1')
    · rw [if_neg hpeq] at hev_if
      have hcur_eq : listFilterMapPrefix jP jF (deg - (q - 1)) = curL ++ [extIdxFn e] := by
        rw [hcur_succ, if_pos hpeq]
      have hcur_len : (listFilterMapPrefix jP jF (deg - (q - 1))).length = curL.length + 1 := by
        rw [hcur_eq, List.length_append, List.length_singleton]
      have hnext_le : curL.length + 1 ≤ seg.length := by
        have hm := mgLfmpLenMono jP jF (show j.val + 1 ≤ deg from j.isLt)
        rwa [← hsub1, hcur_len] at hm
      have hhp_nxt : hpI + curL.length + 1 < 2 ^ w := by
        rw [Nat.add_assoc]; exact lt_of_le_of_lt (Nat.add_le_add_left hnext_le _) hHpEnd
      have hacc_nxt : accI + curL.length + 1 < 2 ^ w := by
        rw [Nat.add_assoc]; exact lt_of_le_of_lt (Nat.add_le_add_left hnext_le _) hAccEnd
      have ham300 := h32_am hposA
      have hame_300 : 300 ≤ arcMapPtr + e.val := mgGeAdd ham300 _
      have hame_lt : arcMapPtr + e.val < hpI := mgAddLtOfLe hAmEnd e.isLt
      have hdst_300 : 300 ≤ hpI + curL.length := mgGeAdd h32_hpI _
      have h5_hp : y5 dvHeap = hpI + curL.length := (hfr05 _ (by decide) (by decide)).trans hhj
      have h5_a1 : y5 dvAcc1 = accI + curL.length := (hfr05 _ (by decide) (by decide)).trans haj
      have h5_s0 : y5 dvS0Ptr = arcMapPtr :=
        (hfr05 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hS0)
      have h5_t1 : y5 dvTmp1 = e.val := (hf45 _ (by decide)).trans hy4_1
      have h5_am : y5 (arcMapPtr + e.val) = extIdxFn e :=
        (hfr05 _ (mgGe32 hame_300) (mgNotMem300 mgTmp14_lt300 hame_300)).trans
          ((hlowH _ hame_300 hame_lt).trans (hArcMap e hpeq))
      obtain ⟨z1, rz1, ez1, hrz1, hz1_lt, hzv1, hfz1⟩ :=
        mgStoreVLoadAddV R A u Dc hw1 h300 dvHeap dvS0Ptr dvTmp1
          (by decide) (by decide) (by decide) oJ ry5 hy5_lt h5_hp h5_s0 h5_t1
          (mgGe32 hame_300) (lt_trans hame_lt hhpI_w) h5_am (mgHeadS hbud)
      have hbud := mgTailS hbud hrz1
      obtain ⟨z2, rz2, ez2, hrz2, hz2_lt, hzv2, hfz2⟩ :=
        mgAssignAddC R A u Dc hw1 h300 dvHeap dvHeap 1 (by decide) oJ rz1 hz1_lt
          ((mgFrReg hfz1 hdst_300 (by decide)).trans h5_hp) h1_w hhp_nxt (mgHeadS hbud)
      have hbud := mgTailS hbud hrz2
      obtain ⟨z3, rz3, ez3, hrz3, _, hzv3, hfz3⟩ :=
        mgAssignAddC R A u Dc hw1 h300 dvAcc1 dvAcc1 1 (by decide) oJ rz2 hz2_lt
          ((hfz2 _ (by decide) (by decide)).trans ((mgFrReg hfz1 hdst_300 (by decide)).trans h5_a1))
          h1_w hacc_nxt (mgHeadL hbud)
      have ev_else : evalMemStmt w R A u Dc sElse y5 oJ ry5 = some (z3, oJ, rz3) :=
        hMemStmt_seq_eq hw1 hy5_lt ez1 (hMemStmt_seq_eq hw1 hz1_lt ez2 ez3)
      have hfr03z : ∀ a, 32 ≤ a → a ∉ mgFilterJBodyClobs → a ≠ hpI + curL.length → z3 a = wJ a :=
        fun a ha hn hne => (hfz3 a ha (mgNeOfNotMem (by decide) hn)).trans
          ((hfz2 a ha (mgNeOfNotMem (by decide) hn)).trans
            ((hfz1 a ha hne).trans (hfr05 a ha (mgSubMem (by decide) hn))))
      have h3_j : z3 dvJ = wJ dvJ :=
        hfr03z _ (by decide) (by decide) (mgNe300 (by decide) hdst_300)
      have h3_jb : z3 dvJBnd = wJ dvJBnd :=
        hfr03z _ (by decide) (by decide) (mgNe300 (by decide) hdst_300)
      have h3_hp : z3 dvHeap = hpI + curL.length + 1 :=
        (hfz3 _ (by decide) (by decide)).trans hzv2
      refine ⟨z3, oJ, rz3, hmk z3 rz3 (hev_if.trans ev_else), mgTailL hbud hrz3,
        h3_j, h3_jb, mgSubPredLe hq_le, ?_, ?_, ?_, ?_, fun r => ?_, fun x hx hn r1' => ?_⟩
      · rw [Function.update_of_ne (by decide), h3_jb, hbj]
      · rw [Function.update_self, hjj, hsub1]
      · rw [Function.update_of_ne (by decide), hcur_len, h3_hp, Nat.add_assoc]
      · rw [Function.update_of_ne (by decide), hcur_len, hzv3, Nat.add_assoc]
      · rw [mgUpdHi (by decide) (mgGeAdd h32_hpI _)]
        have hlt_len : r.val < curL.length + 1 := hcur_len ▸ r.isLt
        by_cases hlt : r.val < curL.length
        · rw [mgGetAppendL hcur_eq r.isLt hlt]
          exact (hfr03z _ (mgGe32 (mgGeAdd h32_hpI _))
            (mgNotMem300 mgFilterJBody_lt300 (mgGeAdd h32_hpI _))
            (mgAddNe (Nat.ne_of_lt hlt))).trans (hrj ⟨r.val, hlt⟩)
        · have hreq : r.val = curL.length := mgEqOfLtSucc hlt_len hlt
          rw [mgGetAppendLast hcur_eq r.isLt hreq, hreq]
          exact (mgFrHeap hfz3 (by decide) hdst_300).trans
            ((mgFrHeap hfz2 (by decide) hdst_300).trans hzv1)
      · rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        rw [Function.update_of_ne (by decide), h3_hp] at r1'
        obtain ⟨hne, hr_prev⟩ := mgRgStep r1'
        exact (hfr03z x hx (mgSubMem (by decide) hn) hne).trans
          (hkj x hx hn (hhj.symm ▸ hr_prev))
  obtain ⟨u4, ru4, eu4, hru4, _, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide)
      (by decide) (by decide) mgFilterJBody mgFilterJBody_nso (buildMergeFilterJCost w)
      (mgFilterJGe174 w) oI ru3 deg hu3 hA0
      (mgHalfLt hw1 hdeg_half) InvJ hfrJ hinitJ hloJ hstepJ hrem
  rcases hI0 with ⟨_, _, _, u4_hp, u4_a1, u4_rows, u4_fr⟩
  rw [Nat.sub_zero] at u4_hp u4_a1 u4_rows
  exact ⟨u4, ru4, eu4, hru4, u4_hp, u4_a1, u4_rows,
    fun x hx hn hrg => u4_fr x hx hn (u4_hp.symm ▸ hrg)⟩

lemma evalMemStmt_hBuildMergeFilterSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (hdrReg side : ℕ) (hside : side = 0 ∨ side = 1) (h32_hdr : 32 ≤ hdrReg ∧ hdrReg < 300)
    (hne_hdr : hdrReg ∉ buildMergeFilterClobs ++
      [dvWorkG, dvWorkF, dvRoundK, dvS0Ptr, dvTmp8, dvWorkH, dvV])
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hdrPtr chPtr oldVTbl oldATbl piPtr arcMapPtr wIdx chLen numV numA numA'
      maxChLen maxOldDeg hpStart : ℕ)
    (chFn : Fin chLen → Fin numV) (degFn : Fin numV → ℕ) (sidePtrFn : Fin numV → ℕ)
    (arcIdxFn : ∀ vIdx : Fin numV, Fin (degFn vIdx) → Fin numA)
    (srcFn dstFn : Fin numA → ℕ) (psFn pdFn : Fin numA → ℕ) (extIdxFn : Fin numA → ℕ)
    (hCh : ∀ i : Fin chLen, wm (chPtr + i.val) = (chFn i).val)
    (hOldV : ∀ vIdx : Fin numV,
      wm (oldVTbl + 5 * vIdx.val + side) = degFn vIdx ∧
      wm (oldVTbl + 5 * vIdx.val + 3 + side) = sidePtrFn vIdx ∧
      (0 < degFn vIdx → 300 ≤ sidePtrFn vIdx ∧ sidePtrFn vIdx + 2 * degFn vIdx ≤ hpStart) ∧
      ∀ j : Fin (degFn vIdx), wm (sidePtrFn vIdx + 2 * j.val) = (arcIdxFn vIdx j).val)
    (hATbl : ∀ e : Fin numA,
      wm (oldATbl + 3 * e.val) = srcFn e ∧ wm (oldATbl + 3 * e.val + 1) = dstFn e)
    (hPi : ∀ e : Fin numA,
      wm (piPtr + srcFn e) = psFn e ∧ wm (piPtr + dstFn e) = pdFn e)
    (hArcMap : ∀ e : Fin numA, psFn e ≠ pdFn e →
      wm (arcMapPtr + e.val) = extIdxFn e ∧ extIdxFn e < numA')
    (h32_ch : 0 < chLen → 300 ≤ chPtr) (hChEnd : 0 < chLen → chPtr + chLen ≤ hpStart)
    (h32_ov : 300 ≤ oldVTbl) (hOvEnd : oldVTbl + 5 * numV ≤ hpStart)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ hpStart)
    (h32_pi : 0 < numA → 300 ≤ piPtr)
    (hPiEnd : ∀ e : Fin numA, piPtr + srcFn e < hpStart ∧ piPtr + dstFn e < hpStart)
    (h32_am : 0 < numA → 300 ≤ arcMapPtr) (hAmEnd : arcMapPtr + numA ≤ hpStart)
    (h32_hd : 300 ≤ hdrPtr) (hHdEnd : hdrPtr + 2 * wIdx + 2 ≤ hpStart)
    (h32_hp : 300 ≤ hpStart)
    (hChLe : chLen ≤ maxChLen) (hDegLe : ∀ vIdx, degFn vIdx ≤ maxOldDeg)
    (hCh_half : maxChLen < 2 ^ (w - 1)) (hDeg_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hNumA'_w : numA' < 2 ^ w) (hWIdx_half : wIdx < 2 ^ (w - 1))
    (hHpEnd : hpStart + ((List.finRange chLen).map fun i =>
      let v := chFn i
      (List.finRange (degFn v)).filterMap fun j =>
        let e := arcIdxFn v j
        if psFn e ≠ pdFn e then some (extIdxFn e) else none).flatten.length < 2 ^ w)
    (hV : wm dvV = wIdx) (hWH : wm dvWorkH = chLen) (hT8 : wm dvTmp8 = chPtr)
    (hWG : wm dvWorkG = oldVTbl) (hWF : wm dvWorkF = oldATbl) (hRK : wm dvRoundK = piPtr)
    (hS0 : wm dvS0Ptr = arcMapPtr) (hHdr : wm hdrReg = hdrPtr) (hHp : wm dvHeap = hpStart)
    {rem : ℕ} (hrem : buildMergeFilterSideCost maxChLen maxOldDeg w ≤ rem) :
    let segs : Fin chLen → List ℕ := fun i =>
      let v := chFn i
      (List.finRange (degFn v)).filterMap fun j =>
        let e := arcIdxFn v j
        if psFn e ≠ pdFn e then some (extIdxFn e) else none
    let filtFlat := ((List.finRange chLen).map fun i => segs i).flatten
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildMergeFilterSide hdrReg side) wm om rem =
        some (wm', om, rem') ∧
      rem - buildMergeFilterSideCost maxChLen maxOldDeg w ≤ rem' ∧
      wm' dvHeap = hpStart + filtFlat.length ∧
      wm' (hdrPtr + 2 * wIdx) = hpStart ∧
      wm' (hdrPtr + 2 * wIdx + 1) = filtFlat.length ∧
      (∀ q : Fin filtFlat.length, wm' (hpStart + q.val) = filtFlat[q.val]'q.isLt) ∧
      (∀ x, 32 ≤ x → x ∉ buildMergeFilterClobs →
        (x < hdrPtr + 2 * wIdx ∨ hdrPtr + 2 * wIdx + 2 ≤ x) →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro segs filtFlat
  have _ := hNumA'_w
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h5_w : 5 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hs_lt5 : side < 5 := lt_trans (mgSideLt2 hside) (by decide)
  have h3s_lt5 : 3 + side < 5 := mgSide3Lt5 hside
  have hs_w : side < 2 ^ w := lt_trans hs_lt5 h5_w
  have h3s_w : 3 + side < 2 ^ w := lt_trans h3s_lt5 h5_w
  have hhpS_w : hpStart < 2 ^ w := mgLtOfAddLt hHpEnd
  have hflat_len : filtFlat.length = finPrefixTake (fun i => (segs i).length) chLen :=
    list_flatten_finRange_len segs chLen le_rfl
  have hbud0 := mgRemInit (mgFilterSideSum hw hChLe) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, hv1, hf1⟩ :=
    mgAssignV R A u Dc hw1 h300 dvTmp7 dvHeap (by decide) om rem hwm hHp (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr1
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, hv2, hf2⟩ :=
    mgAssignC R A u Dc hw1 dvAcc1 0 om r1 hw1_lt (Nat.two_pow_pos w) (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvTmp7, dvAcc1] → w2 a = wm a := fun a ha hn =>
    (hf2 a ha (mgNeOfNotMem (by decide) hn)).trans (hf1 a ha (mgNeOfNotMem (by decide) hn))
  have h2_t7 : w2 dvTmp7 = hpStart := (hf2 _ (by decide) (by decide)).trans hv1
  have h2_hp : w2 dvHeap = hpStart := (hfr02 _ (by decide) (by decide)).trans hHp
  have h2_wh : w2 dvWorkH = chLen := (hfr02 _ (by decide) (by decide)).trans hWH
  let iBody := mSeqList
    [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
      hAssign dvAux0 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC side))),
      hAssign dvTmp6
        (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC (3 + side)))),
      hForRange dvJ dvJBnd (eC 0) (eV dvAux0) mgFilterJBody ]
  have hiBody_nso : iBody.NoStoreOut = true := by
    dsimp only [iBody, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
    exact hForRange_noStoreOut _ _ _ _ mgFilterJBody_nso
  let lenFn : Fin chLen → ℕ := fun i => (segs i).length
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun m wI =>
    m ≤ chLen ∧ wI dvIBnd = chLen ∧ wI dvI = chLen - m ∧
    wI dvHeap = hpStart + finPrefixTake lenFn (chLen - m) ∧
    wI dvAcc1 = finPrefixTake lenFn (chLen - m) ∧
    (∀ (iVal : ℕ) (hi : iVal < chLen - m),
      ∀ q : Fin (segs ⟨iVal, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩).length,
        wI (hpStart + finPrefixTake lenFn iVal + q.val) =
          (segs ⟨iVal, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩)[q.val]'q.isLt) ∧
    (∀ x, 32 ≤ x → x ∉ mgFilterIClobs → (x < hpStart ∨ wI dvHeap ≤ x) → wI x = w2 x)
  have hfrI : ∀ m wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvI m wA → InvI m wB := by
    intro m wA wB heq ⟨hm, hbi, hii, hhi, hai, hqi, hki⟩
    have hhp : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    exact ⟨hm, (heq _ (by decide)).symm.trans hbi, (heq _ (by decide)).symm.trans hii,
      hhp.trans hhi, (heq _ (by decide)).symm.trans hai,
      fun iVal hi q => (heq _ (mgGe32 (mgGeAdd2 h32_hp _ _))).symm.trans (hqi iVal hi q),
      fun x hx hn r1' => (heq x hx).symm.trans (hki x hx hn (hhp ▸ r1'))⟩
  have hinitI : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w2 dvI 0) dvIBnd chLen x) → InvI chLen wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_, ?_,
      fun _ hi => absurd hi (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h2_hp, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hv2, Nat.sub_self, finPrefixTake_zero]
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hloI : ∀ m wI, InvI m wI → wI dvIBnd = chLen ∧ wI dvI = chLen - m ∧
      (0 < m → wI dvI < chLen) := fun _ _ ⟨hm, hbi, hii, _⟩ =>
    ⟨hbi, hii, fun h0 => hii.symm ▸ mgSubLt h0 hm⟩
  have hstepI : ∀ m wI oI rI, 0 < m → InvI m wI → (∀ a, wI a < 2 ^ w) →
      buildMergeFilterICost maxOldDeg w - 174 ≤ rI → ∃ wI' oI' rI',
        evalMemStmt w R A u Dc iBody wI oI rI = some (wI', oI', rI') ∧
        rI - (buildMergeFilterICost maxOldDeg w - 174) ≤ rI' ∧
        wI' dvI = wI dvI ∧ wI' dvIBnd = wI dvIBnd ∧
        InvI (m - 1) (Function.update wI' dvI (wI dvI + 1)) := by
    intro m wI oI rI hm_pos ⟨hm_le, hbi, hii, hhi, hai, hqi, hki⟩ hwI hrI
    let i : Fin chLen := ⟨chLen - m, mgSubLt hm_pos hm_le⟩
    let vIdx := chFn i
    let deg := degFn vIdx
    let sidePtr := sidePtrFn vIdx
    let pref := finPrefixTake lenFn i.val
    let hpI := hpStart + pref
    have hsub1 : chLen - (m - 1) = i.val + 1 := mgSubPred hm_pos hm_le
    have hsuccI : finPrefixTake lenFn (i.val + 1) = pref + (segs i).length :=
      finPrefixTake_succ lenFn i.isLt
    have hsumI_le : pref + (segs i).length ≤ filtFlat.length := by
      rw [← hsuccI, hflat_len]; exact finPrefixTake_mono lenFn i.isLt
    have hS_le_I : hpStart ≤ hpI := Nat.le_add_right _ _
    have h32_hpI : 300 ≤ hpI := le_trans h32_hp hS_le_I
    have hlow : ∀ a, 32 ≤ a → a ∉ buildMergeFilterClobs → a < hpStart → wI a = wm a :=
      fun a ha hn hlt => (hki a ha (mgSubMem (by decide) hn) (Or.inl hlt)).trans
        (hfr02 a ha (mgSubMem (by decide) hn))
    have hlowH : ∀ a, 300 ≤ a → a < hpStart → wI a = wm a := fun a ha hlt =>
      hlow a (mgGe32 ha) (mgNotMem300 (by decide) ha) hlt
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeFilterClobs → wI s = wm s :=
      fun s hs hn => hlow s hs.1 hn (mgLt300 hs.2 h32_hp)
    have hposC : 0 < chLen := Nat.zero_lt_of_lt i.isLt
    have hchi_300 : 300 ≤ chPtr + i.val := mgGeAdd (h32_ch hposC) _
    have hchi_lt : chPtr + i.val < hpStart := mgAddLtOfLe (hChEnd hposC) i.isLt
    have hv_half : vIdx.val < 2 ^ (w - 1) := lt_trans vIdx.isLt hNumV_half
    obtain ⟨hdeg_v, hsp_v, hsp_bd, harc_v⟩ := hOldV vIdx
    have hovs_300 : 300 ≤ oldVTbl + 5 * vIdx.val + side := mgGeAdd2 h32_ov _ _
    have hovs_lt : oldVTbl + 5 * vIdx.val + side < hpStart := mgStrideLt vIdx.isLt hs_lt5 hOvEnd
    have hov3_300 : 300 ≤ oldVTbl + 5 * vIdx.val + (3 + side) := mgGeAdd2 h32_ov _ _
    have hov3_lt : oldVTbl + 5 * vIdx.val + (3 + side) < hpStart :=
      mgStrideLt vIdx.isLt h3s_lt5 hOvEnd
    have hbud := mgRemInit (mgFilterISum hw (hDegLe vIdx)) hrI
    obtain ⟨u1, ru1, eu1, hru1, hu1_lt, huv1, hf1u⟩ :=
      mgAssignLoadAddV R A u Dc hw1 h300 dvTmp5 dvTmp8 dvI (by decide) (by decide) oI rI hwI
        ((hreg _ (by decide) (by decide)).trans hT8) hii (mgGe32 hchi_300)
        (lt_trans hchi_lt hhpS_w) ((hlowH _ hchi_300 hchi_lt).trans (hCh i)) (mgHeadS hbud)
    have hbud := mgTailS hbud hru1
    have h1_wg : u1 dvWorkG = oldVTbl :=
      (hf1u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hWG)
    obtain ⟨u2, ru2, eu2, hru2, hu2_lt, huv2, hf2u⟩ :=
      mgAssignLoadAddMulC R A u Dc hw1 h300 dvAux0 dvWorkG 5 dvTmp5 side
        (by decide) (by decide) oI ru1 hu1_lt h1_wg huv1 h5_w hs_w hv_half
        (mgGe32 hovs_300) (lt_trans hovs_lt hhpS_w)
        ((mgFrHeap hf1u (by decide) hovs_300).trans ((hlowH _ hovs_300 hovs_lt).trans hdeg_v))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hru2
    have hsp_v' : wm (oldVTbl + 5 * vIdx.val + (3 + side)) = sidePtr := by
      rw [← Nat.add_assoc]; exact hsp_v
    obtain ⟨u3, ru3, eu3, hru3, hu3_lt, huv3, hf3u⟩ :=
      mgAssignLoadAddMulC R A u Dc hw1 h300 dvTmp6 dvWorkG 5 dvTmp5 (3 + side)
        (by decide) (by decide) oI ru2 hu2_lt ((hf2u _ (by decide) (by decide)).trans h1_wg)
        ((hf2u _ (by decide) (by decide)).trans huv1) h5_w h3s_w hv_half
        (mgGe32 hov3_300) (lt_trans hov3_lt hhpS_w)
        ((mgFrHeap hf2u (by decide) hov3_300).trans ((mgFrHeap hf1u (by decide) hov3_300).trans
          ((hlowH _ hov3_300 hov3_lt).trans hsp_v'))) (mgHeadS hbud)
    have hbud := mgTailS hbud hru3
    have hfr03u : ∀ a, 32 ≤ a → a ∉ [dvTmp5, dvAux0, dvTmp6] → u3 a = wI a := fun a ha hn =>
      (hf3u a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hf2u a ha (mgNeOfNotMem (by decide) hn)).trans
          (hf1u a ha (mgNeOfNotMem (by decide) hn)))
    have h3H : ∀ a, 300 ≤ a → a < hpStart → u3 a = wm a := fun a ha hlt =>
      (hfr03u a (mgGe32 ha) (mgNotMem300 (by decide) ha)).trans (hlowH a ha hlt)
    have hseg_eq : listFilterMapPrefix
        (fun j => psFn (arcIdxFn vIdx j) ≠ pdFn (arcIdxFn vIdx j))
        (fun j => extIdxFn (arcIdxFn vIdx j)) deg = segs i :=
      listFilterMapPrefix_full _ _
    have hHpI_end : hpI + (segs i).length < 2 ^ w := by
      dsimp only [hpI]; rw [Nat.add_assoc]
      exact lt_of_le_of_lt (Nat.add_le_add_left hsumI_le _) hHpEnd
    have hAccI_end : pref + (segs i).length < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_left _ hpStart) (by rwa [← Nat.add_assoc])
    obtain ⟨u4, ru4, eu4, hru4, u4_hp, u4_a1, u4_rows, u4_fr⟩ :=
      mgFilterJLoop R A u Dc hw oI ru3 hu3_lt deg numA sidePtr oldATbl piPtr arcMapPtr hpI pref
        (arcIdxFn vIdx) srcFn dstFn psFn pdFn extIdxFn
        (fun hp => let ⟨a, b⟩ := hsp_bd hp; ⟨a, le_trans b hS_le_I⟩)
        (fun j => let ⟨a, b⟩ := hsp_bd (Nat.zero_lt_of_lt j.isLt)
          (h3H _ (mgGeAdd a _) (mgStrideLt0 j.isLt (by decide) b)).trans (harc_v j))
        (fun e => let ha := h32_at (Nat.zero_lt_of_lt e.isLt)
          ⟨(h3H _ (mgGeAdd ha _) (mgStrideLt0 e.isLt (by decide) hAtEnd)).trans (hATbl e).1,
            (h3H _ (mgGeAdd2 ha _ 1) (mgStrideLt e.isLt (by decide) hAtEnd)).trans (hATbl e).2⟩)
        (fun e => let hp := h32_pi (Nat.zero_lt_of_lt e.isLt)
          ⟨(h3H _ (mgGeAdd hp _) (hPiEnd e).1).trans (hPi e).1,
            (h3H _ (mgGeAdd hp _) (hPiEnd e).2).trans (hPi e).2⟩)
        (fun e hne => (h3H _ (mgGeAdd (h32_am (Nat.zero_lt_of_lt e.isLt)) _)
          (mgAddLtOfLe hAmEnd e.isLt)).trans (hArcMap e hne).1)
        h32_at (le_trans hAtEnd hS_le_I) h32_pi
        (fun e => ⟨lt_of_lt_of_le (hPiEnd e).1 hS_le_I, lt_of_lt_of_le (hPiEnd e).2 hS_le_I⟩)
        h32_am (le_trans hAmEnd hS_le_I) h32_hpI
        (lt_of_le_of_lt (hDegLe vIdx) hDeg_half) hNumA_half
        (hseg_eq.symm ▸ hHpI_end) (hseg_eq.symm ▸ hAccI_end)
        ((hf3u _ (by decide) (by decide)).trans huv2) huv3
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hWF))
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hRK))
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hS0))
        ((hfr03u _ (by decide) (by decide)).trans hhi)
        ((hfr03u _ (by decide) (by decide)).trans hai) (mgHeadL hbud)
    rw [hseg_eq] at u4_hp u4_a1 u4_fr
    have hfr04u : ∀ x, 32 ≤ x → x ∉ mgFilterIBodyClobs →
        (x < hpI ∨ hpI + (segs i).length ≤ x) → u4 x = wI x := fun x hx hn hrg =>
      (u4_fr x hx (mgSubMem (by decide) hn) hrg).trans (hfr03u x hx (mgSubMem (by decide) hn))
    have h4_i : u4 dvI = wI dvI :=
      hfr04u _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) h32_hpI))
    have h4_b : u4 dvIBnd = wI dvIBnd :=
      hfr04u _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) h32_hpI))
    refine ⟨u4, oI, ru4, hMemStmt_seq_eq hw1 hwI eu1 (hMemStmt_seq_eq hw1 hu1_lt eu2
        (hMemStmt_seq_eq hw1 hu2_lt eu3 eu4)),
      mgTailL hbud hru4, h4_i, h4_b, mgSubPredLe hm_le, ?_, ?_, ?_, ?_,
      fun iVal hi q => ?_, fun x hx hn r1' => ?_⟩
    · rw [Function.update_of_ne (by decide), h4_b, hbi]
    · rw [Function.update_self, hii, hsub1]
    · rw [Function.update_of_ne (by decide), hsub1, hsuccI, u4_hp]; exact Nat.add_assoc _ _ _
    · rw [Function.update_of_ne (by decide), hsub1, hsuccI, u4_a1]
    · rw [mgUpdHi (by decide) (mgGeAdd2 h32_hp _ _)]
      have hi_lt : iVal < i.val + 1 := hsub1 ▸ hi
      by_cases hlt : iVal < i.val
      · have h2 := finPrefixTake_mono lenFn (show iVal + 1 ≤ i.val from hlt)
        rw [finPrefixTake_succ lenFn (lt_trans hlt i.isLt)] at h2
        have haddr_lt : hpStart + finPrefixTake lenFn iVal + q.val < hpI := by
          dsimp only [hpI, pref]; rw [Nat.add_assoc]
          exact Nat.add_lt_add_left (mgAddLtOfLe h2 q.isLt) hpStart
        exact (hfr04u _ (mgGe32 (mgGeAdd2 h32_hp _ _))
          (mgNotMem300 mgFilterIBody_lt300 (mgGeAdd2 h32_hp _ _)) (Or.inl haddr_lt)).trans
          (hqi iVal hlt q)
      · have heq : iVal = i.val := mgEqOfLtSucc hi_lt hlt
        subst heq
        have hq' : q.val < (listFilterMapPrefix
            (fun j => psFn (arcIdxFn vIdx j) ≠ pdFn (arcIdxFn vIdx j))
            (fun j => extIdxFn (arcIdxFn vIdx j)) deg).length := hseg_eq.symm ▸ q.isLt
        exact (u4_rows ⟨q.val, hq'⟩).trans (mgGetEq hseg_eq hq' q.isLt)
    · rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
      rw [Function.update_of_ne (by decide), u4_hp] at r1'
      exact (hfr04u x hx (mgSubMem (by decide) hn)
        (mgRgWiden hS_le_I le_rfl r1')).trans
        (hki x hx hn (hhi.symm ▸ mgRgWiden le_rfl (Nat.le_add_right _ _) r1'))
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvI dvIBnd dvWorkH (by decide) (by decide) (by decide)
      (by decide) (by decide) iBody hiBody_nso (buildMergeFilterICost maxOldDeg w)
      (mgFilterIGe174 maxOldDeg w) om r2 chLen hw2_lt h2_wh
      (mgHalfLt hw1 (lt_of_le_of_lt hChLe hCh_half)) InvI hfrI hinitI hloI hstepI
      (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr3
  rcases hI0 with ⟨_, _, _, w3_hp, w3_a1, w3_rows, w3_fr⟩
  rw [Nat.sub_zero, ← hflat_len] at w3_hp w3_a1
  have hfr03 : ∀ x, 32 ≤ x → x ∉ buildMergeFilterClobs →
      (x < hpStart ∨ hpStart + filtFlat.length ≤ x) → w3 x = wm x := fun x hx hn hrg =>
    (w3_fr x hx (mgSubMem (by decide) hn) (w3_hp.symm ▸ hrg)).trans
      (hfr02 x hx (mgSubMem (by decide) hn))
  have h3_hdr : w3 hdrReg = hdrPtr :=
    (hfr03 hdrReg h32_hdr.1 (fun h => hne_hdr (List.mem_append_left _ h))
      (Or.inl (mgLt300 h32_hdr.2 h32_hp))).trans hHdr
  have h3_v : w3 dvV = wIdx :=
    (hfr03 _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) h32_hp))).trans hV
  have h3_t7 : w3 dvTmp7 = hpStart :=
    (w3_fr _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) h32_hp))).trans h2_t7
  have hhd1_w : hdrPtr + 2 * wIdx + 1 < 2 ^ w :=
    lt_trans (mgAddLtOfLe hHdEnd (by decide)) hhpS_w
  obtain ⟨w4, r4, ev4, hr4, hw4_0, hw4_1, hf4⟩ :=
    mgStorePairAddMulVV R A u Dc hw2 h300 hdrReg 2 dvV dvTmp7 dvAcc1
      h32_hdr (by decide) (by decide) (by decide) om r3 hw3_lt h32_hd h2_w hWIdx_half hhd1_w
      h3_hdr h3_v h3_t7 w3_a1 (mgHeadL hbud0)
  have h4_hp : w4 dvHeap = hpStart + filtFlat.length :=
    (mgFrRegRg hf4 (mgGeAdd h32_hd _) (by decide)).trans w3_hp
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2
      (hMemStmt_seq_eq hw1 hw2_lt ev3 ev4)),
    mgTailL hbud0 hr4, h4_hp, hw4_0, hw4_1, fun q => ?_, fun x hx hn r1' r2' => ?_⟩
  · have hq_lt : q.val < finPrefixTake lenFn chLen := hflat_len ▸ q.isLt
    obtain ⟨i0, m0, hm0, hq_eq⟩ := fin_finPrefixTake_decomp lenFn ⟨q.val, hq_lt⟩
    dsimp only at hq_eq
    have hflat_get : filtFlat[q.val]'q.isLt = (segs i0)[m0]'hm0 :=
      list_flatten_finRange_getElem segs chLen le_rfl q.val hq_lt i0.val i0.isLt m0 hm0 hq_eq
    have haddr : hpStart + q.val = hpStart + finPrefixTake lenFn i0.val + m0 := by
      rw [hq_eq, Nat.add_assoc]
    rw [hf4 _ (mgGe32 (mgGeAdd h32_hp _)) (Or.inr (mgGeAdd hHdEnd _)), haddr,
      w3_rows i0.val (by rw [Nat.sub_zero]; exact i0.isLt) ⟨m0, hm0⟩, hflat_get]
  · rw [h4_hp] at r2'
    exact (hf4 x hx r1').trans (hfr03 x hx hn r2')

private def mgIntJBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp6) (eMul (eC 2) (eV dvJ)))),
      hAssign dvTmp2 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp2)))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp2) (eC 1))))),
      hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) (mSeqList
        [ hStore (eAdd (eV dvS0Ptr) (eV dvTmp1)) (eV dvAcc1),
          hAssign dvAcc1 (eAdd (eV dvAcc1) (eLoad (eAdd (eV dvTmp2) (eC 2)))) ]) .nop ]

private lemma mgIntJBody_nso : mgIntJBody.NoStoreOut = true := by
  dsimp only [mgIntJBody, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
  refine hIfZero_noStoreOut _ ?_ rfl
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hStore_noStoreOut, hAssign_noStoreOut, and_self]

private def mgIntJBodyClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1]
private def mgIntJClobs : List ℕ := dvJ :: dvJBnd :: mgIntJBodyClobs
private def mgIntIBodyClobs : List ℕ := [dvTmp5, dvAux0, dvTmp6] ++ mgIntJClobs
private def mgIntIClobs : List ℕ := dvI :: dvIBnd :: mgIntIBodyClobs
private lemma mgIntJBody_lt300 : ∀ x ∈ mgIntJBodyClobs, x < 300 := by decide
private lemma mgIntJ_lt300 : ∀ x ∈ mgIntJClobs, x < 300 := by decide
private lemma mgIntIBody_lt300 : ∀ x ∈ mgIntIBodyClobs, x < 300 := by decide
private lemma mgIntClobs_lt300 : ∀ x ∈ buildMergeIntClobs, x < 300 := by decide

private lemma mgIntJSum {w : ℕ} (hw : 9 ≤ w) :
    (132 * w + 846) + (246 + (144 + 204)) ≤ buildMergeIntJCost w - 174 := by
  dsimp only [buildMergeIntJCost]; omega

private lemma mgIntISum {w deg maxOldDeg : ℕ} (hw : 9 ≤ w) (hd : deg ≤ maxOldDeg) :
    144 + ((66 * w + 234) + ((66 * w + 294) + (126 + deg * buildMergeIntJCost w))) ≤
      buildMergeIntICost maxOldDeg w - 174 := by
  have hm := Nat.mul_le_mul_right (buildMergeIntJCost w) hd
  dsimp only [buildMergeIntICost]; omega

private lemma mgIntSum {w chLen maxChLen maxOldDeg : ℕ} (hc : chLen ≤ maxChLen) :
    42 + ((126 + chLen * buildMergeIntICost maxOldDeg w) + 144) ≤
      buildMergeIntCost maxChLen maxOldDeg w := by
  have hm := Nat.mul_le_mul_right (buildMergeIntICost maxOldDeg w) hc
  dsimp only [buildMergeIntCost]; omega

private lemma mgIntJLoop {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    {u3 : ℕ → ℕ} (oI : ℕ → ℕ) (ru3 : ℕ) (hu3 : ∀ a, u3 a < 2 ^ w)
    (deg numA outPtr oldATbl piPtr arcMapPtr accI : ℕ)
    (arcFn : Fin deg → Fin numA) (srcFn dstFn widFn psFn pdFn : Fin numA → ℕ)
    (hsp_bd : 0 < deg → 300 ≤ outPtr ∧ outPtr + 2 * deg ≤ arcMapPtr)
    (harc : ∀ j : Fin deg, u3 (outPtr + 2 * j.val) = (arcFn j).val)
    (hATbl : ∀ e : Fin numA, u3 (oldATbl + 3 * e.val) = srcFn e ∧
      u3 (oldATbl + 3 * e.val + 1) = dstFn e ∧ u3 (oldATbl + 3 * e.val + 2) = widFn e)
    (hPi : ∀ e : Fin numA, u3 (piPtr + srcFn e) = psFn e ∧ u3 (piPtr + dstFn e) = pdFn e)
    (hInj : ∀ j1 j2 : Fin deg, psFn (arcFn j1) = pdFn (arcFn j1) →
      arcFn j1 = arcFn j2 → j1.val = j2.val)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ arcMapPtr)
    (h32_pi : 0 < numA → 300 ≤ piPtr)
    (hPiEnd : ∀ e : Fin numA, piPtr + srcFn e < arcMapPtr ∧ piPtr + dstFn e < arcMapPtr)
    (h32_am : 300 ≤ arcMapPtr) (hAm_w : arcMapPtr + numA < 2 ^ w)
    (hdeg_half : deg < 2 ^ (w - 1)) (hnumA_half : numA < 2 ^ (w - 1))
    (hAccEnd : accI + ∑ j : Fin deg,
      (if psFn (arcFn j) = pdFn (arcFn j) then widFn (arcFn j) else 0) < 2 ^ w)
    (hA0 : u3 dvAux0 = deg) (hT6 : u3 dvTmp6 = outPtr) (hWF : u3 dvWorkF = oldATbl)
    (hRK : u3 dvRoundK = piPtr) (hS0 : u3 dvS0Ptr = arcMapPtr) (hA1 : u3 dvAcc1 = accI)
    (hrem : 126 + deg * buildMergeIntJCost w ≤ ru3) :
    let cw : Fin deg → ℕ := fun j =>
      if psFn (arcFn j) = pdFn (arcFn j) then widFn (arcFn j) else 0
    ∃ u4 ru4,
      evalMemStmt w R A u Dc (hForRange dvJ dvJBnd (eC 0) (eV dvAux0) mgIntJBody)
        u3 oI ru3 = some (u4, oI, ru4) ∧
      ru3 - (126 + deg * buildMergeIntJCost w) ≤ ru4 ∧
      u4 dvAcc1 = accI + ∑ j : Fin deg, cw j ∧
      (∀ j' : Fin deg, psFn (arcFn j') = pdFn (arcFn j') →
        u4 (arcMapPtr + (arcFn j').val) = accI + finPrefixTake cw j'.val) ∧
      (∀ x, 32 ≤ x → x ∉ mgIntJClobs →
        (∀ j' : Fin deg, psFn (arcFn j') = pdFn (arcFn j') →
          x ≠ arcMapPtr + (arcFn j').val) → u4 x = u3 x) := by
  intro cw
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have ham_w : arcMapPtr < 2 ^ w := mgLtOfAddLt hAm_w
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun q wJ =>
    q ≤ deg ∧ wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
    wJ dvAcc1 = accI + finPrefixTake cw (deg - q) ∧
    (∀ j' : Fin deg, j'.val < deg - q → psFn (arcFn j') = pdFn (arcFn j') →
      wJ (arcMapPtr + (arcFn j').val) = accI + finPrefixTake cw j'.val) ∧
    (∀ x, 32 ≤ x → x ∉ mgIntJClobs →
      (∀ j' : Fin deg, j'.val < deg - q → psFn (arcFn j') = pdFn (arcFn j') →
        x ≠ arcMapPtr + (arcFn j').val) → wJ x = u3 x)
  have hfrJ : ∀ q wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvJ q wA → InvJ q wB := by
    intro q wA wB heq ⟨hq, hbj, hjj, haj, hrj, hkj⟩
    exact ⟨hq, (heq _ (by decide)).symm.trans hbj, (heq _ (by decide)).symm.trans hjj,
      (heq _ (by decide)).symm.trans haj,
      fun j' hj' hp => (heq _ (mgGe32 (mgGeAdd h32_am _))).symm.trans (hrj j' hj' hp),
      fun x hx hn hne => (heq x hx).symm.trans (hkj x hx hn hne)⟩
  have hinitJ : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update u3 dvJ 0) dvJBnd deg x) → InvJ deg wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_,
      fun _ hj => absurd hj (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hA1, Nat.sub_self, finPrefixTake_zero, Nat.add_zero]
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hloJ : ∀ q wJ, InvJ q wJ → wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
      (0 < q → wJ dvJ < deg) := fun _ _ ⟨hq, hbj, hjj, _⟩ =>
    ⟨hbj, hjj, fun h0 => hjj.symm ▸ mgSubLt h0 hq⟩
  have hstepJ : ∀ q wJ oJ rJ, 0 < q → InvJ q wJ → (∀ a, wJ a < 2 ^ w) →
      buildMergeIntJCost w - 174 ≤ rJ → ∃ wJ' oJ' rJ',
        evalMemStmt w R A u Dc mgIntJBody wJ oJ rJ = some (wJ', oJ', rJ') ∧
        rJ - (buildMergeIntJCost w - 174) ≤ rJ' ∧
        wJ' dvJ = wJ dvJ ∧ wJ' dvJBnd = wJ dvJBnd ∧
        InvJ (q - 1) (Function.update wJ' dvJ (wJ dvJ + 1)) := by
    intro q wJ oJ rJ hq_pos ⟨hq_le, hbj, hjj, haj, hrj, hkj⟩ hwJ hrJ
    let j : Fin deg := ⟨deg - q, mgSubLt hq_pos hq_le⟩
    let e := arcFn j
    have hsub1 : deg - (q - 1) = j.val + 1 := mgSubPred hq_pos hq_le
    have hsuccJ : finPrefixTake cw (j.val + 1) = finPrefixTake cw j.val + cw j :=
      finPrefixTake_succ cw j.isLt
    obtain ⟨hsp300, hspEnd⟩ := hsp_bd (Nat.zero_lt_of_lt j.isLt)
    have hposA : 0 < numA := Nat.zero_lt_of_lt e.isLt
    have hat300 := h32_at hposA
    have hpi300 := h32_pi hposA
    have hlowH : ∀ a, 300 ≤ a → a < arcMapPtr → wJ a = u3 a := fun a ha hlt =>
      hkj a (mgGe32 ha) (mgNotMem300 mgIntJ_lt300 ha)
        (fun _ _ _ => Nat.ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ mgIntJClobs → wJ s = u3 s := fun s hs hn =>
      hkj s hs.1 hn (fun _ _ _ => mgNe300 hs.2 (mgGeAdd h32_am _))
    have hsp_lt : outPtr + 2 * j.val < arcMapPtr := mgStrideLt0 j.isLt (by decide) hspEnd
    have hat0_lt : oldATbl + 3 * e.val < arcMapPtr := mgStrideLt0 e.isLt (by decide) hAtEnd
    have hat1_lt : oldATbl + 3 * e.val + 1 < arcMapPtr := mgStrideLt e.isLt (by decide) hAtEnd
    have hat2_lt : oldATbl + 3 * e.val + 2 < arcMapPtr := mgStrideLt e.isLt (by decide) hAtEnd
    obtain ⟨hps_lt, hpd_lt⟩ := hPiEnd e
    let sThen := mSeqList
      [ hStore (eAdd (eV dvS0Ptr) (eV dvTmp1)) (eV dvAcc1),
        hAssign dvAcc1 (eAdd (eV dvAcc1) (eLoad (eAdd (eV dvTmp2) (eC 2)))) ]
    have hbud := mgRemInit (mgIntJSum hw) hrJ
    obtain ⟨y4, ry4, hry4, hy4_lt, hy4_1, hy4_2, hy4_3, hy4_4, hfr04, hmk⟩ :=
      mgLoadArc4 R A u Dc hw1 h300 (hIfZero (hMergeNeqExpr dvTmp3 dvTmp4) sThen .nop)
        oJ rJ hwJ
        ((hreg _ (by decide) (by decide)).trans hT6) hjj
        ((hreg _ (by decide) (by decide)).trans hWF)
        ((hreg _ (by decide) (by decide)).trans hRK)
        (lt_trans j.isLt hdeg_half) (lt_trans e.isLt hnumA_half)
        hsp300 (lt_trans hsp_lt ham_w) hat300 (lt_trans hat1_lt ham_w)
        hpi300 (lt_trans hps_lt ham_w) (lt_trans hpd_lt ham_w)
        ((hlowH _ (mgGeAdd hsp300 _) hsp_lt).trans (harc j))
        ((hlowH _ (mgGeAdd hat300 _) hat0_lt).trans (hATbl e).1)
        ((hlowH _ (mgGeAdd2 hat300 _ 1) hat1_lt).trans (hATbl e).2.1)
        ((hlowH _ (mgGeAdd hpi300 _) hps_lt).trans (hPi e).1)
        ((hlowH _ (mgGeAdd hpi300 _) hpd_lt).trans (hPi e).2) (mgHeadS hbud)
    have hbud := mgTailS hbud hry4
    obtain ⟨y5, ry5, hev_if, hry5, hy5_lt, hf45⟩ :=
      mgIfNeq R A u Dc hw2 h300 dvTmp3 dvTmp4 (by decide) (by decide) sThen .nop oJ ry4
        hy4_lt hy4_3 hy4_4 (mgHeadS hbud)
    have hbud := mgTailS hbud hry5
    have hfr05 : ∀ a, 32 ≤ a → a ∉ mgTmp14 → y5 a = wJ a := fun a ha hn =>
      (hf45 a ha).trans (hfr04 a ha hn)
    by_cases hpeq : psFn e = pdFn e
    · rw [if_pos hpeq] at hev_if
      have hcw : cw j = widFn e := if_pos hpeq
      have hame_300 : 300 ≤ arcMapPtr + e.val := mgGeAdd h32_am _
      have hame_w : arcMapPtr + e.val < 2 ^ w :=
        lt_trans (Nat.add_lt_add_left e.isLt _) hAm_w
      have hat2_300 : 300 ≤ oldATbl + 3 * e.val + 2 := mgGeAdd2 hat300 _ 2
      have hacc_nxt : accI + finPrefixTake cw j.val + widFn e < 2 ^ w := by
        rw [← hcw, Nat.add_assoc]
        exact lt_of_le_of_lt (Nat.add_le_add_left (finPrefixTake_add_le cw j) _) hAccEnd
      have h5_s0 : y5 dvS0Ptr = arcMapPtr :=
        (hfr05 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hS0)
      have h5_t1 : y5 dvTmp1 = e.val := (hf45 _ (by decide)).trans hy4_1
      have h5_t2 : y5 dvTmp2 = oldATbl + 3 * e.val := (hf45 _ (by decide)).trans hy4_2
      have h5_a1 : y5 dvAcc1 = accI + finPrefixTake cw j.val :=
        (hfr05 _ (by decide) (by decide)).trans haj
      have h5_wid : y5 (oldATbl + 3 * e.val + 2) = widFn e :=
        (hfr05 _ (mgGe32 hat2_300) (mgNotMem300 mgTmp14_lt300 hat2_300)).trans
          ((hlowH _ hat2_300 hat2_lt).trans (hATbl e).2.2)
      obtain ⟨z1, rz1, ez1, hrz1, hz1_lt, hzv1, hfz1⟩ :=
        mgStoreAddVV R A u Dc hw1 h300 dvS0Ptr dvTmp1 dvAcc1
          (by decide) (by decide) (by decide) oJ ry5 hy5_lt h5_s0 h5_t1 hame_w h5_a1
          (mgHeadS hbud)
      have hbud := mgTailS hbud hrz1
      have h1_wid : z1 (oldATbl + 3 * e.val + 2) = widFn e :=
        (hfz1 _ (mgGe32 hat2_300)
          (Nat.ne_of_lt (lt_of_lt_of_le hat2_lt (Nat.le_add_right _ _)))).trans h5_wid
      obtain ⟨z2, rz2, ez2, hrz2, _, hzv2, hfz2⟩ :=
        mgAssignAddLoadAddC R A u Dc hw1 h300 dvAcc1 dvAcc1 dvTmp2 2
          (by decide) (by decide) oJ rz1 hz1_lt
          ((mgFrReg hfz1 hame_300 (by decide)).trans h5_a1)
          ((mgFrReg hfz1 hame_300 (by decide)).trans h5_t2)
          h2_w (mgGe32 hat2_300) (lt_trans hat2_lt ham_w) h1_wid hacc_nxt (mgHeadL hbud)
      have ev_then : evalMemStmt w R A u Dc sThen y5 oJ ry5 = some (z2, oJ, rz2) :=
        hMemStmt_seq_eq hw1 hy5_lt ez1 ez2
      have hfr02z : ∀ a, 32 ≤ a → a ∉ mgIntJBodyClobs → a ≠ arcMapPtr + e.val → z2 a = wJ a :=
        fun a ha hn hne => (hfz2 a ha (mgNeOfNotMem (by decide) hn)).trans
          ((hfz1 a ha hne).trans (hfr05 a ha (mgSubMem (by decide) hn)))
      have h2_j : z2 dvJ = wJ dvJ :=
        hfr02z _ (by decide) (by decide) (mgNe300 (by decide) hame_300)
      have h2_jb : z2 dvJBnd = wJ dvJBnd :=
        hfr02z _ (by decide) (by decide) (mgNe300 (by decide) hame_300)
      refine ⟨z2, oJ, rz2, hmk z2 rz2 (hev_if.trans ev_then), mgTailL hbud hrz2,
        h2_j, h2_jb, mgSubPredLe hq_le, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), h2_jb, hbj]
      · rw [Function.update_self, hjj, hsub1]
      · rw [Function.update_of_ne (by decide), hsub1, hsuccJ, hcw, hzv2, Nat.add_assoc]
      · intro j' hj' hp'
        rw [mgUpdHi (by decide) (mgGeAdd h32_am _)]
        have hj'_lt : j'.val < j.val + 1 := hsub1 ▸ hj'
        by_cases hlt : j'.val < j.val
        · have hne_e : arcMapPtr + (arcFn j').val ≠ arcMapPtr + e.val := fun heq =>
            Nat.ne_of_lt hlt (hInj j' j hp' (Fin.ext (Nat.add_left_cancel heq)))
          exact (hfr02z _ (mgGe32 (mgGeAdd h32_am _))
            (mgNotMem300 mgIntJBody_lt300 (mgGeAdd h32_am _)) hne_e).trans (hrj j' hlt hp')
        · have heqj : j' = j := Fin.ext (mgEqOfLtSucc hj'_lt hlt)
          subst heqj
          exact (mgFrHeap hfz2 (by decide) hame_300).trans hzv1
      · intro x hx hn hne
        rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        have hne_e : x ≠ arcMapPtr + e.val :=
          hne j (hsub1.symm ▸ Nat.lt_succ_self j.val) hpeq
        exact (hfr02z x hx (mgSubMem (by decide) hn) hne_e).trans
          (hkj x hx hn fun j' hj' hp' => hne j' (hsub1.symm ▸ Nat.lt_succ_of_lt hj') hp')
    · rw [if_neg hpeq, evalMemStmt] at hev_if
      have hcw : cw j = 0 := if_neg hpeq
      refine ⟨y5, oJ, ry5, hmk y5 ry5 hev_if, mgDropL hbud,
        hfr05 _ (by decide) (by decide), hfr05 _ (by decide) (by decide),
        mgSubPredLe hq_le, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by decide), hfr05 _ (by decide) (by decide), hbj]
      · rw [Function.update_self, hjj, hsub1]
      · rw [Function.update_of_ne (by decide), hsub1, hsuccJ, hcw, Nat.add_zero,
          hfr05 _ (by decide) (by decide), haj]
      · intro j' hj' hp'
        rw [mgUpdHi (by decide) (mgGeAdd h32_am _)]
        have hj'_lt : j'.val < j.val + 1 := hsub1 ▸ hj'
        have hlt : j'.val < j.val := by
          by_cases h : j'.val < j.val
          · exact h
          · have heqj : j' = j := Fin.ext (mgEqOfLtSucc hj'_lt h)
            subst heqj; exact absurd hp' hpeq
        exact (hfr05 _ (mgGe32 (mgGeAdd h32_am _))
          (mgNotMem300 mgTmp14_lt300 (mgGeAdd h32_am _))).trans (hrj j' hlt hp')
      · intro x hx hn hne
        rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
        exact (hfr05 x hx (mgSubMem (by decide) hn)).trans
          (hkj x hx hn fun j' hj' hp' => hne j' (hsub1.symm ▸ Nat.lt_succ_of_lt hj') hp')
  obtain ⟨u4, ru4, eu4, hru4, _, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvJ dvJBnd dvAux0 (by decide) (by decide) (by decide)
      (by decide) (by decide) mgIntJBody mgIntJBody_nso (buildMergeIntJCost w)
      (mgIntJGe174 w) oI ru3 deg hu3 hA0
      (mgHalfLt hw1 hdeg_half) InvJ hfrJ hinitJ hloJ hstepJ hrem
  rcases hI0 with ⟨_, _, _, u4_a1, u4_rows, u4_fr⟩
  rw [Nat.sub_zero, finPrefixTake_full] at u4_a1
  exact ⟨u4, ru4, eu4, hru4, u4_a1,
    fun j' hp => u4_rows j' (by rw [Nat.sub_zero]; exact j'.isLt) hp,
    fun x hx hn hne => u4_fr x hx hn (fun j' _ hp => hne j' hp)⟩

lemma evalMemStmt_hBuildMergeInt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (tauPtr chPtr oldVTbl oldATbl piPtr arcMapPtr wIdx chLen numV numA
      maxChLen maxOldDeg : ℕ)
    (chFn : Fin chLen → Fin numV) (degFn : Fin numV → ℕ) (outPtrFn : Fin numV → ℕ)
    (arcIdxFn : ∀ vIdx : Fin numV, Fin (degFn vIdx) → Fin numA)
    (srcFn dstFn widFn psFn pdFn : Fin numA → ℕ)
    (hCh : ∀ i : Fin chLen, wm (chPtr + i.val) = (chFn i).val)
    (hOldV : ∀ vIdx : Fin numV,
      wm (oldVTbl + 5 * vIdx.val) = degFn vIdx ∧
      wm (oldVTbl + 5 * vIdx.val + 3) = outPtrFn vIdx ∧
      (0 < degFn vIdx → 300 ≤ outPtrFn vIdx ∧ outPtrFn vIdx + 2 * degFn vIdx ≤ arcMapPtr) ∧
      ∀ j : Fin (degFn vIdx), wm (outPtrFn vIdx + 2 * j.val) = (arcIdxFn vIdx j).val)
    (hATbl : ∀ e : Fin numA, wm (oldATbl + 3 * e.val) = srcFn e ∧
      wm (oldATbl + 3 * e.val + 1) = dstFn e ∧ wm (oldATbl + 3 * e.val + 2) = widFn e)
    (hPi : ∀ e : Fin numA, wm (piPtr + srcFn e) = psFn e ∧ wm (piPtr + dstFn e) = pdFn e)
    (hArcDisj : ∀ (i₁ i₂ : Fin chLen) (j₁ : Fin (degFn (chFn i₁)))
      (j₂ : Fin (degFn (chFn i₂))),
      psFn (arcIdxFn (chFn i₁) j₁) = pdFn (arcIdxFn (chFn i₁) j₁) →
      arcIdxFn (chFn i₁) j₁ = arcIdxFn (chFn i₂) j₂ → i₁.val = i₂.val ∧ j₁.val = j₂.val)
    (h32_ch : 0 < chLen → 300 ≤ chPtr) (hChEnd : 0 < chLen → chPtr + chLen ≤ arcMapPtr)
    (h32_ov : 300 ≤ oldVTbl) (hOvEnd : oldVTbl + 5 * numV ≤ arcMapPtr)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ arcMapPtr)
    (h32_pi : 0 < numA → 300 ≤ piPtr)
    (hPiEnd : ∀ e : Fin numA, piPtr + srcFn e < arcMapPtr ∧ piPtr + dstFn e < arcMapPtr)
    (h32_am : 300 ≤ arcMapPtr) (hAmEnd : arcMapPtr + numA ≤ tauPtr)
    (hTauEnd : tauPtr + wIdx < 2 ^ w)
    (hChLe : chLen ≤ maxChLen) (hDegLe : ∀ vIdx, degFn vIdx ≤ maxOldDeg)
    (hCh_half : maxChLen < 2 ^ (w - 1)) (hDeg_half : maxOldDeg < 2 ^ (w - 1))
    (hNumV_half : numV < 2 ^ (w - 1)) (hNumA_half : numA < 2 ^ (w - 1))
    (hWIdx_w : wIdx < 2 ^ w)
    (hTau_w : (∑ i : Fin chLen, ∑ j : Fin (degFn (chFn i)),
      if psFn (arcIdxFn (chFn i) j) = pdFn (arcIdxFn (chFn i) j)
      then widFn (arcIdxFn (chFn i) j) else 0) < 2 ^ w)
    (hV : wm dvV = wIdx) (hWH : wm dvWorkH = chLen) (hT8 : wm dvTmp8 = chPtr)
    (hWG : wm dvWorkG = oldVTbl) (hWF : wm dvWorkF = oldATbl) (hRK : wm dvRoundK = piPtr)
    (hS0 : wm dvS0Ptr = arcMapPtr) (hS4 : wm dvS4Ptr = tauPtr)
    {rem : ℕ} (hrem : buildMergeIntCost maxChLen maxOldDeg w ≤ rem) :
    let cellWid : ∀ i : Fin chLen, Fin (degFn (chFn i)) → ℕ := fun i j =>
      if psFn (arcIdxFn (chFn i) j) = pdFn (arcIdxFn (chFn i) j)
      then widFn (arcIdxFn (chFn i) j) else 0
    let vertSum : Fin chLen → ℕ := fun i => ∑ j : Fin (degFn (chFn i)), cellWid i j
    ∃ wm' rem',
      evalMemStmt w R A u Dc hBuildMergeInt wm om rem = some (wm', om, rem') ∧
      rem - buildMergeIntCost maxChLen maxOldDeg w ≤ rem' ∧
      wm' (tauPtr + wIdx) = ∑ i : Fin chLen, vertSum i ∧
      (∀ (i : Fin chLen) (j : Fin (degFn (chFn i))),
        psFn (arcIdxFn (chFn i) j) = pdFn (arcIdxFn (chFn i) j) →
        wm' (arcMapPtr + (arcIdxFn (chFn i) j).val) =
          finPrefixTake vertSum i.val + finPrefixTake (cellWid i) j.val) ∧
      (∀ x, 32 ≤ x → x ∉ buildMergeIntClobs → x ≠ tauPtr + wIdx →
        (∀ (i : Fin chLen) (j : Fin (degFn (chFn i))),
          psFn (arcIdxFn (chFn i) j) = pdFn (arcIdxFn (chFn i) j) →
          x ≠ arcMapPtr + (arcIdxFn (chFn i) j).val) →
        wm' x = wm x) := by
  intro cellWid vertSum
  have _ := hWIdx_w
  obtain ⟨hw1, _, h300⟩ := mgW9 hw
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h5_w : 5 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hAm_w : arcMapPtr + numA < 2 ^ w :=
    lt_of_le_of_lt hAmEnd (mgLtOfAddLt hTauEnd)
  have ham_w : arcMapPtr < 2 ^ w := mgLtOfAddLt hAm_w
  have hbud0 := mgRemInit (mgIntSum (w := w) (maxOldDeg := maxOldDeg) hChLe) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, hv1, hf1⟩ :=
    mgAssignC R A u Dc hw1 dvAcc1 0 om rem hwm (Nat.two_pow_pos w) (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr1
  have h1_wh : w1 dvWorkH = chLen := (hf1 _ (by decide) (by decide)).trans hWH
  let iBody := mSeqList
    [ hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eV dvI))),
      hAssign dvAux0 (eLoad (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5)))),
      hAssign dvTmp6 (eLoad (eAdd (eAdd (eV dvWorkG) (eMul (eC 5) (eV dvTmp5))) (eC 3))),
      hForRange dvJ dvJBnd (eC 0) (eV dvAux0) mgIntJBody ]
  have hiBody_nso : iBody.NoStoreOut = true := by
    dsimp only [iBody, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, true_and]
    exact hForRange_noStoreOut _ _ _ _ mgIntJBody_nso
  let InvI : ℕ → (ℕ → ℕ) → Prop := fun m wI =>
    m ≤ chLen ∧ wI dvIBnd = chLen ∧ wI dvI = chLen - m ∧
    wI dvAcc1 = finPrefixTake vertSum (chLen - m) ∧
    (∀ (i' : Fin chLen), i'.val < chLen - m →
      ∀ j' : Fin (degFn (chFn i')),
        psFn (arcIdxFn (chFn i') j') = pdFn (arcIdxFn (chFn i') j') →
        wI (arcMapPtr + (arcIdxFn (chFn i') j').val) =
          finPrefixTake vertSum i'.val + finPrefixTake (cellWid i') j'.val) ∧
    (∀ x, 32 ≤ x → x ∉ mgIntIClobs →
      (∀ (i' : Fin chLen), i'.val < chLen - m →
        ∀ j' : Fin (degFn (chFn i')),
          psFn (arcIdxFn (chFn i') j') = pdFn (arcIdxFn (chFn i') j') →
          x ≠ arcMapPtr + (arcIdxFn (chFn i') j').val) →
      wI x = w1 x)
  have hfrI : ∀ m wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvI m wA → InvI m wB := by
    intro m wA wB heq ⟨hm, hbi, hii, hai, hqi, hki⟩
    exact ⟨hm, (heq _ (by decide)).symm.trans hbi, (heq _ (by decide)).symm.trans hii,
      (heq _ (by decide)).symm.trans hai,
      fun i' hi' j' hp => (heq _ (mgGe32 (mgGeAdd h32_am _))).symm.trans (hqi i' hi' j' hp),
      fun x hx hn hne => (heq x hx).symm.trans (hki x hx hn hne)⟩
  have hinitI : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w1 dvI 0) dvIBnd chLen x) → InvI chLen wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_,
      fun _ hi => absurd hi (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hv1, Nat.sub_self, finPrefixTake_zero]
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hloI : ∀ m wI, InvI m wI → wI dvIBnd = chLen ∧ wI dvI = chLen - m ∧
      (0 < m → wI dvI < chLen) := fun _ _ ⟨hm, hbi, hii, _⟩ =>
    ⟨hbi, hii, fun h0 => hii.symm ▸ mgSubLt h0 hm⟩
  have hstepI : ∀ m wI oI rI, 0 < m → InvI m wI → (∀ a, wI a < 2 ^ w) →
      buildMergeIntICost maxOldDeg w - 174 ≤ rI → ∃ wI' oI' rI',
        evalMemStmt w R A u Dc iBody wI oI rI = some (wI', oI', rI') ∧
        rI - (buildMergeIntICost maxOldDeg w - 174) ≤ rI' ∧
        wI' dvI = wI dvI ∧ wI' dvIBnd = wI dvIBnd ∧
        InvI (m - 1) (Function.update wI' dvI (wI dvI + 1)) := by
    intro m wI oI rI hm_pos ⟨hm_le, hbi, hii, hai, hqi, hki⟩ hwI hrI
    let i : Fin chLen := ⟨chLen - m, mgSubLt hm_pos hm_le⟩
    let vIdx := chFn i
    let deg := degFn vIdx
    let outPtr := outPtrFn vIdx
    let accI := finPrefixTake vertSum i.val
    have hsub1 : chLen - (m - 1) = i.val + 1 := mgSubPred hm_pos hm_le
    have hsuccI : finPrefixTake vertSum (i.val + 1) = accI + vertSum i :=
      finPrefixTake_succ vertSum i.isLt
    have hlow : ∀ a, 32 ≤ a → a ∉ buildMergeIntClobs → a < arcMapPtr → wI a = wm a :=
      fun a ha hn hlt => (hki a ha (mgSubMem (by decide) hn)
        (fun _ _ _ _ => Nat.ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans
        (hf1 a ha (mgNeOfNotMem (by decide) hn))
    have hlowH : ∀ a, 300 ≤ a → a < arcMapPtr → wI a = wm a := fun a ha hlt =>
      hlow a (mgGe32 ha) (mgNotMem300 mgIntClobs_lt300 ha) hlt
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeIntClobs → wI s = wm s :=
      fun s hs hn => hlow s hs.1 hn (mgLt300 hs.2 h32_am)
    have hposC : 0 < chLen := Nat.zero_lt_of_lt i.isLt
    have hchi_300 : 300 ≤ chPtr + i.val := mgGeAdd (h32_ch hposC) _
    have hchi_lt : chPtr + i.val < arcMapPtr := mgAddLtOfLe (hChEnd hposC) i.isLt
    have hv_half : vIdx.val < 2 ^ (w - 1) := lt_trans vIdx.isLt hNumV_half
    obtain ⟨hdeg_v, hsp_v, hsp_bd, harc_v⟩ := hOldV vIdx
    have hov0_300 : 300 ≤ oldVTbl + 5 * vIdx.val := mgGeAdd h32_ov _
    have hov0_lt : oldVTbl + 5 * vIdx.val < arcMapPtr := mgStrideLt0 vIdx.isLt (by decide) hOvEnd
    have hov3_300 : 300 ≤ oldVTbl + 5 * vIdx.val + 3 := mgGeAdd hov0_300 3
    have hov3_lt : oldVTbl + 5 * vIdx.val + 3 < arcMapPtr :=
      mgStrideLt vIdx.isLt (by decide) hOvEnd
    have hbud := mgRemInit (mgIntISum hw (hDegLe vIdx)) hrI
    obtain ⟨u1, ru1, eu1, hru1, hu1_lt, huv1, hf1u⟩ :=
      mgAssignLoadAddV R A u Dc hw1 h300 dvTmp5 dvTmp8 dvI (by decide) (by decide) oI rI hwI
        ((hreg _ (by decide) (by decide)).trans hT8) hii (mgGe32 hchi_300)
        (lt_trans hchi_lt ham_w) ((hlowH _ hchi_300 hchi_lt).trans (hCh i)) (mgHeadS hbud)
    have hbud := mgTailS hbud hru1
    have h1_wg : u1 dvWorkG = oldVTbl :=
      (hf1u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hWG)
    obtain ⟨u2, ru2, eu2, hru2, hu2_lt, huv2, hf2u⟩ :=
      mgAssignLoadAddMul R A u Dc hw1 h300 dvAux0 dvWorkG 5 dvTmp5 (by decide) (by decide)
        oI ru1 hu1_lt h1_wg huv1 h5_w hv_half (mgGe32 hov0_300) (lt_trans hov0_lt ham_w)
        ((mgFrHeap hf1u (by decide) hov0_300).trans ((hlowH _ hov0_300 hov0_lt).trans hdeg_v))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hru2
    obtain ⟨u3, ru3, eu3, hru3, hu3_lt, huv3, hf3u⟩ :=
      mgAssignLoadAddMulC R A u Dc hw1 h300 dvTmp6 dvWorkG 5 dvTmp5 3 (by decide) (by decide)
        oI ru2 hu2_lt ((hf2u _ (by decide) (by decide)).trans h1_wg)
        ((hf2u _ (by decide) (by decide)).trans huv1) h5_w h3_w hv_half
        (mgGe32 hov3_300) (lt_trans hov3_lt ham_w)
        ((mgFrHeap hf2u (by decide) hov3_300).trans ((mgFrHeap hf1u (by decide) hov3_300).trans
          ((hlowH _ hov3_300 hov3_lt).trans hsp_v))) (mgHeadS hbud)
    have hbud := mgTailS hbud hru3
    have hfr03u : ∀ a, 32 ≤ a → a ∉ [dvTmp5, dvAux0, dvTmp6] → u3 a = wI a := fun a ha hn =>
      (hf3u a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hf2u a ha (mgNeOfNotMem (by decide) hn)).trans
          (hf1u a ha (mgNeOfNotMem (by decide) hn)))
    have h3H : ∀ a, 300 ≤ a → a < arcMapPtr → u3 a = wm a := fun a ha hlt =>
      (hfr03u a (mgGe32 ha) (mgNotMem300 (by decide) ha)).trans (hlowH a ha hlt)
    have hAccEnd : accI + vertSum i < 2 ^ w :=
      lt_of_le_of_lt (finPrefixTake_add_le vertSum i) hTau_w
    obtain ⟨u4, ru4, eu4, hru4, u4_a1, u4_rows, u4_fr⟩ :=
      mgIntJLoop R A u Dc hw oI ru3 hu3_lt deg numA outPtr oldATbl piPtr arcMapPtr accI
        (arcIdxFn vIdx) srcFn dstFn widFn psFn pdFn hsp_bd
        (fun j => let ⟨a, b⟩ := hsp_bd (Nat.zero_lt_of_lt j.isLt)
          (h3H _ (mgGeAdd a _) (mgStrideLt0 j.isLt (by decide) b)).trans (harc_v j))
        (fun e => let ha := h32_at (Nat.zero_lt_of_lt e.isLt)
          ⟨(h3H _ (mgGeAdd ha _) (mgStrideLt0 e.isLt (by decide) hAtEnd)).trans (hATbl e).1,
            (h3H _ (mgGeAdd2 ha _ 1) (mgStrideLt e.isLt (by decide) hAtEnd)).trans (hATbl e).2.1,
            (h3H _ (mgGeAdd2 ha _ 2) (mgStrideLt e.isLt (by decide) hAtEnd)).trans (hATbl e).2.2⟩)
        (fun e => let hp := h32_pi (Nat.zero_lt_of_lt e.isLt)
          ⟨(h3H _ (mgGeAdd hp _) (hPiEnd e).1).trans (hPi e).1,
            (h3H _ (mgGeAdd hp _) (hPiEnd e).2).trans (hPi e).2⟩)
        (fun j1 j2 hp heq => (hArcDisj i i j1 j2 hp heq).2)
        h32_at hAtEnd h32_pi hPiEnd h32_am hAm_w
        (lt_of_le_of_lt (hDegLe vIdx) hDeg_half) hNumA_half hAccEnd
        ((hf3u _ (by decide) (by decide)).trans huv2) huv3
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hWF))
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hRK))
        ((hfr03u _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hS0))
        ((hfr03u _ (by decide) (by decide)).trans hai) (mgHeadL hbud)
    have hfr04u : ∀ x, 32 ≤ x → x ∉ mgIntIBodyClobs →
        (∀ j' : Fin deg, psFn (arcIdxFn vIdx j') = pdFn (arcIdxFn vIdx j') →
          x ≠ arcMapPtr + (arcIdxFn vIdx j').val) → u4 x = wI x := fun x hx hn hne =>
      (u4_fr x hx (mgSubMem (by decide) hn) hne).trans (hfr03u x hx (mgSubMem (by decide) hn))
    have h4_i : u4 dvI = wI dvI :=
      hfr04u _ (by decide) (by decide) (fun _ _ => mgNe300 (by decide) (mgGeAdd h32_am _))
    have h4_b : u4 dvIBnd = wI dvIBnd :=
      hfr04u _ (by decide) (by decide) (fun _ _ => mgNe300 (by decide) (mgGeAdd h32_am _))
    refine ⟨u4, oI, ru4, hMemStmt_seq_eq hw1 hwI eu1 (hMemStmt_seq_eq hw1 hu1_lt eu2
        (hMemStmt_seq_eq hw1 hu2_lt eu3 eu4)),
      mgTailL hbud hru4, h4_i, h4_b, mgSubPredLe hm_le, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h4_b, hbi]
    · rw [Function.update_self, hii, hsub1]
    · rw [Function.update_of_ne (by decide), hsub1, hsuccI]; exact u4_a1
    · intro i' hi' j' hp'
      rw [mgUpdHi (by decide) (mgGeAdd h32_am _)]
      have hi'_lt : i'.val < i.val + 1 := hsub1 ▸ hi'
      by_cases hlt : i'.val < i.val
      · have hne_cur : ∀ j'' : Fin deg, psFn (arcIdxFn vIdx j'') = pdFn (arcIdxFn vIdx j'') →
            arcMapPtr + (arcIdxFn (chFn i') j').val ≠ arcMapPtr + (arcIdxFn vIdx j'').val :=
          fun j'' _ heq => Nat.ne_of_lt hlt
            (hArcDisj i' i j' j'' hp' (Fin.ext (Nat.add_left_cancel heq))).1
        exact (hfr04u _ (mgGe32 (mgGeAdd h32_am _))
          (mgNotMem300 mgIntIBody_lt300 (mgGeAdd h32_am _)) hne_cur).trans (hqi i' hlt j' hp')
      · have heqi : i' = i := Fin.ext (mgEqOfLtSucc hi'_lt hlt)
        subst heqi; exact u4_rows j' hp'
    · intro x hx hn hne
      rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
      exact (hfr04u x hx (mgSubMem (by decide) hn)
        (fun j'' hp'' => hne i (hsub1.symm ▸ Nat.lt_succ_self i.val) j'' hp'')).trans
        (hki x hx hn fun i' hi' j' hp' =>
          hne i' (hsub1.symm ▸ Nat.lt_succ_of_lt hi') j' hp')
  obtain ⟨w3, r3, ev3, hr3, hw3_lt, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvI dvIBnd dvWorkH (by decide) (by decide) (by decide)
      (by decide) (by decide) iBody hiBody_nso (buildMergeIntICost maxOldDeg w)
      (mgIntIGe174 maxOldDeg w) om r1 chLen hw1_lt h1_wh
      (mgHalfLt hw1 (lt_of_le_of_lt hChLe hCh_half)) InvI hfrI hinitI hloI hstepI
      (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr3
  rcases hI0 with ⟨_, _, _, w3_a1, w3_rows, w3_fr⟩
  rw [Nat.sub_zero, finPrefixTake_full] at w3_a1
  have hfr03 : ∀ x, 32 ≤ x → x ∉ buildMergeIntClobs →
      (∀ (i : Fin chLen) (j : Fin (degFn (chFn i))),
        psFn (arcIdxFn (chFn i) j) = pdFn (arcIdxFn (chFn i) j) →
        x ≠ arcMapPtr + (arcIdxFn (chFn i) j).val) → w3 x = wm x := fun x hx hn hne =>
    (w3_fr x hx (mgSubMem (by decide) hn) (fun i' _ j' hp => hne i' j' hp)).trans
      (hf1 x hx (mgNeOfNotMem (by decide) hn))
  have h3_s4 : w3 dvS4Ptr = tauPtr :=
    (hfr03 _ (by decide) (by decide)
      (fun _ _ _ => mgNe300 (by decide) (mgGeAdd h32_am _))).trans hS4
  have h3_v : w3 dvV = wIdx :=
    (hfr03 _ (by decide) (by decide)
      (fun _ _ _ => mgNe300 (by decide) (mgGeAdd h32_am _))).trans hV
  obtain ⟨w4, r4, ev4, hr4, _, hw4_tau, hf4⟩ :=
    mgStoreAddVV R A u Dc hw1 h300 dvS4Ptr dvV dvAcc1 (by decide) (by decide) (by decide)
      om r3 hw3_lt h3_s4 h3_v hTauEnd w3_a1 (mgHeadL hbud0)
  refine ⟨w4, r4, hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev3 ev4),
    mgTailL hbud0 hr4, hw4_tau, fun i j hp => ?_, fun x hx hn hnt hne => ?_⟩
  · have hne_t : arcMapPtr + (arcIdxFn (chFn i) j).val ≠ tauPtr + wIdx :=
      Nat.ne_of_lt (lt_of_lt_of_le (mgAddLtOfLe hAmEnd (arcIdxFn (chFn i) j).isLt)
        (Nat.le_add_right _ _))
    exact (hf4 _ (mgGe32 (mgGeAdd h32_am _)) hne_t).trans
      (w3_rows i (by rw [Nat.sub_zero]; exact i.isLt) j hp)
  · exact (hf4 x hx hnt).trans (hfr03 x hx hn hne)

private def mgCopyPreClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0, dvOpX]
private def mgCopyJBodyClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0, dvOpX, dvHeap, dvAcc2]
private def mgCopyJClobs : List ℕ := dvJ :: dvJBnd :: mgCopyJBodyClobs
private lemma mgCopyPre_lt300 : ∀ x ∈ mgCopyPreClobs, x < 300 := by decide
private lemma mgCopyJBody_lt300 : ∀ x ∈ mgCopyJBodyClobs, x < 300 := by decide
private lemma mgCopyClobs_lt300 : ∀ x ∈ buildMergeCopyClobs, x < 300 := by decide

private lemma mgCopyJSum {w : ℕ} (hw : 9 ≤ w) :
    (66 * w + 234) + ((66 * w + 294) + ((66 * w + 204) + (138 + (174 + (234 + (144 +
      ((66 * w + 540) + (354 + (108 + 108))))))))) ≤ buildMergeCopyJCost w - 174 := by
  dsimp only [buildMergeCopyJCost]; omega

private lemma mgCopySideSum {w deg maxOldDeg : ℕ} (hd : deg ≤ maxOldDeg) :
    138 + (138 + (126 + deg * buildMergeCopyJCost w)) ≤
      buildMergeCopySideCost maxOldDeg w := by
  have hm := Nat.mul_le_mul_right (buildMergeCopyJCost w) hd
  dsimp only [buildMergeCopySideCost]; omega

private lemma mgCopyIfSum (w : ℕ) : 246 + (66 * w + 294) ≤ 66 * w + 540 := by omega
private lemma mgCopyIfThenSum (w : ℕ) : 114 ≤ 66 * w + 294 := by omega

private lemma mgCopyIfStep {w : ℕ} (R A u : ℕ) (Dc : ℕ → ℕ) (hw : 9 ≤ w)
    (side : ℕ) (hs_w : side < 2 ^ w)
    {y7 : ℕ → ℕ} (oJ : ℕ → ℕ) (ry7 : ℕ) (hy7 : ∀ a, y7 a < 2 ^ w)
    {ps pd nBitsW amv naoP tgtVal : ℕ}
    (ht4 : y7 dvTmp4 = ps) (hox : y7 dvOpX = pd) (ht3 : y7 dvTmp3 = amv)
    (ha2 : y7 dvAux2 = nBitsW) (hwe : y7 dvWorkE = naoP)
    (hthen : ps = pd → tgtVal = nBitsW + amv ∧ nBitsW + amv < 2 ^ w)
    (helse : ps ≠ pd → amv < 2 ^ (w - 1) ∧ 300 ≤ naoP ∧
      naoP + 2 * amv + side < 2 ^ w ∧ y7 (naoP + 2 * amv + side) = tgtVal)
    (hrem : 66 * w + 540 ≤ ry7) :
    ∃ y8 ry8,
      evalMemStmt w R A u Dc (hIfZero (hMergeNeqExpr dvTmp4 dvOpX)
        (hAssign dvTmp3 (eAdd (eV dvAux2) (eV dvTmp3)))
        (hAssign dvTmp3
          (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp3))) (eC side)))))
        y7 oJ ry7 = some (y8, oJ, ry8) ∧
      ry7 - (66 * w + 540) ≤ ry8 ∧ (∀ a, y8 a < 2 ^ w) ∧
      y8 dvTmp3 = tgtVal ∧ (∀ a, 32 ≤ a → a ≠ dvTmp3 → y8 a = y7 a) := by
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hbud := mgRemInit (mgCopyIfSum w) hrem
  obtain ⟨yi, ryi, hev_if, hryi, hyi_lt, hfi⟩ :=
    mgIfNeq R A u Dc hw2 h300 dvTmp4 dvOpX (by decide) (by decide)
      (hAssign dvTmp3 (eAdd (eV dvAux2) (eV dvTmp3)))
      (hAssign dvTmp3
        (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp3))) (eC side))))
      oJ ry7 hy7 ht4 hox (mgHeadS hbud)
  have hbud := mgTailS hbud hryi
  by_cases hpeq : ps = pd
  · rw [if_pos hpeq] at hev_if
    obtain ⟨htgt, hsum_w⟩ := hthen hpeq
    have hbud' : 114 + (ry7 - (66 * w + 540)) ≤ ryi :=
      le_trans (Nat.add_le_add_right (mgCopyIfThenSum w) _) hbud
    obtain ⟨z, rz, ez, hrz, hz_lt, hzv, hfz⟩ :=
      mgAssignAddV R A u Dc hw1 h300 dvTmp3 dvAux2 dvTmp3 (by decide) (by decide) oJ ryi hyi_lt
        ((hfi _ (by decide)).trans ha2) ((hfi _ (by decide)).trans ht3) hsum_w (mgHeadL hbud')
    exact ⟨z, rz, hev_if.trans ez, mgTailL hbud' hrz, hz_lt, hzv.trans htgt.symm,
      fun a ha hne => (hfz a ha hne).trans (hfi a ha)⟩
  · rw [if_neg hpeq] at hev_if
    obtain ⟨ham_h, hnao300, haddr_w, hmem⟩ := helse hpeq
    have haddr32 : 32 ≤ naoP + 2 * amv + side := mgGe32 (mgGeAdd2 hnao300 _ _)
    obtain ⟨z, rz, ez, hrz, hz_lt, hzv, hfz⟩ :=
      mgAssignLoadAddMulC R A u Dc hw1 h300 dvTmp3 dvWorkE 2 dvTmp3 side
        (by decide) (by decide) oJ ryi hyi_lt
        ((hfi _ (by decide)).trans hwe) ((hfi _ (by decide)).trans ht3)
        h2_w hs_w ham_h haddr32 haddr_w ((hfi _ haddr32).trans hmem) (mgHeadL hbud)
    exact ⟨z, rz, hev_if.trans ez, mgTailL hbud hrz, hz_lt, hzv,
      fun a ha hne => (hfz a ha hne).trans (hfi a ha)⟩

lemma evalMemStmt_hBuildMergeCopySide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (side : ℕ) (hside : side = 0 ∨ side = 1)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (vRowPtr oldATbl piPtr arcMapPtr naoP hpStart nBitsW cnt0 deg numA numA'
      maxOldDeg : ℕ)
    (sidePtr : ℕ) (arcIdxFn : Fin deg → Fin numA) (oldOffFn : Fin deg → ℕ)
    (srcFn dstFn widFn psFn pdFn : Fin numA → ℕ) (arcMapValFn : Fin numA → ℕ)
    (extTgtFn : Fin numA' → ℕ)
    (hRow : wm (vRowPtr + side) = deg ∧ wm (vRowPtr + 3 + side) = sidePtr ∧
      (0 < deg → 300 ≤ sidePtr ∧ sidePtr + 2 * deg ≤ hpStart) ∧
      ∀ j : Fin deg,
        wm (sidePtr + 2 * j.val) = (arcIdxFn j).val ∧
        wm (sidePtr + 2 * j.val + 1) = oldOffFn j)
    (hATbl : ∀ e : Fin numA, wm (oldATbl + 3 * e.val) = srcFn e ∧
      wm (oldATbl + 3 * e.val + 1) = dstFn e ∧ wm (oldATbl + 3 * e.val + 2) = widFn e)
    (hPi : ∀ e : Fin numA, wm (piPtr + srcFn e) = psFn e ∧ wm (piPtr + dstFn e) = pdFn e)
    (hArcMap : ∀ e : Fin numA,
      wm (arcMapPtr + e.val) = arcMapValFn e ∧ (psFn e ≠ pdFn e → arcMapValFn e < numA'))
    (hExtTgt : ∀ e' : Fin numA', wm (naoP + 2 * e'.val + side) = extTgtFn e')
    (hTgt_w : ∀ j : Fin deg, let e := arcIdxFn j
      (if h : psFn e = pdFn e then nBitsW + arcMapValFn e
       else extTgtFn ⟨arcMapValFn e, (hArcMap e).2 h⟩) < 2 ^ w)
    (h32_vr : 300 ≤ vRowPtr) (hVrEnd : vRowPtr + 5 ≤ hpStart)
    (h32_at : 0 < numA → 300 ≤ oldATbl) (hAtEnd : oldATbl + 3 * numA ≤ hpStart)
    (h32_pi : 0 < numA → 300 ≤ piPtr)
    (hPiEnd : ∀ e : Fin numA, piPtr + srcFn e < hpStart ∧ piPtr + dstFn e < hpStart)
    (h32_am : 0 < numA → 300 ≤ arcMapPtr) (hAmEnd : arcMapPtr + numA ≤ hpStart)
    (h32_nao : 0 < numA' → 300 ≤ naoP) (hNaoEnd : naoP + 2 * numA' ≤ hpStart)
    (h32_hp : 300 ≤ hpStart)
    (hDegLe : deg ≤ maxOldDeg) (hDeg_half : maxOldDeg < 2 ^ (w - 1))
    (hNumA_half : numA < 2 ^ (w - 1)) (hNumA'_half : numA' < 2 ^ (w - 1))
    (hHpEnd : hpStart + 3 * deg < 2 ^ w) (hCntEnd : cnt0 + deg < 2 ^ w)
    (hT6 : wm dvTmp6 = vRowPtr) (hWF : wm dvWorkF = oldATbl) (hRK : wm dvRoundK = piPtr)
    (hS0 : wm dvS0Ptr = arcMapPtr) (hWE : wm dvWorkE = naoP) (hA2' : wm dvAux2 = nBitsW)
    (hHp : wm dvHeap = hpStart) (hA2 : wm dvAcc2 = cnt0)
    {rem : ℕ} (hrem : buildMergeCopySideCost maxOldDeg w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildMergeCopySide side) wm om rem = some (wm', om, rem') ∧
      rem - buildMergeCopySideCost maxOldDeg w ≤ rem' ∧
      wm' dvHeap = hpStart + 3 * deg ∧
      wm' dvAcc2 = cnt0 + deg ∧
      (∀ j : Fin deg, let e := arcIdxFn j
        wm' (hpStart + 3 * j.val) = oldOffFn j ∧
        wm' (hpStart + 3 * j.val + 1) =
          (if h : psFn e = pdFn e then nBitsW + arcMapValFn e
           else extTgtFn ⟨arcMapValFn e, (hArcMap e).2 h⟩) ∧
        wm' (hpStart + 3 * j.val + 2) = widFn e) ∧
      (∀ x, 32 ≤ x → x ∉ buildMergeCopyClobs →
        (x < hpStart ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  obtain ⟨hw1, hw2, h300⟩ := mgW9 hw
  have h1_w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h2_w : 2 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h3_w : 3 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have h5_w : 5 < 2 ^ w := lt_of_lt_of_le (by decide) h300
  have hs_lt2 : side < 2 := mgSideLt2 hside
  have hs_lt5 : side < 5 := lt_trans hs_lt2 (by decide)
  have h3s_lt5 : 3 + side < 5 := mgSide3Lt5 hside
  have hs_w : side < 2 ^ w := lt_trans hs_lt5 h5_w
  have h3s_w : 3 + side < 2 ^ w := lt_trans h3s_lt5 h5_w
  have hhpS_w : hpStart < 2 ^ w := mgLtOfAddLt hHpEnd
  obtain ⟨hdeg_v, hsp_v, hsp_bd, harc_v⟩ := hRow
  have hbud0 := mgRemInit (mgCopySideSum (w := w) hDegLe) hrem
  obtain ⟨w1, r1, ev1, hr1, hw1_lt, hv1, hf1⟩ :=
    mgAssignLoadAddC R A u Dc hw1 h300 dvQ dvTmp6 side (by decide) om rem hwm hT6 hs_w
      (mgGe32 (mgGeAdd h32_vr _)) (lt_trans (mgAddLtOfLe hVrEnd hs_lt5) hhpS_w) hdeg_v
      (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr1
  have hvr3_300 : 300 ≤ vRowPtr + (3 + side) := mgGeAdd h32_vr _
  have hsp_v' : wm (vRowPtr + (3 + side)) = sidePtr := by rw [← Nat.add_assoc]; exact hsp_v
  obtain ⟨w2, r2, ev2, hr2, hw2_lt, hv2, hf2⟩ :=
    mgAssignLoadAddC R A u Dc hw1 h300 dvTmp7 dvTmp6 (3 + side) (by decide) om r1 hw1_lt
      ((hf1 _ (by decide) (by decide)).trans hT6) h3s_w (mgGe32 hvr3_300)
      (lt_trans (mgAddLtOfLe hVrEnd h3s_lt5) hhpS_w)
      ((mgFrHeap hf1 (by decide) hvr3_300).trans hsp_v') (mgHeadS hbud0)
  have hbud0 := mgTailS hbud0 hr2
  have hfr02 : ∀ a, 32 ≤ a → a ∉ [dvQ, dvTmp7] → w2 a = wm a := fun a ha hn =>
    (hf2 a ha (mgNeOfNotMem (by decide) hn)).trans (hf1 a ha (mgNeOfNotMem (by decide) hn))
  have h2_q : w2 dvQ = deg := (hf2 _ (by decide) (by decide)).trans hv1
  have h2_hp : w2 dvHeap = hpStart := (hfr02 _ (by decide) (by decide)).trans hHp
  have h2_a2 : w2 dvAcc2 = cnt0 := (hfr02 _ (by decide) (by decide)).trans hA2
  let jBody := mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvJ)))),
      hAssign dvTmp2 (eLoad (eAdd (eAdd (eV dvTmp7) (eMul (eC 2) (eV dvJ))) (eC 1))),
      hAssign dvTmp3 (eAdd (eV dvWorkF) (eMul (eC 3) (eV dvTmp1))),
      hAssign dvAux0 (eLoad (eAdd (eV dvTmp3) (eC 2))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvRoundK) (eLoad (eV dvTmp3)))),
      hAssign dvOpX (eLoad (eAdd (eV dvRoundK) (eLoad (eAdd (eV dvTmp3) (eC 1))))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvS0Ptr) (eV dvTmp1))),
      hIfZero (hMergeNeqExpr dvTmp4 dvOpX)
        (hAssign dvTmp3 (eAdd (eV dvAux2) (eV dvTmp3)))
        (hAssign dvTmp3 (eLoad (eAdd (eAdd (eV dvWorkE) (eMul (eC 2) (eV dvTmp3))) (eC side)))),
      hStoreTriple (eV dvHeap) (eV dvTmp2) (eV dvTmp3) (eV dvAux0),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 3)),
      hAssign dvAcc2 (eAdd (eV dvAcc2) (eC 1)) ]
  have hjBody_nso : jBody.NoStoreOut = true := by
    dsimp only [jBody, mSeqList]
    simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hStoreTriple_noStoreOut,
      true_and, and_true]
    exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)
  let tgtOf : Fin deg → ℕ := fun j =>
    let e := arcIdxFn j
    if h : psFn e = pdFn e then nBitsW + arcMapValFn e
    else extTgtFn ⟨arcMapValFn e, (hArcMap e).2 h⟩
  let InvJ : ℕ → (ℕ → ℕ) → Prop := fun q wJ =>
    q ≤ deg ∧ wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
    wJ dvHeap = hpStart + 3 * (deg - q) ∧ wJ dvAcc2 = cnt0 + (deg - q) ∧
    (∀ j' : Fin deg, j'.val < deg - q →
      wJ (hpStart + 3 * j'.val) = oldOffFn j' ∧
      wJ (hpStart + 3 * j'.val + 1) = tgtOf j' ∧
      wJ (hpStart + 3 * j'.val + 2) = widFn (arcIdxFn j')) ∧
    (∀ x, 32 ≤ x → x ∉ mgCopyJClobs → (x < hpStart ∨ wJ dvHeap ≤ x) → wJ x = w2 x)
  have hfrJ : ∀ q wA wB, (∀ x, 32 ≤ x → wA x = wB x) → InvJ q wA → InvJ q wB := by
    intro q wA wB heq ⟨hq, hbj, hjj, hhj, haj, hrj, hkj⟩
    have hhp : wB dvHeap = wA dvHeap := (heq dvHeap (by decide)).symm
    refine ⟨hq, (heq _ (by decide)).symm.trans hbj, (heq _ (by decide)).symm.trans hjj,
      hhp.trans hhj, (heq _ (by decide)).symm.trans haj, fun j' hj' => ?_,
      fun x hx hn r1' => (heq x hx).symm.trans (hkj x hx hn (hhp ▸ r1'))⟩
    obtain ⟨a0, a1, a2⟩ := hrj j' hj'
    exact ⟨(heq _ (mgGe32 (mgGeAdd h32_hp _))).symm.trans a0,
      (heq _ (mgGe32 (mgGeAdd2 h32_hp _ 1))).symm.trans a1,
      (heq _ (mgGe32 (mgGeAdd2 h32_hp _ 2))).symm.trans a2⟩
  have hinitJ : ∀ wA, (∀ x, 32 ≤ x → wA x =
      Function.update (Function.update w2 dvJ 0) dvJBnd deg x) → InvJ deg wA := by
    intro wA hA
    refine ⟨le_rfl, ?_, ?_, ?_, ?_,
      fun _ hj => absurd hj (by rw [Nat.sub_self]; exact Nat.not_lt_zero _),
      fun x hx hn _ => ?_⟩
    · rw [hA _ (by decide), Function.update_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_self, Nat.sub_self]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h2_hp, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · rw [hA _ (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h2_a2, Nat.sub_self, Nat.add_zero]
    · rw [hA x hx, Function.update_of_ne (mgNeOfNotMem (by decide) hn),
        Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
  have hloJ : ∀ q wJ, InvJ q wJ → wJ dvJBnd = deg ∧ wJ dvJ = deg - q ∧
      (0 < q → wJ dvJ < deg) := fun _ _ ⟨hq, hbj, hjj, _⟩ =>
    ⟨hbj, hjj, fun h0 => hjj.symm ▸ mgSubLt h0 hq⟩
  have hstepJ : ∀ q wJ oJ rJ, 0 < q → InvJ q wJ → (∀ a, wJ a < 2 ^ w) →
      buildMergeCopyJCost w - 174 ≤ rJ → ∃ wJ' oJ' rJ',
        evalMemStmt w R A u Dc jBody wJ oJ rJ = some (wJ', oJ', rJ') ∧
        rJ - (buildMergeCopyJCost w - 174) ≤ rJ' ∧
        wJ' dvJ = wJ dvJ ∧ wJ' dvJBnd = wJ dvJBnd ∧
        InvJ (q - 1) (Function.update wJ' dvJ (wJ dvJ + 1)) := by
    intro q wJ oJ rJ hq_pos ⟨hq_le, hbj, hjj, hhj, haj, hrj, hkj⟩ hwJ hrJ
    let j : Fin deg := ⟨deg - q, mgSubLt hq_pos hq_le⟩
    let e := arcIdxFn j
    have hsub1 : deg - (q - 1) = j.val + 1 := mgSubPred hq_pos hq_le
    have hj_half : j.val < 2 ^ (w - 1) := lt_trans j.isLt (lt_of_le_of_lt hDegLe hDeg_half)
    have he_half : e.val < 2 ^ (w - 1) := lt_trans e.isLt hNumA_half
    obtain ⟨hsp300, hspEnd⟩ := hsp_bd (Nat.zero_lt_of_lt j.isLt)
    have hposA : 0 < numA := Nat.zero_lt_of_lt e.isLt
    have hat300 := h32_at hposA
    have hpi300 := h32_pi hposA
    have ham300 := h32_am hposA
    have hlow : ∀ a, 32 ≤ a → a ∉ buildMergeCopyClobs → a < hpStart → wJ a = wm a :=
      fun a ha hn hlt => (hkj a ha (mgSubMem (by decide) hn) (Or.inl hlt)).trans
        (hfr02 a ha (mgSubMem (by decide) hn))
    have hlowH : ∀ a, 300 ≤ a → a < hpStart → wJ a = wm a := fun a ha hlt =>
      hlow a (mgGe32 ha) (mgNotMem300 mgCopyClobs_lt300 ha) hlt
    have hreg : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ buildMergeCopyClobs → wJ s = wm s :=
      fun s hs hn => hlow s hs.1 hn (mgLt300 hs.2 h32_hp)
    have hJ_t7 : wJ dvTmp7 = sidePtr :=
      (hkj _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) h32_hp))).trans hv2
    have hsp0_300 : 300 ≤ sidePtr + 2 * j.val := mgGeAdd hsp300 _
    have hsp1_300 : 300 ≤ sidePtr + 2 * j.val + 1 := mgGeAdd hsp0_300 1
    have hsp0_lt : sidePtr + 2 * j.val < hpStart := mgStrideLt0 j.isLt (by decide) hspEnd
    have hsp1_lt : sidePtr + 2 * j.val + 1 < hpStart := mgStrideLt j.isLt (by decide) hspEnd
    have hat0_300 : 300 ≤ oldATbl + 3 * e.val := mgGeAdd hat300 _
    have hat1_300 : 300 ≤ oldATbl + 3 * e.val + 1 := mgGeAdd hat0_300 1
    have hat2_300 : 300 ≤ oldATbl + 3 * e.val + 2 := mgGeAdd hat0_300 2
    have hat0_lt : oldATbl + 3 * e.val < hpStart := mgStrideLt0 e.isLt (by decide) hAtEnd
    have hat1_lt : oldATbl + 3 * e.val + 1 < hpStart := mgStrideLt e.isLt (by decide) hAtEnd
    have hat2_lt : oldATbl + 3 * e.val + 2 < hpStart := mgStrideLt e.isLt (by decide) hAtEnd
    obtain ⟨hps_lt, hpd_lt⟩ := hPiEnd e
    have hps_300 : 300 ≤ piPtr + srcFn e := mgGeAdd hpi300 _
    have hpd_300 : 300 ≤ piPtr + dstFn e := mgGeAdd hpi300 _
    have hame_300 : 300 ≤ arcMapPtr + e.val := mgGeAdd ham300 _
    have hame_lt : arcMapPtr + e.val < hpStart := mgAddLtOfLe hAmEnd e.isLt
    have hbud := mgRemInit (mgCopyJSum hw) hrJ
    obtain ⟨y1, ry1, ey1, hry1, hy1_lt, hy1, hfy1⟩ :=
      mgAssignLoadAddMul R A u Dc hw1 h300 dvTmp1 dvTmp7 2 dvJ (by decide) (by decide) oJ rJ hwJ
        hJ_t7 hjj h2_w hj_half (mgGe32 hsp0_300) (lt_trans hsp0_lt hhpS_w)
        ((hlowH _ hsp0_300 hsp0_lt).trans (harc_v j).1) (mgHeadS hbud)
    have hbud := mgTailS hbud hry1
    obtain ⟨y2, ry2, ey2, hry2, hy2_lt, hy2, hfy2⟩ :=
      mgAssignLoadAddMulC R A u Dc hw1 h300 dvTmp2 dvTmp7 2 dvJ 1 (by decide) (by decide)
        oJ ry1 hy1_lt ((hfy1 _ (by decide) (by decide)).trans hJ_t7)
        ((hfy1 _ (by decide) (by decide)).trans hjj) h2_w h1_w hj_half
        (mgGe32 hsp1_300) (lt_trans hsp1_lt hhpS_w)
        ((mgFrHeap hfy1 (by decide) hsp1_300).trans ((hlowH _ hsp1_300 hsp1_lt).trans (harc_v j).2))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hry2
    have h2_wf : y2 dvWorkF = oldATbl :=
      (hfy2 _ (by decide) (by decide)).trans ((hfy1 _ (by decide) (by decide)).trans
        ((hreg _ (by decide) (by decide)).trans hWF))
    have h2_t1 : y2 dvTmp1 = e.val := (hfy2 _ (by decide) (by decide)).trans hy1
    obtain ⟨y3, ry3, ey3, hry3, hy3_lt, hy3, hfy3⟩ :=
      mgAssignAddMul R A u Dc hw1 h300 dvTmp3 dvWorkF 3 dvTmp1 (by decide) (by decide)
        oJ ry2 hy2_lt h2_wf h2_t1 h3_w he_half (lt_trans hat0_lt hhpS_w) (mgHeadS hbud)
    have hbud := mgTailS hbud hry3
    have h3H : ∀ a, 300 ≤ a → y3 a = wJ a := fun a ha =>
      (mgFrHeap hfy3 (by decide) ha).trans
        ((mgFrHeap hfy2 (by decide) ha).trans (mgFrHeap hfy1 (by decide) ha))
    obtain ⟨y4, ry4, ey4, hry4, hy4_lt, hy4, hfy4⟩ :=
      mgAssignLoadAddC R A u Dc hw1 h300 dvAux0 dvTmp3 2 (by decide) oJ ry3 hy3_lt hy3 h2_w
        (mgGe32 hat2_300) (lt_trans hat2_lt hhpS_w)
        ((h3H _ hat2_300).trans ((hlowH _ hat2_300 hat2_lt).trans (hATbl e).2.2)) (mgHeadS hbud)
    have hbud := mgTailS hbud hry4
    have hfr04 : ∀ a, 32 ≤ a → a ∉ [dvTmp1, dvTmp2, dvTmp3, dvAux0] → y4 a = wJ a :=
      fun a ha hn => (hfy4 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hfy3 a ha (mgNeOfNotMem (by decide) hn)).trans
          ((hfy2 a ha (mgNeOfNotMem (by decide) hn)).trans
            (hfy1 a ha (mgNeOfNotMem (by decide) hn))))
    have h4H : ∀ a, 300 ≤ a → y4 a = wJ a := fun a ha =>
      (mgFrHeap hfy4 (by decide) ha).trans (h3H a ha)
    have h4_rk : y4 dvRoundK = piPtr :=
      (hfr04 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hRK)
    have h4_t3 : y4 dvTmp3 = oldATbl + 3 * e.val := (hfy4 _ (by decide) (by decide)).trans hy3
    obtain ⟨y5, ry5, ey5, hry5, hy5_lt, hy5, hfy5⟩ :=
      mgAssignLoadAddLoadV R A u Dc hw1 h300 dvTmp4 dvRoundK dvTmp3 (by decide) (by decide)
        oJ ry4 hy4_lt h4_rk h4_t3 (mgGe32 hat0_300)
        ((h4H _ hat0_300).trans ((hlowH _ hat0_300 hat0_lt).trans (hATbl e).1))
        (mgGe32 hps_300) (lt_trans hps_lt hhpS_w)
        ((h4H _ hps_300).trans ((hlowH _ hps_300 hps_lt).trans (hPi e).1)) (mgHeadS hbud)
    have hbud := mgTailS hbud hry5
    have h5H : ∀ a, 300 ≤ a → y5 a = wJ a := fun a ha =>
      (mgFrHeap hfy5 (by decide) ha).trans (h4H a ha)
    obtain ⟨y6, ry6, ey6, hry6, hy6_lt, hy6, hfy6⟩ :=
      mgAssignLoadAddLoadAddC R A u Dc hw1 h300 dvOpX dvRoundK dvTmp3 1 (by decide) (by decide)
        oJ ry5 hy5_lt ((hfy5 _ (by decide) (by decide)).trans h4_rk)
        ((hfy5 _ (by decide) (by decide)).trans h4_t3) h1_w (mgGe32 hat1_300)
        (lt_trans hat1_lt hhpS_w)
        ((h5H _ hat1_300).trans ((hlowH _ hat1_300 hat1_lt).trans (hATbl e).2.1))
        (mgGe32 hpd_300) (lt_trans hpd_lt hhpS_w)
        ((h5H _ hpd_300).trans ((hlowH _ hpd_300 hpd_lt).trans (hPi e).2)) (mgHeadS hbud)
    have hbud := mgTailS hbud hry6
    have hfr06 : ∀ a, 32 ≤ a → a ∉ mgCopyPreClobs → y6 a = wJ a := fun a ha hn =>
      (hfy6 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hfy5 a ha (mgNeOfNotMem (by decide) hn)).trans
          (hfr04 a ha (mgSubMem (by decide) hn)))
    have h6_s0 : y6 dvS0Ptr = arcMapPtr :=
      (hfr06 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hS0)
    have h6_t1 : y6 dvTmp1 = e.val :=
      (hfy6 _ (by decide) (by decide)).trans ((hfy5 _ (by decide) (by decide)).trans
        ((hfy4 _ (by decide) (by decide)).trans ((hfy3 _ (by decide) (by decide)).trans h2_t1)))
    obtain ⟨y7, ry7, ey7, hry7, hy7_lt, hy7, hfy7⟩ :=
      mgAssignLoadAddV R A u Dc hw1 h300 dvTmp3 dvS0Ptr dvTmp1 (by decide) (by decide)
        oJ ry6 hy6_lt h6_s0 h6_t1 (mgGe32 hame_300) (lt_trans hame_lt hhpS_w)
        ((mgFrHeap hfy6 (by decide) hame_300).trans
          ((h5H _ hame_300).trans ((hlowH _ hame_300 hame_lt).trans (hArcMap e).1)))
        (mgHeadS hbud)
    have hbud := mgTailS hbud hry7
    have hfr07 : ∀ a, 32 ≤ a → a ∉ mgCopyPreClobs → y7 a = wJ a := fun a ha hn =>
      (hfy7 a ha (mgNeOfNotMem (by decide) hn)).trans (hfr06 a ha hn)
    obtain ⟨y8, ry8, ey8, hry8, hy8_lt, h8_t3, hf8⟩ :=
      mgCopyIfStep R A u Dc hw side hs_w oJ ry7 hy7_lt (tgtVal := tgtOf j)
        ((hfy7 _ (by decide) (by decide)).trans ((hfy6 _ (by decide) (by decide)).trans hy5))
        ((hfy7 _ (by decide) (by decide)).trans hy6) hy7
        ((hfr07 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hA2'))
        ((hfr07 _ (by decide) (by decide)).trans ((hreg _ (by decide) (by decide)).trans hWE))
        (fun hpeq => by
          have heq : tgtOf j = nBitsW + arcMapValFn e := dif_pos hpeq
          exact ⟨heq, heq ▸ hTgt_w j⟩)
        (fun hne => by
          have hlt' : arcMapValFn e < numA' := (hArcMap e).2 hne
          have hnao300 := h32_nao (Nat.zero_lt_of_lt hlt')
          have ha_300 : 300 ≤ naoP + 2 * arcMapValFn e + side := mgGeAdd2 hnao300 _ _
          have ha_lt : naoP + 2 * arcMapValFn e + side < hpStart :=
            mgStrideLt hlt' hs_lt2 hNaoEnd
          have heq : tgtOf j = extTgtFn ⟨arcMapValFn e, hlt'⟩ := dif_neg hne
          exact ⟨lt_trans hlt' hNumA'_half, hnao300, lt_trans ha_lt hhpS_w,
            (hfr07 _ (mgGe32 ha_300) (mgNotMem300 mgCopyPre_lt300 ha_300)).trans
              ((hlowH _ ha_300 ha_lt).trans ((hExtTgt ⟨arcMapValFn e, hlt'⟩).trans heq.symm))⟩)
        (mgHeadS hbud)
    have hbud := mgTailS hbud hry8
    have hfr08 : ∀ a, 32 ≤ a → a ∉ mgCopyPreClobs → y8 a = wJ a := fun a ha hn =>
      (hf8 a ha (mgNeOfNotMem (by decide) hn)).trans (hfr07 a ha hn)
    have hptr_300 : 300 ≤ hpStart + 3 * j.val := mgGeAdd h32_hp _
    have hhp3_w : hpStart + 3 * j.val + 3 < 2 ^ w :=
      lt_of_le_of_lt (mgStrideLe j.isLt le_rfl) hHpEnd
    have hhp2_w : hpStart + 3 * j.val + 2 < 2 ^ w :=
      lt_trans (Nat.add_lt_add_left (by decide) _) hhp3_w
    have h8_hp : y8 dvHeap = hpStart + 3 * j.val := (hfr08 _ (by decide) (by decide)).trans hhj
    have h8_t2 : y8 dvTmp2 = oldOffFn j :=
      (hf8 _ (by decide) (by decide)).trans ((hfy7 _ (by decide) (by decide)).trans
        ((hfy6 _ (by decide) (by decide)).trans ((hfy5 _ (by decide) (by decide)).trans
          ((hfy4 _ (by decide) (by decide)).trans ((hfy3 _ (by decide) (by decide)).trans hy2)))))
    have h8_a0 : y8 dvAux0 = widFn e :=
      (hf8 _ (by decide) (by decide)).trans ((hfy7 _ (by decide) (by decide)).trans
        ((hfy6 _ (by decide) (by decide)).trans ((hfy5 _ (by decide) (by decide)).trans hy4)))
    obtain ⟨y9, ry9, ey9, hry9, hy9_lt, hy9_0, hy9_1, hy9_2, hfy9⟩ :=
      mgStoreTripleVVVV R A u Dc hw2 h300 dvHeap dvTmp2 dvTmp3 dvAux0
        (by decide) (by decide) (by decide) (by decide) oJ ry8 hy8_lt hptr_300 hhp2_w
        h8_hp h8_t2 h8_t3 h8_a0 (mgHeadS hbud)
    have hbud := mgTailS hbud hry9
    obtain ⟨y10, ry10, ey10, hry10, hy10_lt, hy10, hfy10⟩ :=
      mgAssignAddC R A u Dc hw1 h300 dvHeap dvHeap 3 (by decide) oJ ry9 hy9_lt
        ((mgFrRegRg hfy9 hptr_300 (by decide)).trans h8_hp) h3_w hhp3_w (mgHeadS hbud)
    have hbud := mgTailS hbud hry10
    have hcnt_w : cnt0 + j.val + 1 < 2 ^ w := by
      rw [Nat.add_assoc]
      exact lt_of_le_of_lt (Nat.add_le_add_left j.isLt _) hCntEnd
    obtain ⟨y11, ry11, ey11, hry11, _, hy11, hfy11⟩ :=
      mgAssignAddC R A u Dc hw1 h300 dvAcc2 dvAcc2 1 (by decide) oJ ry10 hy10_lt
        ((hfy10 _ (by decide) (by decide)).trans ((mgFrRegRg hfy9 hptr_300 (by decide)).trans
          ((hfr08 _ (by decide) (by decide)).trans haj))) h1_w hcnt_w (mgHeadL hbud)
    have hfr011 : ∀ a, 32 ≤ a → a ∉ mgCopyJBodyClobs →
        (a < hpStart + 3 * j.val ∨ hpStart + 3 * j.val + 3 ≤ a) → y11 a = wJ a :=
      fun a ha hn hrg => (hfy11 a ha (mgNeOfNotMem (by decide) hn)).trans
        ((hfy10 a ha (mgNeOfNotMem (by decide) hn)).trans
          ((hfy9 a ha hrg).trans (hfr08 a ha (mgSubMem (by decide) hn))))
    have h11_j : y11 dvJ = wJ dvJ :=
      hfr011 _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) hptr_300))
    have h11_jb : y11 dvJBnd = wJ dvJBnd :=
      hfr011 _ (by decide) (by decide) (Or.inl (mgLt300 (by decide) hptr_300))
    have h11_hp : y11 dvHeap = hpStart + 3 * (j.val + 1) := by
      rw [hfy11 _ (by decide) (by decide), hy10, mgMulStep]
    refine ⟨y11, oJ, ry11,
      hMemStmt_seq_eq hw1 hwJ ey1 (hMemStmt_seq_eq hw1 hy1_lt ey2
        (hMemStmt_seq_eq hw1 hy2_lt ey3 (hMemStmt_seq_eq hw1 hy3_lt ey4
          (hMemStmt_seq_eq hw1 hy4_lt ey5 (hMemStmt_seq_eq hw1 hy5_lt ey6
            (hMemStmt_seq_eq hw1 hy6_lt ey7 (hMemStmt_seq_eq hw1 hy7_lt ey8
              (hMemStmt_seq_eq hw1 hy8_lt ey9 (hMemStmt_seq_eq hw1 hy9_lt ey10 ey11))))))))),
      mgTailL hbud hry11, h11_j, h11_jb, mgSubPredLe hq_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide), h11_jb, hbj]
    · rw [Function.update_self, hjj, hsub1]
    · rw [Function.update_of_ne (by decide), hsub1, h11_hp]
    · rw [Function.update_of_ne (by decide), hsub1, hy11, Nat.add_assoc]
    · intro j' hj'
      rw [mgUpdHi (by decide) (mgGeAdd h32_hp _),
        mgUpdHi (by decide) (mgGeAdd2 h32_hp _ 1),
        mgUpdHi (by decide) (mgGeAdd2 h32_hp _ 2)]
      have hj'_lt : j'.val < j.val + 1 := hsub1 ▸ hj'
      by_cases hlt : j'.val < j.val
      · obtain ⟨a0, a1, a2⟩ := hrj j' hlt
        have hfrH : ∀ a, 300 ≤ a → a < hpStart + 3 * j.val → y11 a = wJ a := fun a ha h1 =>
          hfr011 a (mgGe32 ha) (mgNotMem300 mgCopyJBody_lt300 ha) (Or.inl h1)
        exact ⟨(hfrH _ (mgGeAdd h32_hp _) (mgStridePrev (d := 0) hlt (by decide))).trans a0,
          (hfrH _ (mgGeAdd2 h32_hp _ 1) (mgStridePrev hlt (by decide))).trans a1,
          (hfrH _ (mgGeAdd2 h32_hp _ 2) (mgStridePrev hlt (by decide))).trans a2⟩
      · have heqj : j' = j := Fin.ext (mgEqOfLtSucc hj'_lt hlt)
        subst heqj
        have h911 : ∀ a, 300 ≤ a → y11 a = y9 a := fun a ha =>
          (mgFrHeap hfy11 (by decide) ha).trans (mgFrHeap hfy10 (by decide) ha)
        exact ⟨(h911 _ hptr_300).trans hy9_0,
          (h911 _ (mgGeAdd hptr_300 1)).trans hy9_1,
          (h911 _ (mgGeAdd hptr_300 2)).trans hy9_2⟩
    · intro x hx hn r1'
      rw [Function.update_of_ne (mgNeOfNotMem (by decide) hn)]
      rw [Function.update_of_ne (by decide), h11_hp] at r1'
      obtain ⟨hr_cur, hr_prev⟩ := mgRgStride r1'
      exact (hfr011 x hx (mgSubMem (by decide) hn) hr_cur).trans
        (hkj x hx hn (hhj.symm ▸ hr_prev))
  obtain ⟨w3, r3, ev3, hr3, _, hI0⟩ :=
    mgFor0V R A u Dc hw1 h300 dvJ dvJBnd dvQ (by decide) (by decide) (by decide)
      (by decide) (by decide) jBody hjBody_nso (buildMergeCopyJCost w)
      (mgCopyJGe174 w) om r2 deg hw2_lt h2_q
      (mgHalfLt hw1 (lt_of_le_of_lt hDegLe hDeg_half)) InvJ hfrJ hinitJ hloJ hstepJ
      (mgHeadL hbud0)
  rcases hI0 with ⟨_, _, _, w3_hp, w3_a2, w3_rows, w3_fr⟩
  rw [Nat.sub_zero] at w3_hp w3_a2
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm ev1 (hMemStmt_seq_eq hw1 hw1_lt ev2 ev3),
    mgTailL hbud0 hr3, w3_hp, w3_a2,
    fun j => w3_rows j (by rw [Nat.sub_zero]; exact j.isLt),
    fun x hx hn r1' => (w3_fr x hx (mgSubMem (by decide) hn) r1').trans
      (hfr02 x hx (mgSubMem (by decide) hn))⟩

lemma finPrefixTake_eq_list_take_sum {α : Type*} {L : List α} (w : α → ℕ) :
    ∀ k, k ≤ L.length →
      finPrefixTake (fun q : Fin L.length => w (L[q.val]'q.isLt)) k =
        ((L.take k).map w).sum
  | 0, _ => by simp [finPrefixTake_zero]
  | k + 1, hk => by
    have hlt : k < L.length := hk
    rw [finPrefixTake_succ _ hlt, List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, finPrefixTake_eq_list_take_sum w k (by omega)]

lemma list_flatten_finRange_take_map_sum {α : Type*} {n : ℕ}
    (segs : Fin n → List α) (w : α → ℕ) :
    ∀ (i m : ℕ) (hi : i < n), m ≤ (segs ⟨i, hi⟩).length →
      ((((List.finRange n).map fun i' => segs i').flatten.take
          (finPrefixTake (fun i' => (segs i').length) i + m)).map w).sum =
        finPrefixTake (fun i' => ((segs i').map w).sum) i +
          (((segs ⟨i, hi⟩).take m).map w).sum := by
  intro i m hi hm
  have htake_pref : ∀ r (hr : r ≤ n),
      (((List.finRange r).map fun a => segs ⟨a.val, by omega⟩).flatten.map w).sum =
        finPrefixTake (fun i' => ((segs i').map w).sum) r := by
    intro r
    induction r with
    | zero => intro _; rw [finPrefixTake_zero]; simp
    | succ r ih =>
      intro hr
      rw [list_flatMap_finRange_take segs (by omega), List.map_append, List.sum_append,
        ih (by omega), finPrefixTake_succ _ (by omega)]
  have hlen_pref : ((List.finRange i).map fun a => segs ⟨a.val, by omega⟩).flatten.length =
      finPrefixTake (fun i' => (segs i').length) i :=
    list_flatten_finRange_len segs i (by omega)
  have hdecomp : ((List.finRange n).map fun i' => segs i').flatten =
      ((List.finRange i).map fun a => segs ⟨a.val, by omega⟩).flatten ++
        (segs ⟨i, hi⟩ ++
          ((List.finRange (n - (i + 1))).map fun a => segs ⟨i + 1 + a.val, by omega⟩).flatten) := by
    have hsplit : List.finRange n =
        (List.finRange i).map (fun a => (⟨a.val, by omega⟩ : Fin n)) ++
          (⟨i, hi⟩ :: (List.finRange (n - (i + 1))).map (fun a => ⟨i + 1 + a.val, by omega⟩)) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 _
        rw [List.getElem_finRange]
        by_cases hk_i : k < i
        · rw [List.getElem_append_left (by simp [hk_i])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange]
          by_cases hk_eq : k = i
          · subst hk_eq; simp
          · have hsub : k - i = (k - (i + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
            exact Fin.ext (by change k = i + 1 + (k - (i + 1)); omega)
    rw [hsplit, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.map_map, List.map_map]
    rfl
  rw [hdecomp, ← hlen_pref, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ m), Nat.add_sub_cancel_left,
    List.take_append_of_le_length hm, List.map_append, List.sum_append,
    htake_pref i (by omega)]

lemma mergeIntList_finPrefixOff_eq {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w') (w' : P')
    (i : Fin (children w').length) (j : Fin (S.outDeg ((children w')[i.val]'i.isLt).1))
    (hpi : π (sh.src (S.outSlots ((children w')[i.val]'i.isLt).1 j).1) =
      π (sh.dst (S.outSlots ((children w')[i.val]'i.isLt).1 j).1)) :
    let v := (children w')[i.val]'i.isLt
    let e0 := (S.outSlots v.1 j).1
    let intL := mergeIntList S π children w'
    let k := (listMemEquiv intL (mergeIntList_nodup S π children hnd w')
      (mergeIntList_mem S π children hcomp w')).symm
          ⟨⟨e0, hpi⟩, (congrArg π (S.outSlots v.1 j).2).trans v.2⟩
    let cellWid : ∀ i' : Fin (children w').length,
        Fin (S.outDeg ((children w')[i'.val]'i'.isLt).1) → ℕ := fun i' j' =>
      let e' := (S.outSlots ((children w')[i'.val]'i'.isLt).1 j').1
      if π (sh.src e') = π (sh.dst e') then sh.b e' else 0
    let vertSum : Fin (children w').length → ℕ := fun i' =>
      ∑ j' : Fin (S.outDeg ((children w')[i'.val]'i'.isLt).1), cellWid i' j'
    finPrefixOff (fun k' : Fin intL.length => sh.b (intL[k'.val]'k'.isLt).1.1) k =
      finPrefixTake vertSum i.val + finPrefixTake (cellWid i) j.val := by
  intro v e0 intL k cellWid vertSum
  let segsInt : Fin (children w').length →
      List {e : sh.dummy.IntArc π // π (sh.src e.1) = w'} := fun i' =>
    let v' := (children w')[i'.val]'i'.isLt
    (List.finRange (S.outDeg v'.1)).filterMap fun j' =>
      let e' := S.outSlots v'.1 j'
      if h : π (sh.src e'.1) = π (sh.dst e'.1) then
        some ⟨⟨e'.1, h⟩, (congrArg π e'.2).trans v'.2⟩
      else none
  have hintL_eq : intL =
      ((List.finRange (children w').length).map fun i' => segsInt i').flatten :=
    list_flatMap_eq_flatten_map segsInt _
  let jP : Fin (S.outDeg v.1) → Prop := fun j' =>
    π (sh.src (S.outSlots v.1 j').1) = π (sh.dst (S.outSlots v.1 j').1)
  let jF : Fin (S.outDeg v.1) → sh.Arc := fun j' => (S.outSlots v.1 j').1
  let segsArc : Fin (children w').length → List sh.Arc := fun i' =>
    let v' := (children w')[i'.val]'i'.isLt
    listFilterMapPrefix
      (fun j' : Fin (S.outDeg v'.1) =>
        π (sh.src (S.outSlots v'.1 j').1) = π (sh.dst (S.outSlots v'.1 j').1))
      (fun j' => (S.outSlots v'.1 j').1) (S.outDeg v'.1)
  have hsegs_eq : ∀ i' : Fin (children w').length,
      (segsInt i').map (fun z => (z.1.1 : sh.Arc)) = segsArc i' := fun i' => by
    dsimp only [segsInt, segsArc]
    rw [listFilterMapPrefix_full, List.map_filterMap]
    congr 1; funext j'
    split_ifs <;> rfl
  let intArcs : List sh.Arc := intL.map (fun z => z.1.1)
  have hmap_intL : intArcs =
      ((List.finRange (children w').length).map fun i' => segsArc i').flatten := by
    dsimp only [intArcs]
    rw [hintL_eq, List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun i' _ => hsegs_eq i'
  have hnd_arcs : intArcs.Nodup :=
    (mergeIntList_nodup S π children hnd w').map_on fun _ _ _ _ heq =>
      Subtype.ext (Subtype.ext heq)
  let m0 := (listFilterMapPrefix jP jF j.val).length
  have hsucc_len : (listFilterMapPrefix jP jF (j.val + 1)).length = m0 + 1 := by
    dsimp only [listFilterMapPrefix, m0]
    rw [dif_pos j.isLt, if_pos hpi, List.length_append, List.length_singleton]
  have hm0_lt : m0 < (segsArc i).length := by
    have h1 := mgLfmpLenMono jP jF (show j.val + 1 ≤ S.outDeg v.1 from j.isLt)
    rw [hsucc_len] at h1
    exact h1
  have hget_m0 : (segsArc i)[m0]'hm0_lt = e0 := by
    have htk : (listFilterMapPrefix jP jF (S.outDeg v.1)).take (m0 + 1) =
        listFilterMapPrefix jP jF (j.val + 1) := by
      rw [← hsucc_len]
      by_cases heq : j.val + 1 = S.outDeg v.1
      · rw [heq, List.take_length]
      · exact listFilterMapPrefix_take_succ_of_pos jP jF (S.outDeg v.1) le_rfl (j.val + 1)
          (Nat.lt_of_le_of_ne j.isLt heq)
    have hm0_tk : m0 < ((listFilterMapPrefix jP jF (S.outDeg v.1)).take (m0 + 1)).length := by
      rw [htk, hsucc_len]; exact Nat.lt_succ_self m0
    have h1 : ((listFilterMapPrefix jP jF (S.outDeg v.1)).take (m0 + 1))[m0]'hm0_tk =
        (segsArc i)[m0]'hm0_lt := List.getElem_take
    rw [← h1, mgGetEq htk hm0_tk (by rw [hsucc_len]; exact Nat.lt_succ_self m0)]
    exact listFilterMapPrefix_getElem_of_pos jP jF j.isLt hpi
  have hlen_arcs : intArcs.length =
      finPrefixTake (fun i' => (segsArc i').length) (children w').length := by
    rw [hmap_intL]; exact list_flatten_finRange_len segsArc (children w').length le_rfl
  let q := finPrefixTake (fun i' => (segsArc i').length) i.val + m0
  have hq_pref : q < finPrefixTake (fun i' => (segsArc i').length) (children w').length := by
    rw [finPrefixTake_full]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hm0_lt _)
      (finPrefixTake_add_le (fun i' => (segsArc i').length) i)
  have hq_lt : q < intArcs.length := hlen_arcs.symm ▸ hq_pref
  have hget_q : intArcs[q]'hq_lt = e0 := by
    have hq_lt' : q <
        ((List.finRange (children w').length).map fun i' => segsArc i').flatten.length :=
      hmap_intL ▸ hq_lt
    rw [mgGetEq hmap_intL hq_lt hq_lt']
    exact (list_flatten_finRange_getElem segsArc (children w').length le_rfl q hq_pref
      i.val i.isLt m0 hm0_lt rfl).trans hget_m0
  have hap : intL[k.val]'k.isLt = ⟨⟨e0, hpi⟩, (congrArg π (S.outSlots v.1 j).2).trans v.2⟩ :=
    (listMemEquiv intL (mergeIntList_nodup S π children hnd w')
      (mergeIntList_mem S π children hcomp w')).apply_symm_apply _
  have hk_lt : k.val < intArcs.length := by dsimp only [intArcs]; rw [List.length_map]; exact k.isLt
  have hget_k : intArcs[k.val]'hk_lt = e0 := by
    dsimp only [intArcs]; rw [List.getElem_map, hap]
  have hkq : k.val = q :=
    congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_arcs
      (a₁ := ⟨k.val, hk_lt⟩) (a₂ := ⟨q, hq_lt⟩) (hget_k.trans hget_q.symm))
  rw [← finPrefixTake_eq_finPrefixOff,
    finPrefixTake_eq_list_take_sum (L := intL) (fun z => sh.b z.1.1) k.val k.isLt.le, hkq]
  have hsum_take : ((intL.take q).map (fun z => sh.b z.1.1)).sum =
      ((intArcs.take q).map sh.b).sum := by
    dsimp only [intArcs]; rw [← List.map_take, List.map_map]; rfl
  rw [hsum_take, hmap_intL,
    list_flatten_finRange_take_map_sum segsArc sh.b i.val m0 i.isLt hm0_lt.le]
  have htake_seg : (segsArc i).take m0 = listFilterMapPrefix jP jF j.val :=
    listFilterMapPrefix_take_succ_of_pos jP jF (S.outDeg v.1) le_rfl j.val j.isLt
  have hsub1 : (fun i' : Fin (children w').length => ((segsArc i').map sh.b).sum) = vertSum := by
    funext i'
    dsimp only [segsArc, vertSum, cellWid]
    rw [listFilterMapPrefix_map_sum _ _ _ _ le_rfl, finPrefixTake_full]
  have hsub2 : (((segsArc i).take m0).map sh.b).sum = finPrefixTake (cellWid i) j.val := by
    rw [htake_seg, listFilterMapPrefix_map_sum jP jF sh.b j.val j.isLt.le]
  rw [hsub1, hsub2]

lemma mergeFilterFlat_eq_map {sh : FGShape} (S : CanonSlots sh)
    {P' : Type} [Fintype P'] [DecidableEq P'] (π : sh.Pos → P')
    (children : ∀ w', List {v : sh.Pos // π v = w'})
    (hnd : ∀ w', (children w').Nodup) (hcomp : ∀ w' v, v ∈ children w')
    {numA numW : ℕ} (cA : Fin numA ≃ sh.Arc) (cW : Fin numW ≃ P') (w' : P') :
    let psFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.src (cA e)))).val
    let pdFn : Fin numA → ℕ := fun e => (cW.symm (π (sh.dst (cA e)))).val
    let cA' := mergeExtArcEquiv cA cW π
    let extIdxFn : Fin numA → ℕ := fun e =>
      if h : π (sh.src (cA e)) ≠ π (sh.dst (cA e)) then (cA'.symm ⟨cA e, h⟩).val else 0
    let _S' := S.merge π children hnd hcomp
    let outFilt := ((List.finRange (children w').length).map fun i =>
      let v := (children w')[i.val]'i.isLt
      (List.finRange (S.outDeg v.1)).filterMap fun j =>
        let e := cA.symm (S.outSlots v.1 j).1
        if psFn e ≠ pdFn e then some (extIdxFn e) else none).flatten
    let inFilt := ((List.finRange (children w').length).map fun i =>
      let v := (children w')[i.val]'i.isLt
      (List.finRange (S.inDeg v.1)).filterMap fun j =>
        let e := cA.symm (S.inSlots v.1 j).1
        if psFn e ≠ pdFn e then some (extIdxFn e) else none).flatten
    outFilt = (mergeExtOutList S π children w').map (fun a => (cA'.symm a.1).val) ∧
    inFilt = (mergeExtInList S π children w').map (fun a => (cA'.symm a.1).val) := by
  intro psFn pdFn cA' extIdxFn _S' outFilt inFilt
  have hps_iff : ∀ e : Fin numA, psFn e ≠ pdFn e ↔ π (sh.src (cA e)) ≠ π (sh.dst (cA e)) :=
    fun e => by
      dsimp only [psFn, pdFn]
      exact ⟨fun h h1 => h (by rw [h1]), fun h h1 => h (cW.symm.injective (Fin.ext h1))⟩
  have hcell : ∀ (a : sh.Arc),
      (if psFn (cA.symm a) ≠ pdFn (cA.symm a) then some (extIdxFn (cA.symm a)) else none) =
      (if h : ¬ π (sh.src a) = π (sh.dst a) then some (cA'.symm ⟨a, h⟩).val else none) := by
    intro a
    by_cases h : π (sh.src a) = π (sh.dst a)
    · have h1 : ¬ psFn (cA.symm a) ≠ pdFn (cA.symm a) := by
        rw [hps_iff, cA.apply_symm_apply]; exact not_not.mpr h
      rw [if_neg h1, dif_neg (not_not.mpr h)]
    · have h2 : π (sh.src (cA (cA.symm a))) ≠ π (sh.dst (cA (cA.symm a))) := by
        rw [cA.apply_symm_apply]; exact h
      rw [if_pos ((hps_iff _).mpr h2), dif_pos h]
      dsimp only [extIdxFn]; rw [dif_pos h2]
      exact congrArg (fun z => some (cA'.symm z).val) (Subtype.ext (cA.apply_symm_apply a))
  constructor
  · dsimp only [outFilt, mergeExtOutList]
    rw [list_flatMap_eq_flatten_map, List.map_flatten, List.map_map]
    congr 1; refine List.map_congr_left fun i _ => ?_
    dsimp only [Function.comp_def]; rw [List.map_filterMap]
    congr 1; funext j
    rw [hcell (S.outSlots ((children w')[i.val]'i.isLt).1 j).1]
    dsimp only; split_ifs <;> rfl
  · dsimp only [inFilt, mergeExtInList]
    rw [list_flatMap_eq_flatten_map, List.map_flatten, List.map_map]
    congr 1; refine List.map_congr_left fun i _ => ?_
    dsimp only [Function.comp_def]; rw [List.map_filterMap]
    congr 1; funext j
    rw [hcell (S.inSlots ((children w')[i.val]'i.isLt).1 j).1]
    dsimp only; split_ifs <;> rfl

lemma hMemStmt_mSeqList_append {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (l₁ l₂ : List MemStmt) {wm om wm1 om1 wm2 om2 rem rem1 rem2},
      (∀ a, wm a < 2 ^ w) →
      evalMemStmt w R A u Dc (mSeqList l₁) wm om rem = some (wm1, om1, rem1) →
      evalMemStmt w R A u Dc (mSeqList l₂) wm1 om1 rem1 = some (wm2, om2, rem2) →
      evalMemStmt w R A u Dc (mSeqList (l₁ ++ l₂)) wm om rem = some (wm2, om2, rem2)
  | [], l₂, _, _, _, _, _, _, _, _, _, _, h1, h2 => by
    simp only [mSeqList, evalMemStmt, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩; exact h2
  | s :: ss, l₂, wm, om, wm1, om1, wm2, om2, rem, rem1, rem2, hwm, h1, h2 => by
    cases ss with
    | nil =>
      simp only [mSeqList] at h1
      exact hMemStmt_mSeqList_cons hw s l₂ wm om wm1 om1 wm2 om2 rem rem1 rem2 hwm h1 h2
    | cons t ts =>
      rw [List.cons_append]
      change evalMemStmt w R A u Dc (.seq s (mSeqList (t :: ts))) wm om rem =
        some (wm1, om1, rem1) at h1
      rw [evalMemStmt] at h1
      cases hs : evalMemStmt w R A u Dc s wm om rem with
      | none => rw [hs] at h1; cases h1
      | some res =>
        rcases res with ⟨wm', om', rem'⟩
        rw [hs] at h1
        dsimp only at h1
        split_ifs at h1 with hle
        have hwm' := (evalMemStmt_props w R A u Dc hw rem s wm om wm' om' rem' hs hwm).2
        have hrest := hMemStmt_mSeqList_append hw (t :: ts) l₂ hwm' h1 h2
        rw [List.cons_append] at hrest
        exact hMemStmt_seq_eq hw hwm hs hrest

end MemStmtDiag

end Superlinear.CompressionBridge
