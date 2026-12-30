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

public import Superlinear.ComputationBridge.DiagRAMPart2

/-!
# Diagonalization RAM (`diagH`) and Job-Stream Subroutines (`MiniVM`) — Part 3

Implements `diagCheckJobStreamWith`, `diagHWithOracle`, and the parameterized library assembly
`diagLibOf`, `diagOffsOf`, `codeExtends_base_diagLibOf`, and `diagSpecs_diagLibOf`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.DiagRAMSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines WordRAM

section DiagPureLocal
private theorem ite_congr_dec {α : Sort*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : @ite α p dp a b = @ite α q dq a b := by
  cases dp with
  | isTrue hp => cases dq with | isTrue _ => rfl | isFalse hq => exact absurd (h.mp hp) hq
  | isFalse hp => cases dq with | isTrue hq => exact absurd (h.mpr hq) hp | isFalse _ => rfl

private theorem readFinBE_lt_two_pow {k : ℕ} (x : Fin k → Bool) (len off : ℕ) :
    readFinBE x len off < 2 ^ len := CoreSubroutines.readBigEndian_lt_two_pow _ _ _

private theorem mutFrameInv_with_pc {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ : ℕ} {s : MiniState} (p : ℕ)
    (h : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ { s with pc := p } :=
  ⟨miniFrameOk_with_pc p h.1, h.2.1, h.2.2⟩

private theorem arrOk_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState} {ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) (ha : ArrOk cfg s0.mem ptr xs) :
    ArrOk cfg s1.mem ptr xs := by
  refine ⟨le_trans ha.1 hfr.1, ha.2.1, fun j hj => ?_⟩
  have h1 := ha.2.2 j hj
  have hlen0 := ha.1
  have hlt : ptr + j < s0.mem.length := by omega
  have hg := hfr.2 (ptr + j) hlt (fun h => h) h1.1
  refine ⟨h1.1, ?_, h1.2.2⟩
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact h1.2.1

private theorem arrOk_frameDisj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    {ptr : ℕ} {xs : List ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1)
    (hdisj : ∀ j, j < xs.length → ¬ Mut (ptr + j))
    (ha : ArrOk cfg s0.mem ptr xs) :
    ArrOk cfg s1.mem ptr xs := by
  refine ⟨le_trans ha.1 hfr.1, ha.2.1, fun j hj => ?_⟩
  have h1 := ha.2.2 j hj
  have hlen0 := ha.1
  have hlt : ptr + j < s0.mem.length := by omega
  have hg := hfr.2 (ptr + j) hlt (hdisj j hj) h1.1
  refine ⟨h1.1, ?_, h1.2.2⟩
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact h1.2.1

private theorem mutFrameInv_mono_delta {cfg : MiniCfg} {Mut OrigMut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {env : Fin K → ℕ}
    {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState} (hle : Δ1 ≤ Δ2)
    (hf : MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ1 s) :
    MutFrameInv cfg Mut OrigMut dataBits witBits fp K s0 env vs cs Δ2 s :=
  ⟨hf.1, hf.2.1, le_trans hf.2.2 (Nat.add_le_add_left hle _)⟩
private theorem oAd : isMiniBinOp .add := by simp [isMiniBinOp]
private theorem oSb : isMiniBinOp .sub := by simp [isMiniBinOp]
private theorem oMl : isMiniBinOp .mul := by simp [isMiniBinOp]
private theorem oDv : isMiniBinOp .div := by simp [isMiniBinOp]
private theorem oMd : isMiniBinOp .mod := by simp [isMiniBinOp]
private theorem oBa : isMiniBinOp .band := by simp [isMiniBinOp]
private theorem oBx : isMiniBinOp .bxor := by simp [isMiniBinOp]
private theorem oSl : isMiniBinOp .shl := by simp [isMiniBinOp]
private theorem oSr : isMiniBinOp .shr := by simp [isMiniBinOp]
private theorem oLt : isMiniBinOp .lt := by simp [isMiniBinOp]
private theorem oEq : isMiniBinOp .eq := by simp [isMiniBinOp]
private theorem cW {cfg : MiniCfg} {k : ℕ} (hk : k < 32) : k < 2 ^ cfg.W :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide : 0 < 2) cfg.hW5)
private theorem cWp {cfg : MiniCfg} {e : ℕ} (he : e < cfg.W) : 2 ^ e < 2 ^ cfg.W :=
  Nat.pow_lt_pow_right (by decide) he
private theorem cWm {cfg : MiniCfg} {s : MiniState} {k : ℕ} (hl : s.mem.length ≤ cfg.maxMem)
    (hk : k < s.mem.length) : k < 2 ^ cfg.W := lt_trans hk (lt_of_le_of_lt hl cfg.hMaxW)
private theorem cWml {cfg : MiniCfg} {s : MiniState} {k : ℕ} (hl : s.mem.length ≤ cfg.maxMem)
    (hk : k ≤ s.mem.length) : k < 2 ^ cfg.W := lt_of_le_of_lt hk (lt_of_le_of_lt hl cfg.hMaxW)
private theorem cW0 {cfg : MiniCfg} : (0 : ℕ) < 2 ^ cfg.W := cW (k := 0) (by decide)
private theorem cW1 {cfg : MiniCfg} : (1 : ℕ) < 2 ^ cfg.W := cW (k := 1) (by decide)
private theorem cW2 {cfg : MiniCfg} : (2 : ℕ) < 2 ^ cfg.W := cW (by decide)
private theorem cW_le1 {cfg : MiniCfg} {x : ℕ} (hx : x ≤ 1) : x < 2 ^ cfg.W :=
  lt_trans (lt_of_le_of_lt hx (by decide : 1 < 2)) cW2
private theorem mul_le1 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := Nat.mul_le_mul ha hb
private theorem ite01_le1 (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> decide
private abbrev MF (cfg : MiniCfg) (d w : ℕ → Bool) (Mut : ℕ → Prop) (fp K : ℕ)
    (s0 : MiniState) (env : Fin K → ℕ) (vs cs : List ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  MutFrameInv cfg Mut (fun _ => False) d w fp K s0 env vs cs Δ s
private abbrev Mk (lib : List MiniInstr) (cfg : MiniCfg) (d w : ℕ → Bool)
    (prog : List MiniInstr) (P Q : MiniState → Prop) (T : ℕ) : Prop :=
  MiniStateOk lib prog cfg d w P Q T
private theorem mfEq {cfg : MiniCfg} {d w : ℕ → Bool} {Mut : ℕ → Prop} {fp K : ℕ}
    {s0 : MiniState} {e1 e2 : Fin K → ℕ} {vs cs : List ℕ} {Δ : ℕ} {s : MiniState}
    (h : ∀ x : Fin K, e1 x = e2 x) :
    MF cfg d w Mut fp K s0 e1 vs cs Δ s → MF cfg d w Mut fp K s0 e2 vs cs Δ s := by
  rw [funext h]; exact id
private theorem mfEqM {cfg : MiniCfg} {d w : ℕ → Bool} {Mut : ℕ → Prop} {fp K : ℕ}
    {s0 : MiniState} {e1 e2 : Fin K → ℕ} {vs cs : List ℕ} {Δ1 Δ2 : ℕ} {s : MiniState}
    (hΔ : Δ1 ≤ Δ2) (h : ∀ x : Fin K, e1 x = e2 x) :
    MF cfg d w Mut fp K s0 e1 vs cs Δ1 s → MF cfg d w Mut fp K s0 e2 vs cs Δ2 s := by
  rw [funext h]; exact mutFrameInv_mono_delta hΔ
private theorem mOkT {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {p : List MiniInstr} {P Q : MiniState → Prop} {t1 t2 : ℕ}
    (ht : t1 ≤ t2) (h : Mk lib cfg d w p P Q t1) : Mk lib cfg d w p P Q t2 :=
  miniStateOk_mono (fun _ x => x) (fun _ x => x) ht h
private theorem mOkS {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {p1 p2 : List MiniInstr} {P M Q : MiniState → Prop} {t1 t2 t : ℕ}
    (ht : t1 + t2 ≤ t) (h1 : Mk lib cfg d w p1 P M t1) (h2 : Mk lib cfg d w p2 M Q t2) :
    Mk lib cfg d w (seqMini p1 p2) P Q t :=
  miniStateOk_mono (fun _ x => x) (fun _ x => x) ht (miniStateOk_seq h1 h2)
private theorem memFrame_getD {cfg : MiniCfg} {Ex : ℕ → Prop} {s s' : MiniState} {a : ℕ}
    (hfr : MemFrame cfg.M Ex s s') (ha : a < s.mem.length) (hne : ¬ Ex a) (hM : a ≠ cfg.M) :
    s'.mem.getD a 0 = s.mem.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hfr.2 a ha hne hM, ← List.getD_eq_getElem?_getD]
private theorem dgSeq2_seq {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {a b c : List MiniInstr} {P M Q : MiniState → Prop} {t1 t2 : ℕ}
    (h1 : Mk lib cfg d w (dgSeqs [a, b]) P M t1) (h2 : Mk lib cfg d w c M Q t2) :
    Mk lib cfg d w (seqMini a (seqMini b c)) P Q (t1 + t2) :=
  dgSeqMini_assoc a b c ▸ miniStateOk_seq h1 h2
private theorem dgSeqs_seq {lib : List MiniInstr} {cfg : MiniCfg} {d w : ℕ → Bool}
    {xs ys : List (List MiniInstr)} {P M Q : MiniState → Prop} {t1 t2 : ℕ}
    (hx : xs ≠ []) (hy : ys ≠ []) (h1 : Mk lib cfg d w (dgSeqs xs) P M t1)
    (h2 : Mk lib cfg d w (dgSeqs ys) M Q t2) :
    Mk lib cfg d w (dgSeqs (xs ++ ys)) P Q (t1 + t2) :=
  (dgSeqs_append xs ys hx hy).symm ▸ miniStateOk_seq h1 h2
private theorem ite_self01 {p : Prop} {d : Decidable p} :
    @ite ℕ p d 1 0 = if @ite ℕ p d 1 0 = 1 then 1 else 0 := by cases d <;> rfl
end DiagPureLocal

section DiagOracleAndVerifier
/-! ### 16. `diagCheckJobStreamWith` -/
theorem checkJobStreamWith_congr (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k totBits : ℕ) {f g : ℕ → Bool} (hfg : ∀ j, j < totBits → f j = g j) :
    ∀ pos remFuel, checkJobStreamWith qOracle w k f totBits pos remFuel =
      checkJobStreamWith qOracle w k g totBits pos remFuel := by
  intro pos remFuel; induction remFuel generalizing pos with | zero => rfl | succ rem' ih =>
  dsimp only [checkJobStreamWith]; by_cases hEq : pos = totBits; · simp [hEq]
  by_cases hLt : pos < totBits
  · simp only [if_neg hEq, if_pos hLt, hfg pos hLt]; by_cases hG : g pos = false
    · simp only [hG, ↓reduceIte]; rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact ⟨fun h d hd => by rw [← hfg (pos + d) (by omega)]; exact h d hd,
        fun h d hd => by rw [hfg (pos + d) (by omega)]; exact h d hd⟩
    · rw [if_neg hG, if_neg hG]; by_cases hW : pos + 1 + w ≤ totBits
      · simp only [if_pos hW]
        have hBE' : readBigEndian w f (pos + 1) = readBigEndian w g (pos + 1) := by
          have hlen : ∀ m off, off + m ≤ totBits →
              readBigEndian m f off = readBigEndian m g off := by
            intro m; induction m with | zero => intro _ _; rfl | succ m' ihm =>
              intro off hm; rw [readBigEndian_step_add, readBigEndian_step_add, ihm off (by omega),
                hfg (off + m') (by omega)]
          exact hlen w (pos + 1) hW
        rw [hBE']
        by_cases hLen : readBigEndian w g (pos + 1) ≤ k ∧
            pos + 1 + w + readBigEndian w g (pos + 1) ≤ totBits
        · simp only [if_pos hLen]
          have hJob : (fun j : Fin k => if j.val < readBigEndian w g (pos + 1) then
                f (pos + 1 + w + j.val) else false) = fun j : Fin k =>
                if j.val < readBigEndian w g (pos + 1) then g (pos + 1 + w + j.val) else false := by
            funext j; split_ifs with hj
            · exact hfg (pos + 1 + w + j.val) (by omega)
            · rfl
          rw [hJob, ih (pos + 1 + w + readBigEndian w g (pos + 1))]
        · simp [hLen]
      · simp [hW]
  · simp [hEq, hLt]
def diagJSFail : List MiniInstr := dgSets (K := 14) [(6, .const 0), (7, .const 1)]
def diagJSZero : List MiniInstr := dgSeqs [
  dgProdLoopCode (K := 14) 6 5 2 (.bin .eq (.load (.bin .add (.var 3) (.var 5))) (.const 0)),
  dgSet (7 : Fin 14) (.const 1)]
def diagJSRdLen : List MiniInstr := dgSeqs [
  dgSets (K := 14) [(8, .const 0), (9, .const 0), (12, .bin .add (.var 5) (.const 1))],
  whileMini (((MiniExpr.bin .lt (.var 9) (.var 0) : MiniExpr 14)).compile 0) (dgSeqs [
    dgSet (8 : Fin 14) (.bin .add (.bin .mul (.const 2) (.var 8)) (.load
      (.bin .add (.var 3) (.var 12)))),
    dgSets (K := 14) [(12, .bin .add (.var 12) (.const 1)), (9, .bin .add (.var 9) (.const 1))]])]
def diagJSCopyJob : List MiniInstr := dgSeqs [ dgSet (9 : Fin 14) (.const 0),
  whileMini (((MiniExpr.bin .lt (.var 9) (.var 1) : MiniExpr 14)).compile 0) (dgSeqs [
    seqMini (((MiniExpr.bin .lt (.var 9) (.var 8) : MiniExpr 14)).compile 0)
      (ifJzMini (dgStore (K := 14) (.bin .add (.var 10) (.var 9)) (.const 0))
        (dgStore (K := 14) (.bin .add (.var 10) (.var 9))
          (.load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))))),
    dgSet (9 : Fin 14) (.bin .add (.var 9) (.const 1))])]
def diagJSRunJob (oracleOff : ℕ) : List MiniInstr := dgSeqs [
  diagJSCopyJob, dgCall oracleOff (11 : Fin 14) [.var 4, .var 10, .var 1],
  dgSet (6 : Fin 14) (.bin .mul (.var 6) (.var 11)),
  dgSets (K := 14) [(7, .bin .eq (.var 6) (.const 0)), (5, .bin .add (.var 12) (.var 8))]]
def diagJSCondLen : MiniExpr 14 := .bin .mul
  (.bin .lt (.var 8) (.bin .add (.var 1) (.const 1)))
  (.bin .lt (.var 8) (.bin .sub (.bin .add (.var 2) (.const 1)) (.var 12)))
def diagJSLenOk (oracleOff : ℕ) : List MiniInstr :=
  seqMini (diagJSCondLen.compile 0) (ifJzMini diagJSFail (diagJSRunJob oracleOff))
def diagJSNz (oracleOff : ℕ) : List MiniInstr :=
  seqMini ((MiniExpr.bin .lt (.bin .add (.var 5) (.var 0)) (.var 2) : MiniExpr 14).compile 0)
    (ifJzMini diagJSFail (dgSeqs [diagJSRdLen, diagJSLenOk oracleOff]))
def diagJSLoopBody (oracleOff : ℕ) : List MiniInstr :=
  seqMini ((MiniExpr.load (.bin .add (.var 3) (.var 5)) : MiniExpr 14).compile 0)
    (ifJzMini diagJSZero (diagJSNz oracleOff))
def diagCheckJobStreamWithBody (oracleOff : ℕ) : List MiniInstr := dgSeqs [
  dgAlloc (10 : Fin 14) (.var 1), dgSets (K := 14) [(5, .const 0), (6, .const 1), (7, .const 0)],
  whileMini ((MiniExpr.bin .mul (.bin .lt (.var 5) (.var 2))
      (.bin .eq (.var 7) (.const 0)) : MiniExpr 14).compile 0) (diagJSLoopBody oracleOff),
  seqMini ((MiniExpr.var 6 : MiniExpr 14).compile 0) freeFrameProg]
def diagCheckJobStreamWithCode (oracleOff : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 5 14) (diagCheckJobStreamWithBody oracleOff)
def diagJobIterMem (w k maxOMem : ℕ) : ℕ := k * 120 + w * 110 + maxOMem + 450
def diagCheckJobStreamBodyMem (w k totBits maxOMem : ℕ) : ℕ :=
  k + (totBits + 1) * diagJobIterMem w k maxOMem + totBits * 120 + 500
def diagJobIterTime (w k totBits maxOTime : ℕ) : ℕ :=
  w * 60 + k * 70 + totBits * 55 + maxOTime + 420
def diagCheckJobStreamBodyTime (w k totBits maxOTime : ℕ) : ℕ :=
  (totBits + 2) * diagJobIterTime w k totBits maxOTime + 200
def diagCheckJobStreamMem (w k totBits maxOMem : ℕ) : ℕ :=
  14 + 4 + 14 * 5 + diagCheckJobStreamBodyMem w k totBits maxOMem
def diagCheckJobStreamTime (w k totBits maxOTime : ℕ) : ℕ :=
  2 + 6 * 5 + diagCheckJobStreamBodyTime w k totBits maxOTime
def diagJobStreamEnv (w k totBits outPtr ctx pos ok done len idx jobPtr rd bPos tmp : ℕ) :
    Fin 14 → ℕ
  | ⟨0, _⟩ => w | ⟨1, _⟩ => k | ⟨2, _⟩ => totBits | ⟨3, _⟩ => outPtr
  | ⟨4, _⟩ => ctx | ⟨5, _⟩ => pos | ⟨6, _⟩ => ok | ⟨7, _⟩ => done
  | ⟨8, _⟩ => len | ⟨9, _⟩ => idx | ⟨10, _⟩ => jobPtr | ⟨11, _⟩ => rd
  | ⟨12, _⟩ => bPos | ⟨13, _⟩ => tmp
def DiagCheckJobStreamPre (cfg : MiniCfg) (CtxOk : List ℕ → ℕ → Prop) (m0 args : List ℕ) : Prop :=
  ∃ (w k totBits outBufPtr oracleCtx : ℕ) (outBits : ℕ → Bool),
    args = [w, k, totBits, outBufPtr, oracleCtx] ∧
    1 ≤ w ∧ 2 ^ w < 2 ^ cfg.W ∧ k + 1 < 2 ^ cfg.W ∧ totBits + w + 2 < 2 ^ cfg.W ∧
    BoolArrOk cfg m0 outBufPtr totBits outBits ∧ CtxOk m0 oracleCtx
def DiagCheckJobStreamPost (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (m0 args res : List ℕ) : Prop :=
  ∃ w k totBits outBufPtr oracleCtx, args = [w, k, totBits, outBufPtr, oracleCtx] ∧
    res = [if checkJobStreamWith qOracle w k (fun j => m0.getD (outBufPtr + j) 0 == 1)
      totBits 0 (totBits + 1) then 1 else 0]
private theorem diagJS_baLtW {cfg : MiniCfg} {m : List ℕ} {ptr n q : ℕ} {f : ℕ → Bool}
    (h : BoolArrOk cfg m ptr n f) (hq : q ≤ n) : ptr + q < 2 ^ cfg.W := by
  have h1 := h.2.1; simp only [List.length_map, List.length_range] at h1
  exact lt_of_le_of_lt (by omega) h1
private theorem diagJS_baFr {cfg : MiniCfg} {s s' : MiniState} {outPtr totBits fp : ℕ}
    {outBits : ℕ → Bool} (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s') (hOutFp : ∀ j,
      j < totBits → outPtr + j < fp) (h : BoolArrOk cfg s.mem outPtr totBits outBits) :
    BoolArrOk cfg s'.mem outPtr totBits outBits :=
  boolArrOk_frameDisj hfr (fun j hj => by have := hOutFp j hj; omega) h
private theorem diagJS_sets_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Extra : MiniState → Prop} (pairs : List (Fin 14 × MiniExpr 14)) (env env' : Fin 14 → ℕ)
    (Δ maxT : ℕ)
    (hEx : ∀ s s', Extra s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' → Extra s')
    (hPre : ∀ s, Extra s → MF cfg dataBits witBits Mut fp 14 s0 env vs cs Δ s →
      dgSetsSafe cfg witBits fp s.mem env pairs ∧
      s0.mem.length + Δ + dgSetsMem pairs + 14 ≤ cfg.maxMem ∧
      dgSetsEval cfg witBits s.mem env pairs = env') (hT : dgSetsTime pairs ≤ maxT) :
    Mk lib cfg dataBits witBits (dgSets pairs) (fun s => Extra s ∧
        MF cfg dataBits witBits Mut fp 14 s0 env vs cs Δ s) (fun s => Extra s ∧
        MF cfg dataBits witBits Mut fp 14 s0 env' vs cs
          (Δ + dgSetsMem pairs) s) maxT := by
  intro c' he' o' ms' b' rm' hc' hr' hl' hp' ⟨hex, hmf⟩ hct'
  obtain ⟨hSafe, hMax, hEq⟩ := hPre ms' hex hmf
  exact miniStateOk_mono (fun _ h => h) (fun s ⟨hf', hex', _⟩ => ⟨hex', by rwa [hEq] at hf'⟩)
    hT (dgSets_ok (Extra := Extra) pairs hEx hSafe hMax) he' hc' hr' hl' hp'
    ⟨hmf, hex, le_rfl, fun _ _ _ _ => rfl⟩ hct'
private theorem diagJS_zero_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp jobPtr w k totBits outPtr ctx pos0 len0 idx0 rd0 bPos0 tmp0
      ΔB1 ΔOut : ℕ} {s0 : MiniState} {vs cs : List ℕ} {outBits : ℕ → Bool}
    (hpos0 : pos0 < totBits) (hOutFp : ∀ j, j < totBits → outPtr + j < fp)
    (hMem : s0.mem.length + ΔB1 + (totBits - pos0) * 100 + 38 + 30 ≤ cfg.maxMem)
    (hΔ : ΔB1 + (totBits - pos0) * 100 + 38 ≤ ΔOut) :
    let MutJ : ℕ → Prop := fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)
    let Env := diagJobStreamEnv w k totBits outPtr ctx
    let okZ := if ∀ t, pos0 ≤ t → t < totBits → outBits t = false then 1 else 0
    Mk lib cfg dataBits witBits diagJSZero
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) vs cs ΔB1 s)
      (fun s => jobPtr + k ≤ s.mem.length ∧ MutFrameInv cfg MutJ (fun _ => False) dataBits witBits
        fp 14 s0 (Env totBits okZ 1 len0 idx0 jobPtr rd0 bPos0 tmp0) vs cs ΔOut s)
      (totBits * 50 + 60) := by
  intro MutJ Env okZ
  let Mf := fun env Δ' s => MF cfg dataBits witBits MutJ fp 14 s0 env vs cs Δ' s
  have hPL : Mk lib cfg dataBits witBits
      (dgProdLoopCode (K := 14) 6 5 2 (.bin .eq (.load (.bin .add (.var 3) (.var 5))) (.const 0)))
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) ΔB1 s)
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env totBits okZ 0 len0 idx0 jobPtr rd0 bPos0 tmp0)
          (ΔB1 + (totBits - pos0) * 100 + 18) s)
      ((totBits + 1) * 50) := by
    intro code
    exact miniStateOk_mono (fun _ ⟨hob, hjl, hmf⟩ => ⟨_, ⟨rfl, hob, hjl⟩, rfl, rfl,
      Nat.one_lt_two, hmf⟩)
      (fun s ⟨_, env1, ⟨rfl, hob, hjl⟩, hro, _, h5, hok6, hmf⟩ => by
        have h6Eq : env1 6 = okZ := by
          rw [hok6]
          have hiff : (∀ t, pos0 ≤ t → t < totBits → s.mem.getD (outPtr + t) 0 = 0) ↔
              ∀ t, pos0 ≤ t → t < totBits → outBits t = false := by
            refine ⟨fun h t h1 h2 => ?_,
              fun h t h1 h2 => by rw [(boolArrOk_get hob h2).2.2, h t h1 h2]; rfl⟩
            have ht0 := h t h1 h2; rw [(boolArrOk_get hob h2).2.2] at ht0
            cases hb : outBits t <;> [rfl; (rw [hb] at ht0; exact absurd ht0 (by decide))]
          dsimp only [Env, diagJobStreamEnv, okZ]; simp only [true_and, hiff]
        have he1 : env1 = Env totBits okZ 0 len0 idx0 jobPtr rd0 bPos0 tmp0 := by
          funext x; fin_cases x <;> first | exact h6Eq | exact h5 |
            exact hro _ (by decide) (by decide)
        rw [he1] at hmf; exact ⟨hjl, hmf⟩) le_rfl
      (dgProdLoop_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
    (okIdx := (6 : Fin 14)) (idx := 5) (limIdx := 2)
    (predE := .bin .eq (.load (.bin .add (.var 3) (.var 5))) (.const 0)) (by decide) (by decide)
    (by decide) (P := fun m env0 => env0 = Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0 ∧
      BoolArrOk cfg m outPtr totBits outBits ∧ jobPtr + k ≤ m.length)
    (test := fun m env0 t => m.getD (env0 3 + t) 0 = 0) (startVal := pos0) (limVal := totBits)
    (baseΔ := ΔB1) (iterΔ := 100) (stepTime := 39) (maxIter := totBits)
    (maxTotalTime := (totBits + 1) * 50) (by omega) (by omega) (by decide) (by decide)
    (by nlinarith) (by omega)
    (fun _ _ _ ⟨he0, hob, hjl⟩ hfr => ⟨he0, diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1⟩)
    (fun _ _ _ t _ ht ⟨he0, hob, _⟩ hfr => by
      have hb := boolArrOk_get hob ht
      have hg := hfr.2 (outPtr + t) hb.1 (by have := hOutFp t ht; omega) hb.2.1
      rw [he0, show Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0 3 = outPtr from rfl]
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD])
    (fun _ env _ t ht ⟨he0, hob, _⟩ _ hidx _ hro => by
      have e3 : env 3 = outPtr := by
        rw [hro 3 (by decide) (by decide), he0]; rfl
      have hb := boolArrOk_get hob (by omega : pos0 + t < totBits)
      have hw := diagJS_baLtW hob (by omega : pos0 + t ≤ totBits)
      refine ⟨⟨oEq, ⟨⟨oAd, trivial, trivial,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [e3, hidx]; exact hw⟩,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [e3, hidx]; exact hb.1,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [e3, hidx]; exact hb.2.1⟩,
        cW (by decide), trivial⟩,
        by simp only [MiniExpr.eval, miniBinEval, e3, hidx, he0]; rfl⟩))
  have hSet7 : Mk lib cfg dataBits witBits (dgSet (7 : Fin 14) (.const 1))
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env totBits okZ 0 len0 idx0 jobPtr rd0 bPos0 tmp0)
          (ΔB1 + (totBits - pos0) * 100 + 18) s)
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env totBits okZ 1 len0 idx0 jobPtr rd0 bPos0 tmp0) ΔOut s) 10 :=
    dgSet_ok (Δ := ΔB1 + (totBits - pos0) * 100 + 18) (Δ' := 20) (maxT := 10)
      (by decide) (by decide) (fun _ ⟨hjl, hmf⟩ => by
      have := hmf.2.2
      refine ⟨_, hmf, cW (by decide), by dsimp only [MiniExpr.memCost]; omega, fun _ hf' hfr => ?_⟩
      have heq : Function.update (Env totBits okZ 0 len0 idx0 jobPtr rd0 bPos0 tmp0) 7 1 =
          Env totBits okZ 1 len0 idx0 jobPtr rd0 bPos0 tmp0 := by funext x; fin_cases x <;> rfl
      dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
      exact ⟨le_trans hjl hfr.1, mutFrameInv_mono_delta (by omega) hf'⟩)
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by omega : (totBits + 1) * 50 + 10 ≤ totBits * 50 + 60) (miniStateOk_seq hPL hSet7)
private theorem diagJS_rdLen_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp jobPtr w k totBits outPtr ctx pos0 len0 idx0 rd0 bPos0 tmp0
      ΔB2 : ℕ} {s0 : MiniState} {vs cs : List ℕ} {outBits : ℕ → Bool}
    (h1W : 1 < 2 ^ cfg.W) (hwW : 2 ^ w < 2 ^ cfg.W) (htbW : totBits + w + 2 < 2 ^ cfg.W)
    (hposW : pos0 + 1 + w ≤ totBits) (hOutFp : ∀ j, j < totBits → outPtr + j < fp)
    (hMem : s0.mem.length + ΔB2 + 60 + w * 110 + 30 ≤ cfg.maxMem) :
    let MutJ : ℕ → Prop := fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)
    let Env := diagJobStreamEnv w k totBits outPtr ctx; let ΔLen0 := ΔB2 + 60
    Mk lib cfg dataBits witBits diagJSRdLen
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) vs cs ΔB2 s)
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 (readBigEndian w outBits (pos0 + 1)) w jobPtr rd0 (pos0 + 1 + w) tmp0)
          vs cs (ΔLen0 + w * 110 + 18) s) (w * 60 + 85) := by
  intro MutJ Env ΔLen0
  let Mf := fun env Δ' s => MF cfg dataBits witBits MutJ fp 14 s0 env vs cs Δ' s
  let Ex := fun s : MiniState => BoolArrOk cfg s.mem outPtr totBits outBits ∧
    jobPtr + k ≤ s.mem.length
  let PLen : ℕ → (Fin 14 → ℕ) → List ℕ → Prop := fun idx env m =>
    env = Env pos0 1 0 (readBigEndian idx outBits (pos0 + 1)) idx jobPtr rd0 (pos0 + 1 + idx) tmp0
      ∧
    BoolArrOk cfg m outPtr totBits outBits ∧ jobPtr + k ≤ m.length
  have hPre : Mk lib cfg dataBits witBits
      (dgSets (K := 14) [(8, .const 0), (9, .const 0),
        (12, .bin .add (.var 5) (.const 1))])
      (fun s => Ex s ∧ Mf (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) ΔB2 s)
      (fun s => Ex s ∧ Mf (Env pos0 1 0 0 0 jobPtr rd0 (pos0 + 1) tmp0)
        (ΔB2 + dgSetsMem (K := 14) [(8, .const 0), (9, .const 0),
          (12, .bin .add (.var 5) (.const 1))]) s) 23 :=
    diagJS_sets_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (Extra := Ex)
    [(8, .const 0), (9, .const 0), (12, .bin .add (.var 5) (.const 1))]
    (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0)
    (Env pos0 1 0 0 0 jobPtr rd0 (pos0 + 1) tmp0) ΔB2 23
    (fun _ _ ⟨hob, hjl⟩ hfr => ⟨diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1⟩)
    (fun _ _ hmf => ⟨⟨cW (by decide), cW (by decide),
        ⟨oAd, trivial, h1W, lt_of_le_of_lt (by change pos0 + 1 ≤ totBits + w + 2; omega) htbW⟩,
        trivial⟩,
      by dsimp only [dgSetsMem, MiniExpr.memCost]; omega,
      by funext x; fin_cases x <;> rfl⟩) (by decide)
  have hLoop : Mk lib cfg dataBits witBits
      (whileMini ((MiniExpr.bin .lt (.var 9) (.var 0) : MiniExpr 14).compile 0) (dgSeqs [
        dgSet 8 (.bin .add (.bin .mul (.const 2) (.var 8)) (.load (.bin .add (.var 3) (.var 12)))),
        dgSets [(12, .bin .add (.var 12) (.const 1)), (9, .bin .add (.var 9) (.const 1))]]))
      (fun s => ∃ env0, PLen 0 env0 s.mem ∧ env0 0 = w ∧ env0 9 = 0 ∧ Mf env0 ΔLen0 s)
      (fun s => ∃ env1, PLen w env1 s.mem ∧ env1 0 = w ∧ env1 9 = w ∧
        Mf env1 (ΔLen0 + (w - 0) * 110 + 18) s) (w * 60 + 60) :=
    dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) PLen
    (idx := 9) (lim := 0) (body := dgSeqs [
      dgSet 8 (.bin .add (.bin .mul (.const 2) (.var 8)) (.load (.bin .add (.var 3) (.var 12)))),
      dgSets [(12, .bin .add (.var 12) (.const 1)), (9, .bin .add (.var 9) (.const 1))]])
    (startVal := 0) (limVal := w) (baseΔ := ΔLen0) (iterΔ := 110) (stepTime := 45) (maxIter := w)
    (maxTotalTime := w * 60 + 60) (Nat.zero_le _) le_rfl (by omega) (by nlinarith)
    (fun _ _ _ _ ⟨he0, hob, hjl⟩ hfr => ⟨he0, diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1⟩)
    (fun k' env hk' _ _ => by
      let acc := readBigEndian k' outBits (pos0 + 1)
      let nextAcc := 2 * acc + (if outBits (pos0 + 1 + k') then 1 else 0)
      have hnextEq : nextAcc = readBigEndian (k' + 1) outBits (pos0 + 1) := by
        rw [readBigEndian_step_add]
      have hAccW : nextAcc < 2 ^ cfg.W := lt_trans (lt_of_lt_of_le (by
          rw [hnextEq]; exact CoreSubroutines.readBigEndian_lt_two_pow _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega))) hwW
      have h2aW : 2 * acc < 2 ^ cfg.W := lt_of_le_of_lt (Nat.le_add_right _ _) hAccW
      have hkl : k' * 110 + 120 ≤ w * 110 + 10 := by have hk1 : k' + 1 ≤ w := hk'; nlinarith
      have hSt1 : Mk lib cfg dataBits witBits (dgSet (8 : Fin 14)
            (.bin .add (.bin .mul (.const 2) (.var 8)) (.load (.bin .add (.var 3) (.var 12)))))
          (fun s => PLen k' env s.mem ∧ Mf env (ΔLen0 + k' * 110 + 18) s)
          (fun s => (env = Env pos0 1 0 acc k' jobPtr rd0 (pos0 + 1 + k') tmp0) ∧
            Ex s ∧ Mf (Function.update env 8 nextAcc) (ΔLen0 + k' * 110 + 62) s) 22 :=
        dgSet_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) (i := 8)
        (e := (.bin .add (.bin .mul (.const 2) (.var 8)) (.load (.bin .add (.var 3) (.var 12)))))
        (Δ := ΔLen0 + k' * 110 + 18) (Δ' := 44) (maxT := 22) (by decide) (by decide)
        (fun s ⟨⟨he0, hob, hjl⟩, hmf⟩ => by
          subst he0
          have hb := boolArrOk_get hob (by omega : pos0 + 1 + k' < totBits)
          have hOutW := diagJS_baLtW hob (by omega : pos0 + 1 + k' ≤ totBits)
          have hev : MiniExpr.eval cfg witBits s.mem
              (Env pos0 1 0 acc k' jobPtr rd0 (pos0 + 1 + k') tmp0)
              (.bin .add (.bin .mul (.const 2) (.var 8))
                (.load (.bin .add (.var 3) (.var 12)))) = nextAcc := by
            simp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv, hb.2.2, nextAcc]
          have := hmf.2.2
          refine ⟨_, hmf, ⟨oAd, ⟨oMl, cW (by decide), trivial, h2aW⟩,
            ⟨⟨oAd, trivial, trivial, hOutW⟩, hb.1, hb.2.1⟩,
            by dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval] at hev ⊢
               exact hev ▸ hAccW⟩,
            by dsimp only [ΔLen0, MiniExpr.memCost] at *; omega, fun _ hf' hfr => ?_⟩
          rw [hev] at hf'; exact ⟨rfl, ⟨diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1⟩, hf'⟩)
      have hSt2 : MiniStateOk lib
          (dgSets [(12, .bin .add (.var 12) (.const 1)), (9, .bin .add (.var 9) (.const 1))])
          cfg dataBits witBits
          (fun s => (env = Env pos0 1 0 acc k' jobPtr rd0 (pos0 + 1 + k') tmp0) ∧
            Ex s ∧ Mf (Function.update env 8 nextAcc) (ΔLen0 + k' * 110 + 62) s)
          (fun s => ∃ env', PLen (k' + 1) env' s.mem ∧ env' 0 = w ∧ env' 9 = k' + 1 ∧
            Mf env' (ΔLen0 + (k' + 1) * 110) s) 22 :=
        fun {c2 he2 o2 ms2 b2 rm2 hc2 hr2 hl2 hp2} ⟨he0, hex2, hmf2⟩ hct2 => by
          subst he0
          exact
          miniStateOk_mono (fun _ h => h) (fun _ ⟨⟨hob', hjl'⟩, hf'⟩ =>
              ⟨_, ⟨rfl, hob', hjl'⟩, rfl, rfl,
                mutFrameInv_mono_delta (by dsimp only [dgSetsMem, MiniExpr.memCost]; omega) hf'⟩)
              le_rfl
            (diagJS_sets_ok [(12, .bin .add (.var 12) (.const 1)),
                (9, .bin .add (.var 9) (.const 1))]
              (Function.update (Env pos0 1 0 acc k' jobPtr rd0 (pos0 + 1 + k') tmp0) 8 nextAcc)
              (Env pos0 1 0 (readBigEndian (k' + 1) outBits (pos0 + 1)) (k' + 1) jobPtr rd0
                (pos0 + 1 + (k' + 1)) tmp0) (ΔLen0 + k' * 110 + 62) 22
              (fun _ _ ⟨hb1, hj1⟩ hfr => ⟨diagJS_baFr hfr hOutFp hb1, le_trans hj1 hfr.1⟩)
              (fun _ _ hmf' => by
                have hkW' : k' + 1 < 2 ^ cfg.W :=
                  lt_of_le_of_lt (by omega) (lt_trans Nat.lt_two_pow_self hwW)
                have := hmf'.2.2
                refine ⟨⟨⟨oAd, trivial, h1W,
                    by change (pos0 + 1 + k') + 1 < 2 ^ cfg.W
                       exact lt_of_le_of_lt (by omega) htbW⟩,
                  ⟨oAd, trivial, h1W, hkW'⟩, trivial⟩,
                  by dsimp only [dgSetsMem, MiniExpr.memCost, ΔLen0]; omega, by
                  funext x; fin_cases x <;> first | exact hnextEq |
                    (dsimp only [Env, diagJobStreamEnv]; omega) | rfl⟩)
              (by decide)) he2 hc2 hr2 hl2 hp2 ⟨hex2, hmf2⟩ hct2
      intro code'
      dsimp only [dgSeqs]
      exact miniStateOk_mono (fun _ hs => hs)
        (fun _ ⟨e', h1, h2, h3, h4⟩ => ⟨e', h1, h2, by omega, h4⟩) (by decide : 22 + 22 ≤ 45)
        (miniStateOk_seq hSt1 hSt2))
  intro code he
  dsimp only [diagJSRdLen, dgSeqs]; dsimp only [dgSeqs] at hLoop
  exact miniStateOk_mono
    (P' := fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
      Mf (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) ΔB2 s)
    (fun _ ⟨hob, hjl, hmf⟩ => ⟨⟨hob, hjl⟩, hmf⟩)
    (fun _ ⟨_, ⟨he0, hob, hjl⟩, _, _, hmf⟩ => by
      subst he0; exact ⟨hob, hjl, by simpa only [Nat.sub_zero] using hmf⟩)
    (by omega : 23 + (w * 60 + 60) ≤ w * 60 + 85)
    (miniStateOk_seq (miniStateOk_mono (fun _ h => h) (fun _ ⟨⟨hob, hjl⟩, hmf⟩ =>
      ⟨_, ⟨rfl, hob, hjl⟩, rfl, rfl,
        mutFrameInv_mono_delta (by dsimp only [ΔLen0, dgSetsMem, MiniExpr.memCost]; omega) hmf⟩)
      le_rfl hPre) hLoop) he
private theorem diagJS_copy_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp jobPtr w k totBits outPtr ctx pos0 len1 rd0 bPos1 tmp0
      ΔC0 : ℕ} {s0 : MiniState} {vs cs : List ℕ} {outBits : ℕ → Bool}
    (h1W : 1 < 2 ^ cfg.W) (hMem : s0.mem.length + ΔC0 + 12 + k * 120 + 30 ≤ cfg.maxMem)
    (hLB : len1 ≤ k ∧ bPos1 + len1 ≤ totBits)
    (hjp0 : s0.mem.length ≤ jobPtr) (hfpS0 : fp + 14 ≤ s0.mem.length) (hMjp : cfg.M < jobPtr)
    (hOutFp : ∀ j, j < totBits → outPtr + j < fp) :
    let MutJ : ℕ → Prop := fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)
    let Env := diagJobStreamEnv w k totBits outPtr ctx
    let jobExt : ℕ →
      Bool := fun j => if j < k then (if j < len1 then outBits (bPos1 + j) else false) else false
    Mk lib cfg dataBits witBits diagJSCopyJob
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) vs cs ΔC0 s)
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        (∀ t, t < k → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 len1 k jobPtr rd0 bPos1 tmp0) vs cs (ΔC0 + 12 + k * 120 + 18) s)
      (k * 65 + 80) := by
  intro MutJ Env jobExt; let ΔCopy0 := ΔC0 + 12
  let Mf := fun env Δ' s => MF cfg dataBits witBits MutJ fp 14 s0 env vs cs Δ' s
  have hSet9 : Mk lib cfg dataBits witBits (dgSet (9 : Fin 14) (.const 0))
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) ΔC0 s)
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len1 0 jobPtr rd0 bPos1 tmp0) ΔCopy0 s) 6 :=
    dgSet_ok (Δ := ΔC0) (Δ' := 12) (maxT := 6) (by decide) (by decide)
    (fun _ ⟨hob, hjl, hmf⟩ => by
      have := hmf.2.2
      refine ⟨_, hmf, cW (by decide), by dsimp only [MiniExpr.memCost]; omega, fun _ hf' hfr => ?_⟩
      have heq : Function.update (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) 9 0 =
          Env pos0 1 0 len1 0 jobPtr rd0 bPos1 tmp0 := by funext x; fin_cases x <;> rfl
      dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
      exact ⟨diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1, hf'⟩)
  let PCopy : ℕ → (Fin 14 → ℕ) → List ℕ → Prop := fun j env m => j ≤ k ∧
    env = Env pos0 1 0 len1 j jobPtr rd0 bPos1 tmp0 ∧ BoolArrOk cfg m outPtr totBits outBits ∧
    jobPtr + k ≤ m.length ∧ ∀ t, t < j → m.getD (jobPtr + t) 0 = if jobExt t then 1 else 0
  have hFr14 : ∀ {s s' : MiniState}, MemFrame cfg.M (fun _ => False) s s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' :=
    fun hfr => ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
  have hCopyLoop : Mk lib cfg dataBits witBits
      (whileMini ((MiniExpr.bin .lt (.var 9) (.var 1) : MiniExpr 14).compile 0) (dgSeqs [
        seqMini ((MiniExpr.bin .lt (.var 9) (.var 8)).compile 0)
          (ifJzMini (dgStore (.bin .add (.var 10) (.var 9)) (.const 0))
            (dgStore (.bin .add (.var 10) (.var 9))
              (.load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))))),
        dgSet 9 (.bin .add (.var 9) (.const 1))]))
      (fun s => ∃ env0, PCopy 0 env0 s.mem ∧ env0 1 = k ∧ env0 9 = 0 ∧ Mf env0 ΔCopy0 s)
      (fun s => ∃ env1, PCopy k env1 s.mem ∧ env1 1 = k ∧ env1 9 = k ∧
        Mf env1 (ΔCopy0 + (k - 0) * 120 + 18) s) (k * 65 + 70) :=
    dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) PCopy
    (idx := 9) (lim := 1) (body := dgSeqs [
      seqMini ((MiniExpr.bin .lt (.var 9) (.var 8)).compile 0)
        (ifJzMini (dgStore (.bin .add (.var 10) (.var 9)) (.const 0))
          (dgStore (.bin .add (.var 10) (.var 9))
            (.load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))))),
      dgSet 9 (.bin .add (.var 9) (.const 1))])
    (startVal := 0) (limVal := k) (baseΔ := ΔCopy0) (iterΔ := 120) (stepTime := 51) (maxIter := k)
    (maxTotalTime :=
      k * 65 + 70) (Nat.zero_le _) le_rfl (by dsimp only [ΔCopy0]; omega) (by nlinarith)
    (fun _ _ _ _ ⟨hjk, he0, hob, hjl, hjt⟩ hfr => by
      refine ⟨hjk, he0, diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1, fun t ht => ?_⟩
      have hg := hfr.2 (jobPtr + t) (by omega) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hjt t ht])
    (fun j' env hj' _ _ => by
      intro c' he' o' ms' b' rm' hc' hr' hl' hp' hPre0 hct'
      rcases hPre0 with ⟨⟨hjk0, he0, hob0, hjl0, hjt0⟩, hmf0⟩
      let ΔI0 := ΔCopy0 + j' * 120 + 18; let ΔI1 := ΔI0 + 18; let ΔI2 := ΔI1 + 58
      have hjk : j' * 120 + 120 ≤ k * 120 := by have hk1 : j' + 1 ≤ k := hj'; nlinarith
      have hStoreJob : ∀ {P : MiniState → Prop} {valE : MiniExpr 14} {maxM maxT : ℕ} {bval : Bool},
          18 + valE.memCost + 12 ≤ maxM → 18 + valE.memCost + 10 ≤ 58 →
            9 + valE.timeCost + 5 ≤ maxT → maxM ≤ 60 →
          (∀ s, P s → PCopy j' env s.mem ∧ Mf env ΔI1 s ∧ valE.safe cfg witBits s.mem env ∧
            valE.eval cfg witBits s.mem env = (if bval then 1 else 0) ∧ jobExt j' = bval) →
          Mk lib cfg dataBits witBits (dgStore (.bin .add (.var 10) (.var 9)) valE) P
            (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
              (∀ t, t < j' + 1 → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
                Mf env ΔI2 s) maxT := fun {P valE maxM maxT bval} hmM hmD htE hM60 hP =>
        dgStore_ok (addrE := .bin .add (.var 10) (.var 9)) (valE := valE) (Δ := ΔI1) (maxM := maxM)
          (Δ' := 58) (maxT := maxT) (by dsimp only [MiniExpr.memCost]; omega)
          (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.timeCost]; omega)
          (fun s hp => by
          obtain ⟨⟨_, he0, hob, hjl, hjt⟩, hmf, hvs, hve, hjb⟩ := hP s hp
          have := hmf.2.2; dsimp only [ΔI1, ΔI0, ΔCopy0] at *
          have hjW : jobPtr + j' < 2 ^ cfg.W :=
            lt_of_lt_of_le (by omega) (lt_of_le_of_lt (by omega : s.mem.length ≤ cfg.maxMem)
              cfg.hMaxW)
          have hAddr : (MiniExpr.bin .add (.var 10) (.var 9) : MiniExpr 14).eval cfg witBits s.mem
              env = jobPtr + j' := by rw [he0]; rfl
          refine ⟨env, hmf, ⟨oAd, trivial, trivial,
              by dsimp only [MiniExpr.eval]; rw [he0]; exact hjW⟩, hvs, by omega,
            Or.inr ⟨by rw [hAddr]; omega, by rw [hAddr]; omega⟩,
            by rw [hAddr]; omega, by rw [hAddr]; omega, by rw [hAddr]; omega,
            fun s' hf' hlen hpres hval => ?_⟩
          have hOut' : BoolArrOk cfg s'.mem outPtr totBits outBits := by
            refine ⟨le_trans hob.1 hlen, hob.2.1, fun q hq => ?_⟩
            have hqlt : q < totBits := by simpa only [List.length_map, List.length_range] using hq
            have hq1 := hob.2.2 q hq
            have hg := hpres (outPtr + q) (by have := hOutFp q hqlt; omega)
              (by rw [hAddr]; have := hOutFp q hqlt; omega) hq1.1
            refine ⟨hq1.1, ?_, hq1.2.2⟩
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact hq1.2.1
          refine ⟨hOut', le_trans hjl hlen, fun t ht => ?_, by simpa [ΔI2] using hf'⟩
          by_cases htq : t = j'
          · subst htq; rw [hAddr] at hval; rw [hjb, List.getD_eq_getElem?_getD, hval, ← hve]; rfl
          · have hg := hpres (jobPtr + t) (by omega) (by rw [hAddr]; omega) (by omega)
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hjt t (by omega)])
      have hBr0 : Mk lib cfg dataBits witBits
          (dgStore (.bin .add (.var 10) (.var 9)) (.const 0))
          (fun s => ¬ j' < len1 ∧ PCopy j' env s.mem ∧ Mf env ΔI1 s)
          (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
            (∀ t, t < j' + 1 → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
            Mf env ΔI2 s) 15 :=
        hStoreJob (P := fun s => ¬ j' < len1 ∧ PCopy j' env s.mem ∧ Mf env ΔI1 s)
        (valE := .const 0) (maxM := 32) (maxT := 15) (bval := false) (by decide) (by decide)
        (by decide) (by decide) (fun _ ⟨hnlt, hp, hmf⟩ =>
          ⟨hp, hmf, cW (by decide), rfl,
            by dsimp only [jobExt]; simp only [hnlt, ↓reduceIte, ite_self]⟩)
      have hBr1 : Mk lib cfg dataBits witBits
          (dgStore (.bin .add (.var 10) (.var 9))
            (.load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))))
          (fun s => j' < len1 ∧ PCopy j' env s.mem ∧ Mf env ΔI1 s)
          (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
            (∀ t, t < j' + 1 → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
            Mf env ΔI2 s) 29 :=
        hStoreJob (P := fun s => j' < len1 ∧ PCopy j' env s.mem ∧ Mf env ΔI1 s)
        (valE := .load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))) (maxM := 60)
        (maxT := 29) (bval := outBits (bPos1 + j')) (by decide) (by decide) (by decide)
        (by decide) (fun _ ⟨hlt, ⟨hjk', he0, hob, hjl, hjt⟩, hmf⟩ => by
          have hb := boolArrOk_get hob (by omega : bPos1 + j' < totBits)
          have hOutW := diagJS_baLtW hob (by omega : bPos1 + j' ≤ totBits)
          refine ⟨⟨hjk', he0, hob, hjl, hjt⟩, hmf,
            ⟨⟨oAd, trivial, ⟨oAd, trivial, trivial,
                by dsimp only [MiniExpr.eval]; rw [he0]
                   change bPos1 + j' < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) hOutW⟩,
              by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hOutW⟩,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hb.1,
            by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hb.2.1⟩,
            by rw [he0]; simp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv]
               exact hb.2.2,
            by dsimp only [jobExt]; simp only [show j' < k by omega, hlt, ↓reduceIte]⟩)
      have hIf : Mk lib cfg dataBits witBits
          (seqMini ((MiniExpr.bin .lt (.var 9) (.var 8) : MiniExpr 14).compile 0)
            (ifJzMini (dgStore (.bin .add (.var 10) (.var 9)) (.const 0))
              (dgStore (.bin .add (.var 10) (.var 9))
                (.load (.bin .add (.var 3) (.bin .add (.var 12) (.var 9)))))))
          (fun s => PCopy j' env s.mem ∧ Mf env ΔI0 s)
          (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
            (∀ t, t < j' + 1 → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
            Mf env ΔI2 s) 40 :=
        dgIf_ok (condE := .bin .lt (.var 9) (.var 8)) (BThen := 15) (BElse := 29) (maxT := 40)
          (by decide)
        (fun s ⟨⟨hjk', he0, hob, hjl, hjt⟩, hmf⟩ => by
          rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2; dsimp only [ΔI0, ΔCopy0] at *
          refine ⟨hmf.1, ⟨oLt, trivial, trivial, trivial⟩,
            by dsimp only [MiniExpr.memCost]; omega, fun s' hfr hml hfk => ?_⟩
          have hmf' : Mf env ΔI1 s' :=
            mutFrameInv_mono_delta (by dsimp only [ΔI1, MiniExpr.memCost]; omega)
              (mutFrameInv_cond_step hmf (hFr14 hfr) hml hfk)
          have hjt' : ∀ t, t < j' → s'.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0 :=
            fun t ht => by
              have hg := hfr.2 (jobPtr + t) (by omega) (fun h => h) (by omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hjt t ht]
          have hp' : PCopy j' env s'.mem :=
            ⟨hjk', he0, boolArrOk_frameFalse hfr hob, le_trans hjl hfr.1, hjt'⟩
          exact ⟨fun hez => ⟨by
              rw [he0] at hez; dsimp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv] at hez
              by_cases h : j' < len1
              · simp [h] at hez
              · exact h, hp', hmf'⟩,
            fun hnz => ⟨by
              rw [he0] at hnz; dsimp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv] at hnz
              by_cases h : j' < len1
              · exact h
              · simp [h] at hnz, hp', hmf'⟩⟩)
        hBr0 hBr1 (fun _ ⟨_, hjl, _, hmf⟩ =>
          ⟨hmf.1.1.hLen, by have := hmf.2.2; dsimp only [ΔI2, ΔI1, ΔI0, ΔCopy0] at *; omega⟩)
        (fun p s ⟨hob, hjl, hjt, hmf⟩ => ⟨hob, hjl, hjt, mutFrameInv_with_pc p hmf⟩)
      have hInc : Mk lib cfg dataBits witBits (dgSet (9 : Fin 14) (.bin .add (.var 9) (.const 1)))
          (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
            (∀ t, t < j' + 1 → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
            Mf env ΔI2 s)
          (fun s => ∃ env', PCopy (j' + 1) env' s.mem ∧ env' 1 = k ∧ env' 9 = 0 + (j' + 1) ∧
            Mf env' (ΔCopy0 + (j' + 1) * 120) s) 11 :=
        dgSet_ok (i := (9 : Fin 14)) (e := .bin .add (.var 9) (.const 1)) (Δ := ΔI2) (Δ' := 26)
          (maxT := 11) (by decide) (by decide)
        (fun s ⟨hob, hjl, hjt, hmf⟩ => by
          have := hmf.2.2; dsimp only [ΔI2, ΔI1, ΔI0, ΔCopy0] at *
          refine ⟨_, hmf, ⟨oAd, trivial, h1W,
              by dsimp only [MiniBinSafe, MiniExpr.eval]; rw [he0]
                 exact lt_of_le_of_lt hj'
                   (lt_of_le_of_lt (by omega : k ≤ cfg.maxMem) cfg.hMaxW)⟩,
            by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
          have heq : Function.update (Env pos0 1 0 len1 j' jobPtr rd0 bPos1 tmp0) 9 (j' + 1) =
              Env pos0 1 0 len1 (j' + 1) jobPtr rd0 bPos1 tmp0 := by funext x; fin_cases x <;> rfl
          have hbv : MiniExpr.eval cfg witBits s.mem (Env pos0 1 0 len1 j' jobPtr rd0 bPos1 tmp0)
              (.bin .add (.var 9) (.const 1)) = j' + 1 := rfl
          rw [he0, hbv, heq] at hf'
          have hjt' : ∀ t, t < j' + 1 → s'.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0 :=
            fun t ht => by
              have hg := hfr.2 (jobPtr + t) (by omega) (by omega) (by omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hjt t ht]
          exact ⟨_, ⟨hj', rfl, diagJS_baFr hfr hOutFp hob, le_trans hjl hfr.1, hjt'⟩,
            rfl, (Nat.zero_add _).symm,
            mutFrameInv_mono_delta (by omega) hf'⟩)
      dsimp only [dgSeqs]
      exact miniStateOk_mono (fun _ hs => hs) (fun _ h => h) (by decide : 40 + 11 ≤ 51)
        (miniStateOk_seq hIf hInc) he' hc' hr' hl' hp' ⟨⟨hjk0, he0, hob0, hjl0, hjt0⟩, hmf0⟩ hct')
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by omega : 6 + (k * 65 + 70) ≤ k * 65 + 80) (miniStateOk_seq hSet9
    (miniStateOk_mono (fun _ ⟨hob, hjl, hmf⟩ =>
        ⟨_, ⟨Nat.zero_le _, rfl, hob, hjl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl, rfl,
          hmf⟩)
      (fun _ ⟨_, ⟨_, rfl, hob, hjl, hjt⟩, _, _, hmf⟩ => ⟨hob, hjl, hjt, hmf⟩) le_rfl hCopyLoop))
private theorem diagJS_runJob_ok {oracleSub lib : List MiniInstr} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {oracleOff maxOMem maxOTime fp jobPtr w k totBits outPtr ctx pos0 len1 rd0 bPos1 tmp0
      ΔC0 ΔOut : ℕ} {s0 : MiniState} {vs cs : List ℕ} {outBits : ℕ → Bool}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    {oMem oTime : List ℕ → ℕ} (h1W : 1 < 2 ^ cfg.W) (htbW : totBits + w + 2 < 2 ^ cfg.W)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hOMem : ∀ m ctx ptr k, CtxOk m ctx → oMem [ctx, ptr, k] ≤ maxOMem)
    (hOTime : ∀ m ctx ptr k, CtxOk m ctx → oTime [ctx, ptr, k] ≤ maxOTime)
    (hOrSub : MiniSubSpec oracleSub lib oracleOff cfg dataBits witBits
      (fun m0 args => ∃ (ctx jobPtr kVal : ℕ) (job : Fin kVal → Bool), args = [ctx, jobPtr, kVal] ∧
        CtxOk m0 ctx ∧ BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j,
          h⟩ else false)) (fun m0 args _ res => ∃ ctx jobPtr kVal, args = [ctx, jobPtr, kVal] ∧
        (∀ (job : Fin kVal → Bool),
          BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false) →
          res = [if qOracle kVal job then 1 else 0])) oMem oTime)
    (hLB : len1 ≤ k ∧ bPos1 + len1 ≤ totBits)
    (hjp0 : s0.mem.length ≤ jobPtr) (hfpS0 : fp + 14 ≤ s0.mem.length) (hMjp : cfg.M < jobPtr)
    (hOutFp : ∀ j, j < totBits → outPtr + j < fp) (hCtxOf : ∀ {s : MiniState} {Δ env},
      MutFrameInv cfg (fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)) (fun _ => False)
        dataBits witBits fp 14 s0 env vs cs Δ s → CtxOk s.mem ctx)
    (hMem : s0.mem.length + ΔC0 + 12 + k * 120 + 18 + maxOMem + 44 + 28 + 50 + 14 ≤ cfg.maxMem)
    (hΔ : ΔC0 + 12 + k * 120 + 18 + maxOMem + 44 + 28 + 50 ≤ ΔOut) :
    let MutJ : ℕ → Prop := fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)
    let Env := diagJobStreamEnv w k totBits outPtr ctx
    let job : Fin k → Bool := fun j => if j.val < len1 then outBits (bPos1 + j.val) else false
    let okBit := if qOracle k job then 1 else 0
    Mk lib cfg dataBits witBits (diagJSRunJob oracleOff)
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        MF cfg dataBits witBits MutJ fp 14 s0
          (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) vs cs ΔC0 s)
      (fun s => jobPtr + k ≤ s.mem.length ∧ MutFrameInv cfg MutJ (fun _ => False) dataBits witBits
        fp 14 s0 (Env (bPos1 + len1) okBit (if okBit = 0 then 1 else 0) len1 k jobPtr okBit bPos1
          tmp0) vs cs ΔOut s) (k * 65 + maxOTime + 140) := by
  intro MutJ Env job okBit
  let jobExt : ℕ → Bool := fun j => if h : j < k then job ⟨j, h⟩ else false
  let ΔCopy1 := ΔC0 + 12 + k * 120 + 18; let ΔCall := ΔCopy1 + maxOMem + 44; let ΔSet6 :=
    ΔCall + 28
  let Mf := fun env Δ' s => MF cfg dataBits witBits MutJ fp 14 s0 env vs cs Δ' s
  have hCopy : Mk lib cfg dataBits witBits diagJSCopyJob
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) ΔC0 s)
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        (∀ t, t < k → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
        Mf (Env pos0 1 0 len1 k jobPtr rd0 bPos1 tmp0) ΔCopy1 s) (k * 65 + 80) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨hob, hjl, hjt, hf⟩ => ⟨hob, hjl, fun t ht => by
        have h := hjt t ht; dsimp only [jobExt, job]; simp only [ht, ↓reduceDIte, ↓reduceIte] at h ⊢
        exact h, hf⟩) le_rfl
    (diagJS_copy_ok (Mut := Mut) (jobPtr := jobPtr) (w := w) (k := k) (totBits := totBits)
      (outPtr := outPtr) (ctx := ctx) (pos0 := pos0) (len1 := len1) (rd0 := rd0)
      (bPos1 := bPos1) (tmp0 := tmp0) (ΔC0 := ΔC0) h1W (by omega) hLB hjp0 hfpS0 hMjp hOutFp)
  have hCallOr : Mk lib cfg dataBits witBits (dgCall oracleOff (11 : Fin 14) [.var 4, .var 10,
        .var 1])
      (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
        (∀ t, t < k → s.mem.getD (jobPtr + t) 0 = if jobExt t then 1 else 0) ∧
        Mf (Env pos0 1 0 len1 k jobPtr rd0 bPos1 tmp0) ΔCopy1 s)
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len1 k jobPtr okBit bPos1 tmp0) ΔCall s) (maxOTime + 19) :=
    dgCallMem_ok (miniSubSpec_post_of_pre hOrSub
      (fun _ _ _ res ⟨_, _, _, jb, ha, _, hba⟩ ⟨_, _, _, ha', hfn⟩ => by
        cases ha.symm.trans ha'; rw [hfn jb hba]; rfl))
      (fun m0 _ _ hfr ⟨ctx', jp', kv', jb', ha', hcx', hbm'⟩ => ⟨ctx', jp', kv', jb', ha',
        hCtxMono m0.mem _ ctx' hcx' hfr.1 (fun x hx hne => hfr.2 x hx (fun h => h) hne),
        boolArrOk_frameFalse hfr hbm'⟩)
      (fun m0 _ _ _ _ h01 _ ⟨hp1, hlen⟩ =>
        ⟨fun ⟨ctx', jp', kv', jb', ha', hcx', hbm'⟩ => by
          obtain ⟨c2, j2, k2, ha2, hfn⟩ := hp1 ⟨ctx', jp', kv', jb', ha',
            hCtxMono m0.mem _ ctx' hcx' h01.1 (fun x hx hne => h01.2 x hx (fun h => h) hne),
            boolArrOk_frameFalse h01 hbm'⟩
          exact ⟨c2, j2, k2, ha2, fun jb hb0 => hfn jb (boolArrOk_frameFalse h01 hb0)⟩, hlen⟩)
      (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2) (Δ := ΔCopy1) (maxExtra := maxOMem)
      (maxTime := maxOTime) (maxΔ := maxOMem + 44) (maxT := maxOTime + 19)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (fun s ⟨_, hjl, hjt, hmf⟩ => by
      have hJArr : BoolArrOk cfg s.mem jobPtr k jobExt := by
        refine ⟨by simpa only [List.length_map, List.length_range] using hjl, ?_, fun q hq => ?_⟩
        · have hqL : ((List.range k).map fun i => if jobExt i then 1 else 0).length = k := by simp
          rw [hqL]; exact lt_of_le_of_lt (le_trans hjl (le_trans hmf.2.2 (by omega))) cfg.hMaxW
        · have hqlt : q < k := by simpa only [List.length_map, List.length_range] using hq
          rw [List.getElem_map, List.getElem_range]
          refine ⟨by omega, hjt q hqlt, ?_⟩
          split_ifs <;> [exact h1W; exact cW (by decide)]
      have hCtxS : CtxOk s.mem ctx := hCtxOf hmf
      have hOM := hOMem s.mem ctx jobPtr k hCtxS; have hOT := hOTime s.mem ctx jobPtr k hCtxS
      have hAm : argsMemCost ([.var 4, .var 10, .var 1] : List (MiniExpr 14)) = 24 := rfl
      have := hmf.2.2
      refine ⟨_, hmf, ⟨trivial, trivial, trivial, trivial⟩, ⟨ctx, jobPtr, k, job, rfl, hCtxS,
        hJArr⟩, hOM, hOT,
        by change s.mem.length + argsMemCost _ + oMem [ctx, jobPtr, k] + 20 ≤ cfg.maxMem
           rw [hAm]; dsimp only [ΔCopy1] at *; omega,
        fun _ rv hf' hfr ⟨hp1, _⟩ => ?_⟩
      obtain ⟨_, _, _, ha2, hfn⟩ := hp1 ⟨ctx, jobPtr, k, job, rfl, hCtxS, hJArr⟩; cases ha2
      have hrv : rv = okBit := by have := hfn job hJArr; cases this; rfl
      have heq : Function.update (Env pos0 1 0 len1 k jobPtr rd0 bPos1 tmp0) 11 rv =
          Env pos0 1 0 len1 k jobPtr okBit bPos1 tmp0 := by rw [hrv]; funext x; fin_cases x <;> rfl
      rw [heq] at hf'; exact ⟨le_trans hjl hfr.1, hf'⟩)
  have hSet6 : Mk lib cfg dataBits witBits (dgSet (6 : Fin 14) (.bin .mul (.var 6) (.var 11)))
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 1 0 len1 k jobPtr okBit bPos1 tmp0) ΔCall s)
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 okBit 0 len1 k jobPtr okBit bPos1 tmp0) ΔSet6 s) 14 :=
    dgSet_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) (i := 6)
    (e := (.bin .mul (.var 6) (.var 11))) (Δ := ΔCall) (Δ' := 28) (maxT := 14)
    (by decide) (by decide) (fun s ⟨hjl, hmf⟩ => by
      have hMulW : 1 * okBit < 2 ^ cfg.W := by
        dsimp only [okBit]; split_ifs <;> [exact h1W; exact cW (by decide)]
      have := hmf.2.2; refine ⟨_, hmf, ⟨oMl, trivial, trivial, hMulW⟩,
        by dsimp only [MiniExpr.memCost, ΔCall, ΔCopy1] at *; omega,
        fun _ hf' hfr => ?_⟩
      have h1m : MiniExpr.eval cfg witBits s.mem (Env pos0 1 0 len1 k jobPtr okBit bPos1 tmp0)
          (.bin .mul (.var 6) (.var 11)) = okBit := by
        dsimp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv]; exact Nat.one_mul _
      rw [h1m] at hf'
      have heq : Function.update (Env pos0 1 0 len1 k jobPtr okBit bPos1 tmp0) 6 okBit =
          Env pos0 okBit 0 len1 k jobPtr okBit bPos1 tmp0 := by
        funext x; fin_cases x <;> rfl
      rw [heq] at hf'; exact ⟨le_trans hjl hfr.1, hf'⟩)
  have hSetsEnd : Mk lib cfg dataBits witBits
      (dgSets [(7, .bin .eq (.var 6) (.const 0)), (5, .bin .add (.var 12) (.var 8))])
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env pos0 okBit 0 len1 k jobPtr okBit bPos1 tmp0) ΔSet6 s)
      (fun s => jobPtr + k ≤ s.mem.length ∧
        Mf (Env (bPos1 + len1) okBit (if okBit = 0 then 1 else 0) len1 k jobPtr okBit bPos1 tmp0)
          (ΔSet6 + dgSetsMem [(7, .bin .eq (.var 6) (.const 0)),
            (5, .bin .add (.var 12) (.var 8))]) s) 25 :=
    diagJS_sets_ok (lib := lib) (cfg := cfg) (Mut := MutJ) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs)
    (Extra := fun s => jobPtr + k ≤ s.mem.length)
    [(7, .bin .eq (.var 6) (.const 0)), (5, .bin .add (.var 12) (.var 8))]
    (Env pos0 okBit 0 len1 k jobPtr okBit bPos1 tmp0)
    (Env (bPos1 + len1) okBit (if okBit = 0 then 1 else 0) len1 k jobPtr okBit bPos1 tmp0)
    ΔSet6 25 (fun _ _ h hfr => le_trans h hfr.1)
    (fun _ _ hmf => by
      have := hmf.2.2
      refine ⟨⟨⟨oEq, trivial, cW (by decide), trivial⟩,
          ⟨oAd, trivial, trivial,
            by change bPos1 + len1 < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) htbW⟩, trivial⟩,
        by dsimp only [dgSetsMem, MiniExpr.memCost, ΔSet6, ΔCall, ΔCopy1] at *; omega,
        by funext x; fin_cases x <;> rfl⟩) (by decide)
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ ⟨hjl, hf⟩ => ⟨hjl,
    mutFrameInv_mono_delta (by dsimp only [dgSetsMem, MiniExpr.memCost, ΔSet6, ΔCall, ΔCopy1] at *
                               omega) hf⟩)
    (by omega : (k * 65 + 80) + ((maxOTime + 19) + (14 + 25)) ≤ k * 65 + maxOTime + 140)
    (miniStateOk_seq hCopy (miniStateOk_seq hCallOr (miniStateOk_seq hSet6 hSetsEnd)))
theorem diagCheckJobStreamWith_execOk {oracleSub lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {oracleOff maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool}
    {CtxOk : List ℕ → ℕ → Prop} {oMem oTime : List ℕ → ℕ}
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hOMem : ∀ m ctx ptr k, CtxOk m ctx → oMem [ctx, ptr, k] ≤ maxOMem)
    (hOTime : ∀ m ctx ptr k, CtxOk m ctx → oTime [ctx, ptr, k] ≤ maxOTime)
    (hOracle : MiniSubSpec oracleSub lib oracleOff cfg dataBits witBits
      (fun m0 args => ∃ (ctx jobPtr kVal : ℕ) (job : Fin kVal → Bool),
        args = [ctx, jobPtr, kVal] ∧ CtxOk m0 ctx ∧
        BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false))
      (fun m0 args _ res => ∃ ctx jobPtr kVal, args = [ctx, jobPtr, kVal] ∧
        ∀ (job : Fin kVal → Bool),
          BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false) →
          res = [if qOracle kVal job then 1 else 0]) oMem oTime) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagCheckJobStreamWithCode oracleOff) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagCheckJobStreamPre cfg CtxOk s.mem args ∧
          s.mem.length + diagCheckJobStreamMem (args.getD 0 0) (args.getD 1 0)
            (args.getD 2 0) maxOMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagCheckJobStreamMem (args.getD 0 0) (args.getD 1 0)
            (args.getD 2 0) maxOMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagCheckJobStreamPost qOracle s.mem args res)
        (fun _ => diagCheckJobStreamTime (args.getD 0 0) (args.getD 1 0)
          (args.getD 2 0) maxOTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
    (PostMem := fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
    (fun _ a ⟨_, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun m0 m1 _ hfr ⟨w, k, tb, op, ctx, ob, ha, hw1, hwW, hkW, htbW, hob, hctx⟩ =>
      ⟨w, k, tb, op, ctx, ob, ha, hw1, hwW, hkW, htbW, boolArrOk_frameFalse hfr hob,
        hCtxMono m0.mem m1.mem ctx hctx hfr.1 (fun a ha' hne => hfr.2 a ha' (fun h => h) hne)⟩)
    (fun orig m0 _ _ res h0 _ ⟨_, _, tbO, opO, _, obO, haO, _, _, _, _, hobO, _⟩
        ⟨w, k, tb, op, ctx, ha, hres⟩ => by
      subst ha; injection haO with _ ha1; injection ha1 with _ ha2
      injection ha2 with etb ha3; injection ha3 with eop _; subst etb; subst eop
      refine ⟨w, k, tb, op, ctx, rfl, ?_⟩
      have hc := checkJobStreamWith_congr (qOracle := qOracle) (w := w) (k := k)
        (f := fun j => m0.mem.getD (op + j) 0 == 1)
        (g := fun j => orig.mem.getD (op + j) 0 == 1)
        (totBits := tb) (remFuel := tb + 1) (fun j hj => by
          have hb := boolArrOk_get hobO hj; have hg := h0.2 (op + j) hb.1 (fun h => h) hb.2.1
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]) 0
      rw [hres, hc])
    (fun a => diagCheckJobStreamBodyMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
    (fun a => diagCheckJobStreamBodyTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime) ?_
  intro Mut args vs cs fp s0 _ hfpMin hfpS0 hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, ⟨orig, hOrigFp, hOrigFr, _, _, tbO, opO, ctxO, obO, haO, _, _, _, _, hobO, hctxO⟩,
      ⟨w, k, totBits, outPtr, ctx, outBits, hArgs, hw1, hwW, hkW, htbW, hob0, _⟩, hs0Max⟩ hcont
  subst ms0; subst hArgs
  change s0.mem.length + diagCheckJobStreamBodyMem w k totBits maxOMem ≤ cfg.maxMem at hs0Max
  injection haO with _ ha1; injection ha1 with _ ha2; injection ha2 with etb ha3
  injection ha3 with eop ectx'; injection ectx' with ectx _
  subst etb; subst eop; subst ectx
  have hobOb : ∀ j, j < totBits → obO j = outBits j := fun j hj => by
    have hbO := boolArrOk_get hobO hj; have hb0 := boolArrOk_get hob0 hj
    have hg := hOrigFr.2 (outPtr + j) hbO.1 (fun h => h) hbO.2.1
    have hv : s0.mem.getD (outPtr + j) 0 = orig.mem.getD (outPtr + j) 0 := by
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
    rw [hbO.2.2, hb0.2.2] at hv
    cases h1 : obO j <;> cases h2 : outBits j <;> simp only [h1, h2] at hv ⊢ <;>
      first | rfl | exact absurd hv (by decide)
  have hOutFp : ∀ j, j < totBits → outPtr + j < fp := fun j hj => by
    have := (boolArrOk_get hobO hj).1; omega
  let MutJ (jobPtr : ℕ) : ℕ → Prop := fun a => Mut a ∨ (jobPtr ≤ a ∧ a < jobPtr + k)
  let Env := diagJobStreamEnv w k totBits outPtr ctx
  let JMF (jobPtr Δ : ℕ) (env : Fin 14 → ℕ) (s : MiniState) : Prop :=
    MF cfg dataBits witBits (MutJ jobPtr) fp 14 s0 env vs cs Δ s
  let Mk := Mk lib cfg dataBits witBits
  let BMem := diagCheckJobStreamBodyMem w k totBits maxOMem
  let ITm := diagJobIterTime w k totBits maxOTime; have h1W : 1 < 2 ^ cfg.W := cW (by decide)
  have hAllocJ : Mk (dgAlloc 10 (.var 1)) (fun s => s = s0 ∧ MF cfg dataBits witBits Mut fp 14 s0
        (fun i : Fin 14 => [w, k, totBits, outPtr, ctx].getD i.1 0) vs cs 0 s)
      (fun s => ∃ jobPtr, s0.mem.length ≤ jobPtr ∧ jobPtr + k ≤ s.mem.length ∧
        JMF jobPtr (k + 30) (Env 0 0 0 0 0 jobPtr 0 0 0) s) 14 :=
    dgAlloc_ok (K := 14) (Δ := 0) (len := k) (maxM := 30) (maxT := 14) (by decide) (by decide)
      (fun s ⟨hs, hmf⟩ => by
        subst hs
        change s.mem.length + diagCheckJobStreamBodyMem w k totBits maxOMem ≤ cfg.maxMem at hs0Max
        refine ⟨_, hmf, trivial, rfl, by dsimp only [diagCheckJobStreamBodyMem] at hs0Max; omega,
          fun _ ptr hf' _ hp0 hpL => ?_⟩
        have heq : Function.update (fun i : Fin 14 => [w, k, totBits, outPtr, ctx].getD i.1 0) 10
            ptr = Env 0 0 0 0 0 ptr 0 0 0 := by funext x; fin_cases x <;> rfl
        rw [Nat.zero_add, heq] at hf'; exact ⟨ptr, hp0, hpL, hf'⟩)
  have hInitSets : Mk (dgSets [(5, .const 0), (6, .const 1), (7, .const 0)])
      (fun s => ∃ jobPtr, s0.mem.length ≤ jobPtr ∧ jobPtr + k ≤ s.mem.length ∧
        JMF jobPtr (k + 30) (Env 0 0 0 0 0 jobPtr 0 0 0) s)
      (fun s => ∃ jobPtr, s0.mem.length ≤ jobPtr ∧ jobPtr + k ≤ s.mem.length ∧
        JMF jobPtr (k + 66) (Env 0 1 0 0 0 jobPtr 0 0 0) s) 18 :=
    fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨jobPtr, hjp0, hjpL, hmf⟩ hct' =>
      miniStateOk_mono (fun _ h => h) (fun _ ⟨hjl, hf⟩ => ⟨jobPtr, hjp0, hjl, hf⟩) le_rfl
        (diagJS_sets_ok [(5, .const 0), (6, .const 1), (7, .const 0)]
          (Env 0 0 0 0 0 jobPtr 0 0 0) (Env 0 1 0 0 0 jobPtr 0 0 0) (k + 30) 18
          (fun _ _ h hfr => le_trans h hfr.1)
          (fun _ _ hmf' => ⟨⟨cW (by decide), h1W, cW (by decide), trivial⟩,
            by change s0.mem.length + diagCheckJobStreamBodyMem w k totBits maxOMem ≤
                cfg.maxMem at hs0Max
               dsimp only [diagCheckJobStreamBodyMem, dgSetsMem, MiniExpr.memCost] at hs0Max ⊢
               omega,
            by funext x; fin_cases x <;> rfl⟩) le_rfl) he' hc' hr' hl' hp' ⟨hjpL, hmf⟩ hct'
  let chk := checkJobStreamWith qOracle w k outBits totBits; let fullRes := chk 0 (totBits + 1)
  let streamOk (pos ok done : ℕ) : Bool :=
    if ok = 1 then if done = 1 then true else chk pos (totBits + 1) else false
  let iterM := diagJobIterMem w k maxOMem
  let InvDelta (pos done : ℕ) : ℕ :=
    k + 66 + pos * iterM + (if done = 1 then totBits * 120 + 250 else 0)
  have hDeltaLe : ∀ pos done, pos ≤ totBits → InvDelta pos done + 100 ≤ BMem := fun pos _ hp => by
    have hpm : pos * iterM ≤ totBits * iterM := Nat.mul_le_mul_right _ hp
    dsimp only [InvDelta, BMem, diagCheckJobStreamBodyMem, iterM] at hpm ⊢
    split_ifs <;> linarith only [hpm]
  have hWhileAll : ∀ jobPtr, s0.mem.length ≤ jobPtr → Mk (whileMini
        ((MiniExpr.bin .mul (.bin .lt (.var 5) (.var 2))
          (.bin .eq (.var 7) (.const 0)) : MiniExpr 14).compile 0)
        (diagJSLoopBody oracleOff))
      (fun s => jobPtr + k ≤ s.mem.length ∧ JMF jobPtr (k + 66) (Env 0 1 0 0 0 jobPtr 0 0 0) s)
      (fun s => ∃ pos' done' len' idx' rd' bPos' tmp', JMF jobPtr (BMem - 20)
        (Env pos' (if fullRes then 1 else 0) done' len' idx' jobPtr rd' bPos' tmp') s)
      ((totBits + 2) * ITm) := by
    intro jobPtr hjp0; have hobFromHmf : ∀ {s env Δ},
        JMF jobPtr Δ env s → BoolArrOk cfg s.mem outPtr totBits outBits ∧ CtxOk s.mem ctx :=
      fun hmf => by
        have hfrO := memFrame_orig_of_mutFrame hOrigFp hOrigFr hmf
        have hArrO := boolArrOk_frameFalse hfrO hobO
        refine ⟨⟨by simpa only [List.length_map, List.length_range] using hArrO.1,
            by simpa only [List.length_map, List.length_range] using hArrO.2.1,
            fun j hj => ?_⟩, hCtxMono orig.mem _ ctx hctxO hfrO.1
          (fun a ha hne => hfrO.2 a ha (fun h => h) hne)⟩
        have hj' : j < totBits := by simpa only [List.length_map, List.length_range] using hj
        have h1 := hArrO.2.2 j (by simpa only [List.length_map, List.length_range] using hj')
        simp only [List.getElem_map, List.getElem_range] at h1 ⊢
        rw [hobOb j hj'] at h1; exact h1
    let Inv : MiniState → Prop := fun s => ∃ pos ok done len idx rd bPos tmp,
      pos ≤ totBits ∧ ok < 2 ∧ done < 2 ∧ (done = 0 → ok = 1) ∧ streamOk pos ok done = fullRes ∧
      jobPtr + k ≤ s.mem.length ∧
      JMF jobPtr (InvDelta pos done) (Env pos ok done len idx jobPtr rd bPos tmp) s
    let BPre : MiniState → Prop := fun s => ∃ pos len idx rd bPos tmp,
      pos < totBits ∧ streamOk pos 1 0 = fullRes ∧ jobPtr + k ≤ s.mem.length ∧
      JMF jobPtr (InvDelta pos 0 + 32) (Env pos 1 0 len idx jobPtr rd bPos tmp) s
    let Post : MiniState → Prop := fun s => ∃ pos' done' len' idx' rd' bPos' tmp',
      JMF jobPtr (BMem - 20)
        (Env pos' (if fullRes then 1 else 0) done' len' idx' jobPtr rd' bPos' tmp') s
    let Var : MiniState → ℕ :=
      fun s => if readEnv fp 14 s 7 = 0 then totBits - readEnv fp 14 s 5 + 1 else 0
    have hFr14 : ∀ {s s' : MiniState}, MemFrame cfg.M (fun _ => False) s s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' :=
      fun hfr => ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
    have hStepBody : MiniExecBlockOk lib (diagJSLoopBody oracleOff) cfg dataBits witBits BPre
        (fun sc s' => Inv s' ∧ Var s' < Var sc) (fun _ => ITm - 18) := by
      intro c' he' o' sc b' rm' hc' hr' hl' hp'
        ⟨pos0, len0, idx0, rd0, bPos0, tmp0, hpos0, hst0, hjpL0, hmf0⟩ hct'
      have hMjp : cfg.M < jobPtr := by have := cfg.minAddr_ge; omega
      have hStOk0 : streamOk pos0 1 0 = chk pos0 (totBits + 1) := rfl
      let ΔB0 := InvDelta pos0 0 + 32; let ΔB1 := ΔB0 + 20
      let PostBody (s : MiniState) : Prop := Inv s ∧ Var s < totBits - pos0 + 1
      have hPB_safe : ∀ s,
          PostBody s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem := by
        rintro _ ⟨⟨pos', _, done', _, _, _, _, _, hpos', _, _, _, _, _, hmf'⟩, _⟩
        exact ⟨hmf'.1.1.hLen, by have := hmf'.2.2; have := hDeltaLe pos' done' hpos'
                                 dsimp only [BMem] at *; omega⟩
      have hPB_pc : ∀ p s, PostBody s → PostBody { s with pc := p } := by
        rintro p _ ⟨⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, hmf'⟩, hv⟩
        exact ⟨⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, mutFrameInv_with_pc p hmf'⟩, hv⟩
      have hZeroDelta : ΔB1 + (totBits - pos0) * 100 + 38 ≤ InvDelta totBits 1 := by
        have h1 : pos0 * iterM ≤ totBits * iterM := Nat.mul_le_mul_right _ (by omega)
        have h2 : (totBits - pos0) * 100 ≤ totBits * 100 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        dsimp only [ΔB1, ΔB0, InvDelta]
        simp only [show (0 = 1) = False by decide, ↓reduceIte, Nat.add_zero]
        omega
      have hBZero : Mk diagJSZero (fun s => outBits pos0 = false ∧ jobPtr + k ≤ s.mem.length ∧
          JMF jobPtr ΔB1 (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) s)
          PostBody (totBits * 50 + 60) := by
        by_cases hobN : ¬ outBits pos0 = false
        · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
          intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hobN
        have hobZ : outBits pos0 = false := by simpa only [not_not] using hobN
        let okZ := if ∀ t, pos0 ≤ t → t < totBits → outBits t = false then 1 else 0
        intro heZ oZ msZ bZ rmZ hcZ hrZ hlZ hpZ ⟨_, hjlZ, hmfZ⟩ hctZ
        refine diagJS_zero_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (s0 := s0) (vs := vs) (cs := cs) (jobPtr := jobPtr)
          (w := w) (k := k) (totBits := totBits) (outPtr := outPtr) (ctx := ctx) (pos0 := pos0)
          (len0 := len0) (idx0 := idx0) (rd0 := rd0) (bPos0 := bPos0) (tmp0 := tmp0)
          (ΔB1 := ΔB1) (ΔOut := InvDelta totBits 1) (outBits := outBits) hpos0 hOutFp
          (by have hdl := hDeltaLe totBits 1 le_rfl
              dsimp only [BMem] at hdl; omega)
          hZeroDelta heZ hcZ hrZ hlZ hpZ ⟨(hobFromHmf hmfZ).1, hjlZ, hmfZ⟩
          (fun ms' hpc' ⟨hjl, hf'⟩ => hctZ ms' hpc' ?_)
        have hSt : streamOk totBits okZ 1 = fullRes := by
          rw [← hst0, hStOk0]; dsimp only [chk, checkJobStreamWith]
          have hne : pos0 ≠ totBits := by omega
          simp only [hne, ↓reduceIte, hpos0, hobZ, streamOk]
          have hall : ((List.range (totBits - pos0)).all fun d => !outBits (pos0 + d)) = true ↔
              ∀ t, pos0 ≤ t → t < totBits → outBits t = false := by
            simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
            exact ⟨fun h t h1 h2 => by
                simpa [show pos0 + (t - pos0) = t by omega] using h (t - pos0) (by omega),
              fun h d hd => h (pos0 + d) (by omega) (by omega)⟩
          by_cases hA : ∀ t, pos0 ≤ t → t < totBits → outBits t = false
          · have hz : okZ = 1 := if_pos hA
            simp only [hz, ↓reduceIte, hall.mpr hA]
          · have hz : okZ = 0 := if_neg hA
            simp only [hz, Bool.eq_false_iff.mpr (fun h => hA (hall.mp h))]
            exact if_neg (by decide : (0 : ℕ) ≠ 1)
        refine ⟨⟨totBits, okZ, 1, len0, idx0, rd0, bPos0, tmp0, le_rfl,
          by dsimp only [okZ]; split_ifs <;> decide, by decide, fun h => by omega, hSt, hjl, hf'⟩,
            ?_⟩
        dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf'.1]
        change (if (1 : ℕ) = 0 then totBits - totBits + 1 else 0) < totBits - pos0 + 1
        rw [if_neg (by decide : (1 : ℕ) ≠ 0)]; exact Nat.zero_lt_succ _
      have hFailSet : ∀ {len' idx' rd' bPos' tmp' ΔF} (_ : ΔF + 30 ≤ InvDelta pos0 1)
          (_ : chk pos0 (totBits + 1) = false), Mk diagJSFail (fun s => jobPtr + k ≤ s.mem.length ∧
            JMF jobPtr ΔF (Env pos0 1 0 len' idx' jobPtr rd' bPos' tmp') s) PostBody 14 :=
        fun {len' idx' rd' bPos' tmp' ΔF} hΔ hF =>
          miniStateOk_mono (fun _ h => h) (fun _ ⟨hjl', hmf'⟩ => by
          have hSt : streamOk pos0 0 1 = fullRes := by rw [← hst0, hStOk0, hF]; rfl
          refine ⟨⟨pos0, 0, 1, len', idx', rd', bPos', tmp', by omega, by decide, by decide,
            fun h => by omega, hSt, hjl',
            mutFrameInv_mono_delta (by dsimp only [dgSetsMem, MiniExpr.memCost]; omega) hmf'⟩,
            ?_⟩
          dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf'.1]
          change (if (1 : ℕ) = 0 then totBits - pos0 + 1 else 0) < totBits - pos0 + 1
          rw [if_neg (by decide : (1 : ℕ) ≠ 0)]; exact Nat.zero_lt_succ _) le_rfl
          (diagJS_sets_ok ([(6, .const 0), (7, .const 1)] : List (Fin 14 × MiniExpr 14))
            (Env pos0 1 0 len' idx' jobPtr rd' bPos' tmp')
            (Env pos0 0 1 len' idx' jobPtr rd' bPos' tmp') ΔF 14 (fun _ _ h hfr => le_trans h hfr.1)
            (fun _ _ hmf' => ⟨⟨cW (by decide), h1W, trivial⟩,
              by have hdl := hDeltaLe pos0 1 (by omega); have := hmf'.2.2
                 have hdm : dgSetsMem ([(6, .const 0), (7, .const 1)] :
                   List (Fin 14 × MiniExpr 14)) = 24 := rfl
                 rw [hdm]; dsimp only [BMem] at hdl; omega,
              by funext x; fin_cases x <;> rfl⟩) (by decide))
      have hBNz : Mk (diagJSNz oracleOff) (fun s => outBits pos0 = true ∧
        jobPtr + k ≤ s.mem.length ∧
          JMF jobPtr ΔB1 (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) s)
          PostBody (w * 60 + k * 65 + maxOTime + 280) := by
        by_cases hobN : ¬ outBits pos0 = true
        · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hobN
        have hobT : outBits pos0 = true := by simpa only [not_not] using hobN
        let ΔB2 := ΔB1 + 30
        have hW0 : Mk diagJSFail (fun s => ¬ pos0 + w < totBits ∧ jobPtr + k ≤ s.mem.length ∧
            JMF jobPtr ΔB2 (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) s) PostBody 14 := by
          by_cases hwlt : ¬ pos0 + w < totBits
          · have hF : chk pos0 (totBits + 1) = false := by
              dsimp only [chk, checkJobStreamWith]; have hne : pos0 ≠ totBits := by omega
              have hnW : ¬ pos0 + 1 + w ≤ totBits := by omega
              rw [if_neg hne, if_pos hpos0, if_neg (by simp [hobT]), if_neg hnW]
            exact miniStateOk_mono (fun _ h => h.2) (fun _ h => h) le_rfl
              (hFailSet (ΔF := ΔB2)
                (by dsimp only [ΔB2, ΔB1, ΔB0, InvDelta]
                    rw [if_neg (by decide : (0 : ℕ) ≠ 1), if_pos rfl]; omega) hF)
          · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hwlt
        have hW1 : Mk (dgSeqs [diagJSRdLen, diagJSLenOk oracleOff])
            (fun s => pos0 + w < totBits ∧ jobPtr + k ≤ s.mem.length ∧
              JMF jobPtr ΔB2 (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) s)
            PostBody (w * 60 + k * 65 + maxOTime + 255) := by
          by_cases hwN : ¬ pos0 + w < totBits
          · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hwN
          have hwlt : pos0 + w < totBits := by omega
          have hposW : pos0 + 1 + w ≤ totBits := by omega
          let bPos1 := pos0 + 1 + w; let len1 := readBigEndian w outBits (pos0 + 1)
          let ΔLen0 := ΔB2 + 60; let ΔLen1 := ΔLen0 + w * 110 + 18; let ΔLen2 := ΔLen1 + 56
          have hIterTot : InvDelta pos0 0 + iterM + 100 ≤ BMem := by
            have hpm : pos0 * iterM + iterM ≤ totBits * iterM := by
              rw [show pos0 * iterM + iterM = (pos0 + 1) * iterM by ring]
              exact Nat.mul_le_mul_right _ (by omega)
            have hdl := hDeltaLe totBits 0 le_rfl; dsimp only [InvDelta, BMem] at hdl ⊢; omega
          have hStepΔ : ΔB2 + 60 + w * 110 + 18 + 56 + 12 + k * 120 + 18 + maxOMem + 44 + 28 + 50 ≤
              InvDelta pos0 0 + iterM := by
            dsimp only [iterM, diagJobIterMem, ΔB2, ΔB1,
                ΔB0]; omega
          have hRd : Mk diagJSRdLen (fun s => pos0 + w < totBits ∧ jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔB2 (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) s)
              (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen1 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s) (w * 60 + 85) :=
            miniStateOk_mono (fun s ⟨_, hjl, hmf⟩ => ⟨(hobFromHmf hmf).1, hjl, hmf⟩)
            (fun _ h => h) le_rfl (diagJS_rdLen_ok (Mut := Mut) (jobPtr := jobPtr) (w := w)
              (k := k) (totBits := totBits) (outPtr := outPtr) (ctx := ctx) (pos0 := pos0)
              (len0 := len0) (idx0 := idx0) (rd0 := rd0) (bPos0 := bPos0) (tmp0 := tmp0)
              (ΔB2 := ΔB2) (s0 := s0) (outBits := outBits) h1W hwW htbW hposW hOutFp
              (by dsimp only [BMem] at hIterTot; omega))
          have hFailL : Mk diagJSFail (fun s => ¬ (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits) ∧
              jobPtr + k ≤ s.mem.length ∧
              JMF jobPtr ΔLen2 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s) PostBody 14 := by
            by_cases hLB : ¬ (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits)
            · have hF : chk pos0 (totBits + 1) = false := by
                dsimp only [chk, checkJobStreamWith]
                have hne : pos0 ≠ totBits := by omega
                have hnl : ¬ (readBigEndian w outBits (pos0 + 1) ≤ k ∧
                    pos0 + 1 + w + readBigEndian w outBits (pos0 + 1) ≤ totBits) := hLB
                rw [if_neg hne, if_pos hpos0, if_neg (by simp [hobT]), if_pos hposW, if_neg hnl]
              exact miniStateOk_mono (fun _ h => h.2) (fun _ h => h) le_rfl
                (hFailSet (by
                  have h0 : InvDelta pos0 0 = k + 66 + pos0 * iterM := by
                    dsimp only [InvDelta]; rw [if_neg (by decide : (0 : ℕ) ≠ 1), Nat.add_zero]
                  have h1 : InvDelta pos0 1 = k + 66 + pos0 * iterM + (totBits * 120 + 250) := by
                    dsimp only [InvDelta]; rw [if_pos rfl]
                  dsimp only [ΔLen2, ΔLen1, ΔLen0, ΔB2, ΔB1, ΔB0]
                  have : w ≤ totBits := by omega
                  omega) hF)
            · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hLB
          have hRunJob : Mk (diagJSRunJob oracleOff)
              (fun s => (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits) ∧ jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen2 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s)
              PostBody (k * 65 + maxOTime + 140) := by
            by_cases hLBN : ¬ (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits)
            · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
              intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hLBN
            have hLB : len1 ≤ k ∧
              pos0 + 1 + w + len1 ≤ totBits := by
              simpa only [not_not] using hLBN
            let job : Fin k →
              Bool := fun j => if j.val < len1 then outBits (bPos1 + j.val) else false
            let okBit := if qOracle k job then 1 else 0; let done1 := if okBit = 0 then 1 else 0
            let nextPos := bPos1 + len1
            have hLeInv : ΔLen2 + 12 + k * 120 + 18 + maxOMem + 44 + 28 + 50 ≤
                InvDelta nextPos done1 := by
              have hpm : (pos0 + 1) * iterM ≤ nextPos * iterM := Nat.mul_le_mul_right _ (by omega)
              have hps : (pos0 + 1) * iterM = pos0 * iterM + iterM := Nat.succ_mul pos0 iterM
              have h0 : InvDelta pos0 0 = k + 66 + pos0 * iterM := by
                dsimp only [InvDelta]; rw [if_neg (by decide : (0 : ℕ) ≠ 1), Nat.add_zero]
              have h1 : k + 66 + nextPos * iterM ≤ InvDelta nextPos done1 := Nat.le_add_right _ _
              dsimp only [ΔLen2, ΔLen1, ΔLen0]
              linarith only [hStepΔ, hpm, hps, h0, h1]
            refine miniStateOk_mono (fun s ⟨_, hjl, hmf⟩ => ⟨(hobFromHmf hmf).1, hjl, hmf⟩)
              (fun _ ⟨hjl', hf'⟩ => ?_) le_rfl
              (diagJS_runJob_ok (Mut := Mut) (jobPtr := jobPtr) (w := w) (k := k)
                (totBits := totBits) (outPtr := outPtr) (ctx := ctx) (pos0 := pos0) (len1 := len1)
                (rd0 := rd0) (bPos1 := bPos1) (tmp0 := tmp0) (ΔC0 := ΔLen2)
                (ΔOut := InvDelta nextPos done1) (outBits :=
                  outBits) h1W htbW hCtxMono hOMem hOTime
                hOracle hLB hjp0 hfpS0 hMjp hOutFp (fun hmf => (hobFromHmf hmf).2)
                (by
                  have hdl := hDeltaLe nextPos done1 (by omega)
                  have h0 : s0.mem.length + BMem ≤ cfg.maxMem := hs0Max
                  dsimp only [ΔLen2, ΔLen1, ΔLen0] at hLeInv ⊢
                  linarith only [hLeInv, hdl, h0]) hLeInv)
            have hFull : streamOk pos0 1 0 = (qOracle k job && chk nextPos (totBits + 1)) := by
              rw [hStOk0]; dsimp only [chk,
                checkJobStreamWith]; have hne : pos0 ≠ totBits := by omega
              rw [if_neg hne, if_pos hpos0, if_neg (by simp [hobT]), if_pos hposW]
              have hLB' : readBigEndian w outBits (pos0 + 1) ≤ k ∧
                  pos0 + 1 + w + readBigEndian w outBits (pos0 + 1) ≤ totBits := hLB
              rw [if_pos hLB']
              have hfg := checkJobStreamWith_fuel_ge qOracle w k outBits totBits totBits
                (totBits + 1) nextPos (by omega) (by omega)
              have hjEq : (fun j : Fin k => if j.val < len1 then
                  outBits (pos0 + 1 + w + j.val) else false) = job := rfl
              change (qOracle k (fun j : Fin k => if j.val < len1 then
                  outBits (pos0 + 1 + w + j.val) else false) && chk nextPos totBits) = _
              rw [hjEq]; exact congrArg (qOracle k job && ·) hfg
            have hSt : streamOk nextPos okBit done1 = fullRes := by
              rw [← hst0, hFull]; cases hq : qOracle k job <;> simp [streamOk, okBit, done1, hq]
            refine ⟨⟨nextPos, okBit, done1, len1, k, okBit, bPos1, tmp0, by omega,
              by dsimp only [okBit]; split_ifs <;> decide,
              by dsimp only [done1]; split_ifs <;> decide, fun hd => by
                cases hq : qOracle k job
                · simp only [done1, okBit, hq] at hd; exact absurd hd (by decide)
                · simp only [okBit, hq, ↓reduceIte], hSt, hjl', hf'⟩, ?_⟩
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hf'.1]
            dsimp only [Env, diagJobStreamEnv, done1]; split_ifs <;> omega
          have hLenOk : Mk (diagJSLenOk oracleOff)
              (fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧ jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen1 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s)
              PostBody (k * 65 + maxOTime + 170) :=
            dgIf_ok (lib := lib) (bThen := diagJSFail) (bElse := diagJSRunJob oracleOff)
              (cfg := cfg) (Mut := MutJ jobPtr) (dataBits := dataBits) (witBits := witBits)
              (fp := fp) (K := 14) (vs := vs) (cs := cs) (condE := diagJSCondLen)
              (Pre := fun s => BoolArrOk cfg s.mem outPtr totBits outBits ∧
                jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen1 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s)
              (ThenPre := fun s => ¬ (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits) ∧
                jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen2 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s)
              (ElsePre := fun s => (len1 ≤ k ∧ pos0 + 1 + w + len1 ≤ totBits) ∧
                jobPtr + k ≤ s.mem.length ∧
                JMF jobPtr ΔLen2 (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) s)
              (Post := PostBody) (BThen := 14) (BElse := k * 65 + maxOTime + 140)
              (maxT := k * 65 + maxOTime + 170)
              (by have : diagJSCondLen.timeCost ≤ 28 := by decide
                  omega)
            (fun s ⟨_, hjl, hmf⟩ => by
              rw [miniFrameOk_readEnv_eq hmf.1]; have hs := hmf.2.2
              have hmc : diagJSCondLen.memCost ≤ 56 := by decide
              refine ⟨hmf.1, ⟨oMl, ⟨oLt, trivial, ⟨oAd, trivial, h1W, hkW⟩, trivial⟩,
                  ⟨oLt, trivial, ⟨oSb, ⟨oAd, trivial, h1W,
                    by change totBits + 1 < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) htbW⟩,
                    trivial, trivial⟩, trivial⟩,
                  by change (if len1 < k + 1 then 1 else 0) *
                      (if len1 < totBits + 1 - bPos1 then 1 else 0) < 2 ^ cfg.W
                     exact cW_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _))⟩,
                by have h0 : s0.mem.length + BMem ≤ cfg.maxMem := hs0Max
                   dsimp only [ΔLen1, ΔLen0] at hs
                   linarith only [hs, hmc, hIterTot, hStepΔ, h0], fun _ hfr hml hfk => ?_⟩
              have hmf' := mutFrameInv_mono_delta
                (show ΔLen1 + diagJSCondLen.memCost ≤ ΔLen2 by dsimp only [ΔLen2]; omega)
                (mutFrameInv_cond_step hmf (hFr14 hfr) hml hfk)
              have hjl' := le_trans hjl hfr.1
              have hev : diagJSCondLen.eval cfg witBits s.mem
                  (Env pos0 1 0 len1 w jobPtr rd0 bPos1 tmp0) =
                  (if len1 < k + 1 then 1 else 0) * (if len1 < totBits + 1 - bPos1 then 1 else 0) :=
                rfl
              exact ⟨fun hez => ⟨by
                  rw [hev] at hez
                  by_cases h1 : len1 < k + 1 <;> by_cases h2 : len1 < totBits + 1 - bPos1 <;>
                    simp only [h1, h2, ↓reduceIte] at hez <;>
                    first | exact absurd hez (by decide) | omega, hjl', hmf'⟩,
                fun hnz => ⟨by
                  rw [hev] at hnz
                  by_cases h1 : len1 < k + 1 <;> by_cases h2 : len1 < totBits + 1 - bPos1 <;>
                    simp only [h1, h2, ↓reduceIte] at hnz <;>
                    first | exact absurd rfl hnz | omega, hjl', hmf'⟩⟩)
            hFailL hRunJob hPB_safe hPB_pc
          exact miniStateOk_mono (fun _ h => h) (fun _ h =>
            h) (by omega) (miniStateOk_seq hRd hLenOk)
        refine dgIf_ok (BThen := 14) (BElse := w * 60 + k * 65 + maxOTime + 255)
          (by dsimp only [MiniExpr.timeCost]; omega)
          (fun s ⟨_, hjl, hmf⟩ => by
            rw [miniFrameOk_readEnv_eq hmf.1]; have hdl := hDeltaLe pos0 1 (by omega)
            have := hmf.2.2; dsimp only [BMem] at hdl
            dsimp only [ΔB1, ΔB0, InvDelta] at *
            refine ⟨hmf.1, ⟨oLt, ⟨oAd, trivial, trivial,
                by dsimp only [MiniBinSafe, MiniExpr.eval, Env, diagJobStreamEnv]; omega⟩,
                trivial, trivial⟩,
              by dsimp only [MiniExpr.memCost]; split_ifs at * <;> omega,
              fun _ hfr hml hfk => ?_⟩
            have hmf' := mutFrameInv_cond_step hmf (hFr14 hfr) hml hfk
            have hev : (MiniExpr.bin .lt (.bin .add (.var 5) (.var 0)) (.var 2)).eval cfg witBits
                s.mem (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) =
                if pos0 + w < totBits then 1 else 0 := rfl
            exact ⟨fun hez => ⟨by
                rw [hev] at hez; split_ifs at hez with h; exact h,
              le_trans hjl hfr.1, mutFrameInv_mono_delta
                (by dsimp only [ΔB2, ΔB1, ΔB0, InvDelta, MiniExpr.memCost]; omega) hmf'⟩,
              fun hnz => ⟨by
                rw [hev] at hnz; split_ifs at hnz with h
                · exact h
                · exact absurd rfl hnz,
              le_trans hjl hfr.1, mutFrameInv_mono_delta
                (by dsimp only [ΔB2, ΔB1, ΔB0, InvDelta, MiniExpr.memCost]; omega) hmf'⟩⟩)
          hW0 hW1 hPB_safe hPB_pc
      exact dgIf_ok (Post := PostBody) (BThen := totBits * 50 + 60)
        (BElse := w * 60 + k * 65 + maxOTime + 280)
        (by dsimp only [ITm, diagJobIterTime, MiniExpr.timeCost]; omega)
        (fun sc' hc' => by
          subst hc'; have hmf := hmf0; rw [miniFrameOk_readEnv_eq hmf.1]
          have hob := (hobFromHmf hmf).1; have hb := boolArrOk_get hob hpos0
          have hOutW := diagJS_baLtW hob (by omega : pos0 ≤ totBits)
          have hdl := hDeltaLe pos0 0 (by omega); have := hmf.2.2
          dsimp only [BMem] at hdl; dsimp only [ΔB0, InvDelta] at *
          refine ⟨hmf.1, ⟨⟨oAd, trivial, trivial, hOutW⟩, hb.1, hb.2.1⟩,
            by dsimp only [MiniExpr.memCost]; split_ifs at * <;> omega,
            fun _ hfr hml hfk => ?_⟩
          have hmf' := mutFrameInv_cond_step hmf (hFr14 hfr) hml hfk
          have hev : (MiniExpr.load (.bin .add (.var 3) (.var 5))).eval cfg witBits sc.mem
              (Env pos0 1 0 len0 idx0 jobPtr rd0 bPos0 tmp0) = if outBits pos0 then 1 else 0 := by
            simp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv]; exact hb.2.2
          exact ⟨fun hez => ⟨(by
                rw [hev] at hez; generalize outBits pos0 = b at hez ⊢
                cases b
                · rfl
                · exact absurd hez (by decide)),
              le_trans hjpL0 hfr.1, hmf'⟩,
            fun hnz => ⟨(by
                rw [hev] at hnz; generalize outBits pos0 = b at hnz ⊢
                cases b
                · exact absurd (by decide) hnz
                · rfl),
              le_trans hjpL0 hfr.1, hmf'⟩⟩)
        hBZero hBNz hPB_safe (fun p s ⟨hv, hvar⟩ => ⟨hPB_pc p s ⟨hv, hvar⟩ |>.1, hvar⟩)
        he' hc' hr' hl' hp' rfl (fun ms' hpc' hp' => hct' ms' hpc' ⟨hp'.1, by
          simpa only [show Var sc = totBits - pos0 + 1 by
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf0.1]; rfl] using hp'.2⟩)
    intro code
    exact miniStateOk_mono (fun _ ⟨hjl, hmf⟩ => ⟨0, 1, 0, 0, 0, 0, 0, 0, Nat.zero_le _,
        by decide, by decide, fun _ => rfl, rfl, hjl,
        mutFrameInv_mono_delta (by dsimp only [InvDelta]; omega) hmf⟩)
      (fun _ h => h) le_rfl (dgWhile_ok Inv BPre Post Var (stepTime := ITm - 18)
        (maxIter := totBits + 1) (maxTotalTime := (totBits + 2) * ITm)
        (by have : 18 ≤ ITm := by dsimp only [ITm, diagJobIterTime]; omega
            dsimp only [MiniExpr.timeCost]
            exact le_of_eq (by rw [show 16 + (ITm - 18) + 2 = ITm by omega]))
        (by rintro _ ⟨pos, _, done, _, _, _, _, _, _, _, _, _, _, _, hmf⟩
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1]
            dsimp only [Env, diagJobStreamEnv]
            by_cases hd : done = 0 <;> simp only [hd, ↓reduceIte] <;> omega)
        (by rintro _ ⟨pos, _, done, _, _, _, _, _, hpos, _, _, _, _, _, hmf⟩
            rw [miniFrameOk_readEnv_eq hmf.1]; have hdl := hDeltaLe pos done hpos; have := hmf.2.2
            have hmulW : (if pos < totBits then 1 else 0) * (if done = 0 then 1 else 0) < 2 ^ cfg.W
              := by split_ifs <;> exact cW (by decide)
            exact ⟨hmf.1, ⟨oMl, ⟨oLt, trivial, trivial, trivial⟩,
              ⟨oEq, trivial, cW (by decide), trivial⟩, hmulW⟩,
              by dsimp only [MiniExpr.memCost]; dsimp only [BMem] at hdl; omega⟩)
        hStepBody
        (by rintro _ _ ⟨pos, ok, done, len, idx, rd, bp, tmp, hpos, hok2, hd2, h01, hst, _, hmf⟩
              hfr hml hfk hez
            rw [miniFrameOk_readEnv_eq hmf.1] at hez hfk
            have hmf' := mutFrameInv_cond_step hmf hfr hml hfk
            have hdl := hDeltaLe pos done hpos
            have hmul : (if pos < totBits then 1 else 0) * (if done = 0 then 1 else 0) = 0 := hez
            have hokEq : ok = if fullRes then 1 else 0 := by
              by_cases hd0 : done = 0
              · have hpEq : pos = totBits := by
                  simp only [hd0, ↓reduceIte, mul_one] at hmul
                  by_cases h : pos < totBits
                  · simp [h] at hmul
                  · omega
                have hok1 := h01 hd0; subst hok1
                rw [hpEq, hd0] at hst
                have hsT : streamOk totBits 1 0 = true := by
                  simp [streamOk, chk, checkJobStreamWith]
                rw [hsT] at hst; rw [← hst]; rfl
              · have hd1 : done = 1 := by omega
                rw [hd1] at hst; dsimp only [streamOk] at hst
                have hbo : (if ok = 1 then true else false) = fullRes := by simpa using hst
                rw [← hbo]
                by_cases ho : ok = 1
                · simp only [ho, ↓reduceIte]
                · simp only [ho, ↓reduceIte, Bool.false_eq_true]; omega
            subst hokEq
            exact ⟨pos, done, len, idx, rd, bp, tmp,
              mutFrameInv_mono_delta (by
                dsimp only [MiniExpr.memCost]; omega) hmf'⟩)
        (by rintro _ _ ⟨pos, ok, done, len, idx, rd, bp, tmp, _, _, _, h01, hst, hjl, hmf⟩
              hfr hml hfk hnz
            rw [miniFrameOk_readEnv_eq hmf.1] at hnz hfk
            have hmf' := mutFrameInv_cond_step hmf hfr hml hfk
            have hpd : pos < totBits ∧ done = 0 := by
              dsimp only [MiniExpr.eval, miniBinEval, Env, diagJobStreamEnv] at hnz
              by_cases h1 : pos < totBits <;> by_cases h2 : done = 0 <;> simp [h1, h2] at hnz ⊢
            rcases hpd with ⟨hposLt, rfl⟩; have hok1 := h01 rfl; subst hok1
            refine ⟨⟨pos, len, idx, rd, bp, tmp, hposLt, hst, le_trans hjl hfr.1,
              mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega) hmf'⟩, ?_⟩
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1, miniFrameOk_readEnv_eq hfk])
        (by rintro _ ⟨pos, _, done, _, _, _, _, _, hpos, _, _, _, _, _, hmf⟩
            exact ⟨hmf.1.1.hLen, by have := hmf.2.2; have := hDeltaLe pos done hpos
                                    dsimp only [BMem] at *; omega⟩)
        (by rintro p _ ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, hmf⟩
            exact ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, mutFrameInv_with_pc p hmf⟩)
        (fun _ _ => rfl)
        (by rintro p _ ⟨pos, len, idx, rd, bp, tmp, h1, h2, h3, hmf⟩
            exact ⟨pos, len, idx, rd, bp, tmp, h1, h2, h3, mutFrameInv_with_pc p hmf⟩)
        (by rintro p _ ⟨pos, done, len, idx, rd, bp, tmp, hmf⟩
            exact ⟨pos, done, len, idx, rd, bp, tmp, mutFrameInv_with_pc p hmf⟩)
        (by rintro _ ⟨_, _, _, _, _, _, _, _, _, hmf⟩
            dsimp only [Var]; rw [miniFrameOk_readEnv_eq hmf.1]
            dsimp only [Env, diagJobStreamEnv]; simp only [↓reduceIte]; omega))
  have hRet : ∀ jobPtr, s0.mem.length ≤ jobPtr →
      Mk (seqMini ((MiniExpr.var 6 : MiniExpr 14).compile 0) freeFrameProg)
        (fun s => ∃ pos' done' len' idx' rd' bPos' tmp', JMF jobPtr (BMem - 20)
          (Env pos' (if fullRes then 1 else 0) done' len' idx' jobPtr rd' bPos' tmp') s)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
            s'.mem.length ≤ s0.mem.length + BMem ∧
          DiagCheckJobStreamPost qOracle s0.mem [w, k, totBits, outPtr, ctx] res) 6 := by
    intro jobPtr _
    refine miniStateOk_mono (fun _ h => h) (fun _ ⟨res, hok, hfr, hlen, hp⟩ =>
        ⟨res, hok, hfr, by
          have : 20 ≤ BMem := by dsimp only [BMem, diagCheckJobStreamBodyMem]; omega
          omega, hp⟩) le_rfl (dgReturn_ok (lib := lib) (cfg := cfg) (Mut := MutJ jobPtr)
        (OuterMut := Mut) (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 14)
        (s0 := s0) (vs := vs) (cs := cs) (e := (.var 6 : MiniExpr 14)) (Δ := BMem - 20)
        (maxMemRet := 12) (maxT := 6) (args := [w, k, totBits, outPtr, ctx])
        (PostMem := fun m0 a _ r => DiagCheckJobStreamPost qOracle m0 a r)
        (fun _ h => Or.inl h) hMutB (by decide) (by decide)
        (fun _ ⟨_, _, _, _, _, _, _, hmf⟩ => by
          have : 20 ≤ BMem := by dsimp only [BMem, diagCheckJobStreamBodyMem]; omega
          have := hmf.2.2
          refine ⟨_, hmf, trivial, by dsimp only [MiniExpr.memCost, BMem] at *; omega,
            fun _ _ => ?_⟩
          refine ⟨w, k, totBits, outPtr, ctx, rfl, ?_⟩
          dsimp only [MiniExpr.eval, Env, diagJobStreamEnv]
          congr 2; apply congrArg (· = true); apply checkJobStreamWith_congr
          intro j hj; have hb := boolArrOk_get hob0 hj; rw [hb.2.2]; cases h : outBits j <;> rfl))
  have hWhileRet : Mk (dgSeqs [whileMini ((MiniExpr.bin .mul (.bin .lt (.var 5) (.var 2))
            (.bin .eq (.var 7) (.const 0)) : MiniExpr 14).compile 0) (diagJSLoopBody oracleOff),
        seqMini ((MiniExpr.var 6 : MiniExpr 14).compile 0) freeFrameProg])
      (fun s => ∃ jobPtr, s0.mem.length ≤ jobPtr ∧ jobPtr + k ≤ s.mem.length ∧
        JMF jobPtr (k + 66) (Env 0 1 0 0 0 jobPtr 0 0 0) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + BMem ∧
        DiagCheckJobStreamPost qOracle s0.mem [w, k, totBits, outPtr, ctx] res)
      ((totBits + 2) * ITm + 6) :=
    fun {c he off ms b rem hc hrel hlen hpc} ⟨jobPtr, hjp0, hjl, hmf⟩ hcont =>
      miniStateOk_seq (hWhileAll jobPtr hjp0) (hRet jobPtr hjp0) he hc hrel hlen hpc ⟨hjl,
        hmf⟩ hcont
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [diagCheckJobStreamBodyTime, ITm]; omega :
      14 + (18 + ((totBits + 2) * ITm + 6)) ≤ diagCheckJobStreamBodyTime w k totBits maxOTime)
    (miniStateOk_seq hAllocJ (miniStateOk_seq hInitSets hWhileRet)))
    hext hc hrel hlen hpc ⟨rfl, hf0⟩ hcont
/-! ### 17. `DiagOffsets`, `DiagSpecs`, and `diagHWithOracle` -/
structure DiagOffsets where
  offMaskSlot : ℕ
  offProbeKeyCmp : ℕ
  offDecodeProbe : ℕ
  offProbeCE : ℕ
  offSortedMemStep : ℕ
  offDecodeRAMState : ℕ
  offStepRAMALU08 : ℕ
  offStepRAMPhase5 : ℕ
  offStepRAMMicro : ℕ
  offAllocSlotSlice : ℕ
  offXorCommCheck : ℕ
  offCheckRamRow : ℕ
  offCheckLayersSorted : ℕ
structure DiagSpecs (lib : List MiniInstr) (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Prop where
  specMaskSlot : MiniSubSpec diagMaskSlotCode lib dOffs.offMaskSlot cfg dataBits witBits
    (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
    (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0))
  specProbeKeyCmp : MiniSubSpec diagProbeKeyCmpCode lib dOffs.offProbeKeyCmp cfg dataBits witBits
    (fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
    (fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
    (fun _ => diagProbeKeyCmpMem) (fun _ => diagProbeKeyCmpTime)
  specDecodeProbe : MiniSubSpec diagDecodeProbeCode lib dOffs.offDecodeProbe cfg dataBits witBits
    (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
    (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime)
  specProbeCE : MiniSubSpec (diagProbeCompareExchangeCode dOffs.offProbeKeyCmp) lib
    dOffs.offProbeCE cfg dataBits witBits (fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
    (fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
    (fun _ => diagProbeCompareExchangeMem) (fun _ => diagProbeCompareExchangeTime)
  specSortedMemStep : MiniSubSpec (diagSortedMemStepOkCode dOffs.offProbeKeyCmp) lib
    dOffs.offSortedMemStep cfg dataBits witBits (fun m0 a => DiagSortedMemStepPre cfg m0 a)
    (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
    (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime)
  specDecodeRAMState : MiniSubSpec diagDecodeRAMStateVecCode lib dOffs.offDecodeRAMState
    cfg dataBits witBits (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
    (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
    (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime)
  specStepRAMALU08 : MiniSubSpec diagStepRAMALU08Code lib dOffs.offStepRAMALU08 cfg dataBits
    witBits (fun _ a => DiagALU08Pre cfg a) (fun _ a _ res => DiagALU08Post a res)
    (fun _ => diagStepRAMALU08Mem) (fun _ => diagStepRAMALU08Time)
  specStepRAMPhase5 : MiniSubSpec (diagStepRAMPhase5Code dOffs.offStepRAMALU08) lib
    dOffs.offStepRAMPhase5 cfg dataBits witBits
    (fun _ a => DiagPhase5Pre cfg a) (fun m0 a m1 res => DiagPhase5Post cfg m0 a m1 res)
    (fun _ => diagStepRAMPhase5Mem) (fun _ => diagStepRAMPhase5Time)
  specStepRAMMicro : MiniSubSpec (diagStepRAMMicroCode dOffs.offStepRAMPhase5) lib
    dOffs.offStepRAMMicro cfg dataBits witBits
    (fun m0 a => DiagStepRAMPre cfg m0 a) (fun m0 a m1 res => DiagStepRAMPost cfg m0 a m1 res)
    (fun _ => diagStepRAMMicroMem) (fun _ => diagStepRAMMicroTime)
  specAllocSlotSlice : MiniSubSpec (diagAllocSlotSliceCode cOffs.offReadBEData) lib
    dOffs.offAllocSlotSlice cfg dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
    (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
    (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
    (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))
  specXorCommCheck : MiniSubSpec (diagXorCommCheckCode dOffs.offAllocSlotSlice) lib
    dOffs.offXorCommCheck cfg dataBits witBits
    (fun _ a => DiagXorCommPre cfg a) (fun _ a _ res => DiagXorCommPost dataBits a res)
    (fun a => diagXorCommMem (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0))
    (fun a => diagXorCommTime (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0))
  specCheckRamRow : MiniSubSpec (diagCheckRamRowCode cOffs.offReadBEData dOffs.offMaskSlot
      dOffs.offDecodeProbe dOffs.offDecodeRAMState dOffs.offStepRAMMicro dOffs.offAllocSlotSlice)
    lib dOffs.offCheckRamRow cfg dataBits witBits (fun m0 a => DiagCheckRamRowPre cfg m0 a)
    (fun m0 a _ res => DiagCheckRamRowPost cfg dataBits m0 a res)
    (fun a => diagCheckRamRowMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckRamRowTime (a.getD 2 0) (a.getD 3 0))
  specCheckLayersSorted : MiniSubSpec (diagCheckLayersSortedCode dOffs.offMaskSlot
      dOffs.offDecodeProbe dOffs.offProbeCE dOffs.offSortedMemStep dOffs.offAllocSlotSlice)
    lib dOffs.offCheckLayersSorted cfg dataBits witBits
    (fun m0 a => DiagCheckLayersSortedPre cfg m0 a)
    (fun m0 a _ res => DiagCheckLayersSortedPost cfg dataBits m0 a res)
    (fun a => diagCheckLayersSortedMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckLayersSortedTime (a.getD 2 0) (a.getD 3 0))
theorem diagSpecs_mono_lib {lib1 lib2 : List MiniInstr} {cOffs : CoreOffsets}
    {dOffs : DiagOffsets} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hext : CodeExtends lib1 lib2) (h : DiagSpecs lib1 cOffs dOffs cfg dataBits witBits) :
    DiagSpecs lib2 cOffs dOffs cfg dataBits witBits :=
  ⟨miniSubSpec_mono_lib hext h.specMaskSlot, miniSubSpec_mono_lib hext h.specProbeKeyCmp,
   miniSubSpec_mono_lib hext h.specDecodeProbe, miniSubSpec_mono_lib hext h.specProbeCE,
   miniSubSpec_mono_lib hext h.specSortedMemStep, miniSubSpec_mono_lib hext h.specDecodeRAMState,
   miniSubSpec_mono_lib hext h.specStepRAMALU08, miniSubSpec_mono_lib hext h.specStepRAMPhase5,
   miniSubSpec_mono_lib hext h.specStepRAMMicro, miniSubSpec_mono_lib hext h.specAllocSlotSlice,
   miniSubSpec_mono_lib hext h.specXorCommCheck, miniSubSpec_mono_lib hext h.specCheckRamRow,
   miniSubSpec_mono_lib hext h.specCheckLayersSorted⟩
private theorem diagMask_mono {L1 L2 : ℕ} (hL : L1 ≤ L2) :
    diagMaskMem L1 ≤ diagMaskMem L2 ∧ diagMaskTime L1 ≤ diagMaskTime L2 := by
  dsimp only [diagMaskMem, diagMaskBodyMem, diagMaskTime, diagMaskBodyTime]
  exact ⟨by nlinarith, by nlinarith⟩
private theorem diagAllocSlot_mono {w1 w2 c1 c2 : ℕ} (hw : w1 ≤ w2) (hc : c1 ≤ c2) :
    diagAllocSlotMem w1 c1 ≤ diagAllocSlotMem w2 c2 ∧
      diagAllocSlotTime w1 c1 ≤ diagAllocSlotTime w2 c2 := by
  dsimp only [diagAllocSlotMem, diagAllocSlotBodyMem, diagAllocSlotTime, diagAllocSlotBodyTime]
  have hm := Nat.mul_le_mul hc (by omega : w1 * 140 + 460 ≤ w2 * 140 + 460)
  have ht := Nat.mul_le_mul (by omega : c1 + 1 ≤ c2 + 1) (by omega : w1 * 80 + 240 ≤ w2 * 80 + 240)
  exact ⟨by omega, by omega⟩
private theorem diagXorComm_mono {w1 w2 u1 u2 L1 L2 rw1 rw2 : ℕ}
    (hw : w1 ≤ w2) (hu : u1 ≤ u2) (hL : L1 ≤ L2) (hr : rw1 ≤ rw2) :
    diagXorCommMem w1 u1 L1 rw1 ≤ diagXorCommMem w2 u2 L2 rw2 ∧
      diagXorCommTime w1 u1 L1 rw1 ≤ diagXorCommTime w2 u2 L2 rw2 := by
  have ha := diagAllocSlot_mono hw hr
  dsimp only [diagXorCommMem, diagXorCommBodyMem, diagXorCommTime, diagXorCommBodyTime]
  have hm := Nat.mul_le_mul hu (Nat.mul_le_mul (by omega : 2 * L1 + 1 ≤ 2 * L2 + 1)
    (by omega : diagAllocSlotMem w1 rw1 + rw1 * 120 + 220 ≤ diagAllocSlotMem w2 rw2 + rw2 * 120 +
      220))
  have ht1 := Nat.mul_le_mul (by omega : 2 * L1 + 2 ≤ 2 * L2 + 2) (by omega :
    diagAllocSlotTime w1 rw1 + (rw1 + 1) * 70 + 180 ≤ diagAllocSlotTime w2 rw2 + (rw2 + 1) * 70 +
      180)
  have ht := Nat.mul_le_mul (by omega : u1 + 1 ≤ u2 + 1) (by omega :
    (2 * L1 + 2) * (diagAllocSlotTime w1 rw1 + (rw1 + 1) * 70 + 180) + 60 ≤
    (2 * L2 + 2) * (diagAllocSlotTime w2 rw2 + (rw2 + 1) * 70 + 180) + 60)
  exact ⟨by omega, by omega⟩
private theorem diagCheckRamRow_mono {w1 w2 L1 L2 : ℕ} (hw : w1 ≤ w2) (hL : L1 ≤ L2) :
    diagCheckRamRowMem w1 L1 ≤ diagCheckRamRowMem w2 L2 ∧
      diagCheckRamRowTime w1 L1 ≤ diagCheckRamRowTime w2 L2 := by
  have hA30 := diagAllocSlot_mono hw (le_refl 30); have hA25 := diagAllocSlot_mono hw (le_refl 25)
  have hM := diagMask_mono hL
  dsimp only [diagCheckRamRowMem, diagCheckRamRowBodyMem, diagCheckRamRowTime,
    diagCheckRamRowBodyTime]
  exact ⟨by omega, by omega⟩
private theorem diagCheckLayersSorted_mono {w1 w2 L1 L2 : ℕ} (hw : w1 ≤ w2) (hL : L1 ≤ L2) :
    diagCheckLayersSortedMem w1 L1 ≤ diagCheckLayersSortedMem w2 L2 ∧
      diagCheckLayersSortedTime w1 L1 ≤ diagCheckLayersSortedTime w2 L2 := by
  have hM := diagMask_mono hL
  have hA5 := diagAllocSlot_mono hw (le_refl 5); have hA6 := diagAllocSlot_mono hw (le_refl 6)
  have hbc : Compression.bitonicLayerCount L1 ≤ Compression.bitonicLayerCount L2 := by
    rw [bitonicLayerCount_eq, bitonicLayerCount_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul hL (by omega))
  dsimp only [diagCheckLayersSortedMem, diagCheckLayersSortedBodyMem, diagCheckLayersSortedTime,
    diagCheckLayersSortedBodyTime, diagLayerStepMem, diagLayerStepTime]
  have hm := Nat.mul_le_mul (by omega : 2 * Compression.bitonicLayerCount L1 + L1 + 1 ≤
      2 * Compression.bitonicLayerCount L2 + L2 + 1)
    (by omega : diagMaskMem L1 + 3 * diagAllocSlotMem w1 5 + 3 * diagDecodeProbeMem +
      diagProbeCompareExchangeMem + 850 ≤ diagMaskMem L2 + 3 * diagAllocSlotMem w2 5 +
      3 * diagDecodeProbeMem + diagProbeCompareExchangeMem + 850)
  have ht := Nat.mul_le_mul (by omega : 2 * Compression.bitonicLayerCount L1 + L1 + 2 ≤
      2 * Compression.bitonicLayerCount L2 + L2 + 2)
    (by omega : diagMaskTime L1 + 3 * diagAllocSlotTime w1 5 + 3 * diagDecodeProbeTime +
      diagProbeCompareExchangeTime + 530 ≤ diagMaskTime L2 + 3 * diagAllocSlotTime w2 5 +
      3 * diagDecodeProbeTime + diagProbeCompareExchangeTime + 530)
  exact ⟨by omega, by omega⟩
private theorem diagCheckJobStream_mono {w1 w2 k1 k2 tb1 tb2 mo mt : ℕ}
    (hw : w1 ≤ w2) (hk : k1 ≤ k2) (htb : tb1 ≤ tb2) :
    diagCheckJobStreamMem w1 k1 tb1 mo ≤ diagCheckJobStreamMem w2 k2 tb2 mo ∧
      diagCheckJobStreamTime w1 k1 tb1 mt ≤ diagCheckJobStreamTime w2 k2 tb2 mt := by
  dsimp only [diagCheckJobStreamMem, diagCheckJobStreamBodyMem, diagJobIterMem,
    diagCheckJobStreamTime, diagCheckJobStreamBodyTime, diagJobIterTime]
  have hm2 := Nat.mul_le_mul (by omega : tb1 + 1 ≤ tb2 + 1)
    (by omega : k1 * 120 + w1 * 110 + mo + 450 ≤ k2 * 120 + w2 * 110 + mo + 450)
  have ht2 := Nat.mul_le_mul (by omega : tb1 + 2 ≤ tb2 + 2)
    (by omega : w1 * 60 + k1 * 70 + tb1 * 55 + mt + 420 ≤
      w2 * 60 + k2 * 70 + tb2 * 55 + mt + 420)
  exact ⟨by omega, by omega⟩
private theorem ite01_lt {cfg : MiniCfg} (P : Prop) [Decidable P] :
    (if P then 1 else 0) < 2 ^ cfg.W := by split_ifs <;> exact cW (by decide)
private theorem ite01_lt2 (P : Prop) [Decidable P] : (if P then 1 else 0) < 2 :=
  by split_ifs <;> decide
private theorem mul_01_lt2 {a b : ℕ} (ha : a < 2) (hb : b < 2) : a * b < 2 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
private theorem mul_01_ltW {cfg : MiniCfg} {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    a * b < 2 ^ cfg.W := lt_of_lt_of_le (mul_01_lt2 ha hb) (cW (by decide))
private theorem mul_ite01 (a b : Prop) [Decidable a] [Decidable b] :
    (if a then 1 else 0) * (if b then 1 else 0) = if a ∧ b then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
def diagMaxW (M : ℕ) : ℕ := 64 * Nat.clog 2 (M / 2 + 2)
def diagMaxL (M : ℕ) : ℕ := 2 * Nat.clog 2 (M / 2 + 2)
def diagMaxRW (M : ℕ) : ℕ := 31 + 5 * Compression.bitonicLayerCount (diagMaxL M)
private theorem diagH_pre_bounds {cfg : MiniCfg} {M : ℕ}
    (hn : 64 ≤ M / 2) (h200 : 2 ^ 200 * (M + 1) < 2 ^ cfg.W)
    (_hW2 : 2 * diagMaxW M + 5 < cfg.W) (hWp2 : 2 ^ (diagMaxW M + 2) < 2 ^ cfg.W) :
    7 ≤ Nat.clog 2 (M / 2 + 2) ∧ 1 ≤ diagMaxW M ∧ 64 ≤ diagMaxW M ∧
      2 ^ diagMaxW M < 2 ^ cfg.W ∧ 4 * diagMaxW M < 2 ^ cfg.W ∧
      M / 2 + 2 < 2 ^ cfg.W ∧ natRoot200 M + 1 < 2 ^ cfg.W ∧ 64 < 2 ^ cfg.W := by
  set c := Nat.clog 2 (M / 2 + 2); have hc7 : 7 ≤ c :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have hw64 : 64 ≤ diagMaxW M := by dsimp only [diagMaxW]; omega
  have h2w : 2 ^ diagMaxW M < 2 ^ cfg.W :=
    lt_trans (Nat.pow_lt_pow_right (by decide) (by omega)) hWp2
  have h4w : 4 * diagMaxW M < 2 ^ cfg.W := by
    have h1 : diagMaxW M < 2 ^ diagMaxW M := Nat.lt_two_pow_self
    have h2 : 4 * diagMaxW M < 2 ^ (diagMaxW M + 2) := by
      rw [Nat.pow_add, show (2 ^ 2 : ℕ) = 4 by decide]; omega
    exact lt_trans h2 hWp2
  have h200l : M + 1 ≤ 2 ^ 200 * (M + 1) := Nat.le_mul_of_pos_left _ (by decide)
  have h200r : 2 ^ 200 ≤ 2 ^ 200 * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hk := natRoot200_le M
  exact ⟨hc7, by omega, hw64, h2w, h4w, lt_of_le_of_lt (by omega) h200,
    lt_of_le_of_lt (by omega) h200,
    lt_trans (lt_of_lt_of_le (by decide : 64 < 2 ^ 200) h200r) h200⟩
private theorem diagH_prm_bounds {cfg : MiniCfg} {M R A u : ℕ}
    (hn : 64 ≤ M / 2) (hWp2 : 2 ^ (diagMaxW M + 2) < 2 ^ cfg.W)
    (hRpow : isPow2Bool R = true) (hApow : isPow2Bool A = true) (_hUpow : isPow2Bool u = true)
    (hRn : R ≤ M / 2) (hAn : A ≤ M / 2) (hUn : u ≤ M / 2) (hu16 : 16 ≤ u) :
    let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
    let nl := Compression.bitonicLayerCount L; let rw := 31 + 5 * nl
    let hdr := (4 + A) * w; let trBits := 4 * L * u * rw * w; let U := R * u
    1 ≤ R ∧ 1 ≤ A ∧ 1 ≤ L ∧ L ≤ diagMaxL M ∧ 4 * L < 2 ^ cfg.W ∧
      L * (L + 1) < 2 ^ w ∧ rw < 2 ^ w ∧ rw ≤ diagMaxRW M ∧
      hdr < 2 ^ w ∧ 4 * L * u < 2 ^ w ∧ rw * w < 2 ^ w ∧ trBits < 2 ^ w ∧
      hdr + trBits < 2 ^ w ∧ U < 2 ^ w ∧ u / 16 + w + 2 < 2 ^ cfg.W := by
  set n := M / 2; set c := Nat.clog 2 (n + 2); set w := diagMaxW M; set L :=
    Nat.clog 2 R + Nat.clog 2 u
  set nl := Compression.bitonicLayerCount L; set rw := 31 + 5 * nl
  have hc7 : 7 ≤ c := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have hRpos : 1 ≤ R := by
    simp only [isPow2Bool, Bool.and_eq_true,
    decide_eq_true_eq] at hRpow; exact hRpow.1
  have hApos : 1 ≤ A := by
    simp only [isPow2Bool, Bool.and_eq_true,
    decide_eq_true_eq] at hApow; exact hApow.1
  have hLu4 : 4 ≤ Nat.clog 2 u := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have hLpos : 1 ≤ L := by omega
  have hLc : L ≤ 2 * c := by
    have h1 : Nat.clog 2 R ≤ c := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 u ≤ c := Nat.clog_mono_right 2 (by omega)
    omega
  have hcPow : c < 2 ^ c := Nat.lt_two_pow_self
  have hcc : c * c < 2 ^ (2 * c) := by
    rw [two_mul,
    Nat.pow_add]; exact Nat.mul_lt_mul'' hcPow hcPow
  have hwPow : w < 2 ^ (c + 6) := by
    have : 64 * c < 64 * 2 ^ c := by omega
    rw [show 64 * 2 ^ c = 2 ^ 6 * 2 ^ c from rfl, ← Nat.pow_add] at this
    simpa [w, diagMaxW, c, Nat.add_comm] using this
  have h2w : 2 ^ w < 2 ^ cfg.W := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega)) hWp2
  have hnPow : n + 2 ≤ 2 ^ c := Nat.le_pow_clog (by decide) _
  have hPowW : ∀ {a b}, a < 2 ^ b → b ≤ w → a < 2 ^ w :=
    fun ha hb => lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hb)
  have hLL1 : L * (L + 1) < 2 ^ (4 * c) := by
    have h3 : L * (L + 1) ≤ 8 * (c * c) := by
      have : L * (L + 1) ≤ (2 * c) * (4 * c) := Nat.mul_le_mul hLc (by omega); nlinarith
    have h7 : 8 * (c * c) < 2 ^ (2 * c + 3) := by
      rw [Nat.pow_add,
      show (2 ^ 3 : ℕ) = 8 by decide]; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt h3 h7) (Nat.pow_le_pow_right (by decide) (by omega))
  have hrwPow : rw < 2 ^ (3 * c) := by
    have h1 : nl ≤ L * (L + 1) := by
      dsimp only [nl]; rw [bitonicLayerCount_eq]; exact Nat.div_le_self _ _
    have h2 : rw ≤ 64 * (c * c) := by
      dsimp only [rw]
      have : L * (L + 1) ≤ 2 * c * (2 * c + 1) := Nat.mul_le_mul hLc (by omega); nlinarith
    have h5 : 64 * (c * c) < 2 ^ (2 * c + 6) := by
      rw [Nat.pow_add,
      show (2 ^ 6 : ℕ) = 64 by decide]; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt h2 h5) (Nat.pow_le_pow_right (by decide) (by omega))
  have h4Lu : 4 * L * u < 2 ^ (3 * c) := by
    have h3 : 8 * c < 2 ^ (c + 3) := by rw [Nat.pow_add, show (2 ^ 3 : ℕ) = 8 by decide]; omega
    have h4 : (4 * L) * u < 2 ^ (c + 3) * 2 ^ c :=
      Nat.mul_lt_mul'' (lt_of_le_of_lt (by omega : 4 * L ≤ 8 * c) h3) (by omega : u < 2 ^ c)
    have h5 : 2 ^ (c + 3) * 2 ^ c = 2 ^ (2 * c + 3) := by rw [← Nat.pow_add]; ring_nf
    exact lt_of_lt_of_le (h5 ▸ h4) (Nat.pow_le_pow_right (by decide) (by omega))
  have hrww : rw * w < 2 ^ (5 * c) := by
    have h1 := Nat.mul_lt_mul'' hrwPow hwPow
    have h2 : 2 ^ (3 * c) * 2 ^ (c + 6) = 2 ^ (4 * c + 6) := by rw [← Nat.pow_add]; ring_nf
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) (by omega))
  have htr : 4 * L * u * rw * w < 2 ^ (8 * c) := by
    have h2 := Nat.mul_lt_mul'' h4Lu hrww
    rw [show 4 * L * u * rw * w = (4 * L * u) * (rw * w) by ring]
    rwa [← Nat.pow_add, show 3 * c + 5 * c = 8 * c by ring] at h2
  have hhdr : (4 + A) * w < 2 ^ (3 * c) := by
    have h1 : 4 + A < 2 ^ (c + 1) := by
      have : 4 ≤ 2 ^ c := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hc7)
      rw [Nat.pow_add]; omega
    have h2 := Nat.mul_lt_mul'' h1 hwPow
    have h3 : 2 ^ (c + 1) * 2 ^ (c + 6) = 2 ^ (2 * c + 7) := by rw [← Nat.pow_add]; ring_nf
    exact lt_of_lt_of_le (h3 ▸ h2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hw8c : 8 * c + 1 ≤ w := by dsimp only [w, diagMaxW, c, n] at *; omega
  have hsum : (4 + A) * w + 4 * L * u * rw * w < 2 ^ w := by
    have h1 : 2 ^ (3 * c) ≤ 2 ^ (8 * c) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (4 + A) * w + 4 * L * u * rw * w < 2 ^ (8 * c + 1) := by rw [Nat.pow_succ]; omega
    exact hPowW h2 hw8c
  have hU : R * u < 2 ^ w := by
    have h3 : R * u < 2 ^ (2 * c) := by
      rw [two_mul,
      Nat.pow_add]; exact Nat.mul_lt_mul'' (by omega) (by omega)
    exact hPowW h3 (by omega)
  have h4Lw : 4 * L < 2 ^ cfg.W :=
    lt_trans (lt_of_le_of_lt (by omega : 4 * L ≤ 8 * c) (lt_trans (by omega : 8 * c < w)
      Nat.lt_two_pow_self)) h2w
  have hrwMax : rw ≤ diagMaxRW M := by
    dsimp only [rw, diagMaxRW, nl]; rw [bitonicLayerCount_eq, bitonicLayerCount_eq]
    have := Nat.div_le_div_right (c := 2)
      (Nat.mul_le_mul (by dsimp only [diagMaxL, c, n] at *; omega)
      (by dsimp only [diagMaxL, c, n] at *; omega) :
        L * (L + 1) ≤ diagMaxL M * (diagMaxL M + 1))
    omega
  have huw : u / 16 + w + 2 < 2 ^ w := by
    have h1 : u / 16 ≤ n := le_trans (Nat.div_le_self _ _) hUn
    have h3 : 2 ^ c + 2 ^ (c + 6) < 2 ^ (c + 7) := by
      have : 2 ^ c < 2 ^ (c + 6) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [show c + 7 = (c + 6) + 1 by omega, Nat.pow_succ 2 (c + 6)]; omega
    exact hPowW (lt_trans (by omega : u / 16 + w + 2 < 2 ^ c + 2 ^ (c + 6)) h3) (by omega)
  exact ⟨hRpos, hApos, hLpos, hLc, h4Lw, hPowW hLL1 (by omega), hPowW hrwPow (by omega), hrwMax,
    hPowW hhdr (by omega), hPowW h4Lu (by omega), hPowW hrww (by omega), hPowW htr (by omega),
      hsum, hU, lt_trans huw h2w⟩
private theorem diagH_padOk_iff (dataBits : ℕ → Bool) (db n hdr trBits : ℕ) :
    ((List.finRange n).all fun idx =>
      if hdr + trBits ≤ idx.val then !(dataBits (db + idx.val)) else true) = true ↔
      ∀ t, hdr + trBits ≤ t → t < n → dataBits (db + t) = false := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies]; constructor
  · intro h t h1 h2; simpa [h1] using h ⟨t, h2⟩
  · intro h ⟨t, ht⟩; split_ifs with h1
    · simp [h t h1 ht]
    · rfl
private theorem diagH_rowsOk_iff (dataBits : ℕ → Bool) (n db w R A u i L rw simEnd : ℕ) :
    let numLayers := Compression.bitonicLayerCount L
    ((List.finRange u).all fun j =>
      diagRamRowBool dataBits n db ((4 + A) * w) w R A u i L rw simEnd j.val &&
      diagLayersSortedBool dataBits n db ((4 + A) * w) w R u i L numLayers rw j.val) =
      ((List.finRange u).all fun j =>
        let y : Fin n → Bool := fun x => dataBits (db + x.val)
        let slotWord : Fin u → ℕ → ℕ → ℕ :=
          fun j slot off => readFinBE y w ((4 + A) * w + ((j.val * (4 * L) + slot) * rw + off) * w)
        let r := i + R * j.val; let v : ℕ → ℕ := fun off => slotWord j 0 off
        let recvs : Fin u → Fin (2 * L - 1) → Fin rw →
          ℕ := fun j m d => slotWord j (3 + 2 * m.val) d.val
        let rcvVec : ℕ → ℕ → ℕ := fun mask off =>
          match diagMaskSlot L mask with
          | none => 0
          | some m => if hm : off < rw then recvs j m ⟨off, hm⟩ else 0
        let machZero := (List.finRange 25).all fun f => decide (v f.val = 0)
        let ramOk := match decodeProbeTuple v 25 with
          | none => false | some p0 => if p0.rowNum ≠ r then false
            else if r < R * A then machZero && decide (p0 = ⟨MemRegion.descr, r, r, true,
              readFinBE y w ((4 + r / R) * w)⟩)
            else if simEnd ≤ r then
              let outIdx := r - simEnd
              machZero && decide (p0.reg = MemRegion.out ∧ p0.addr = outIdx ∧ p0.isWrite = false ∧
                p0.val < 2)
            else match decodeRAMStateVec v with
            | none => false
            | some st =>
              let initOk := if r = R * A then decide (st = ramInitState) else true
              match stepRAMMicro w R A u r (v 24 == 1) p0.val st with
              | none => false
              | some (st', expectedProbe) =>
                let probeOk := decide (p0 = expectedProbe)
                let nextOk :=
                  if r + 1 < simEnd then
                    match diagMaskSlot L (r ^^^ (r + 1)) with
                    | none => false
                    | some _ => match decodeRAMStateVec (rcvVec (r ^^^ (r + 1))) with
                      | none => false | some stNext => decide (stNext = st')
                  else decide (st'.halted = some true)
                initOk && probeOk && nextOk
        let layerCheck := (List.finRange numLayers).all fun lIdx =>
          let (spanBit, strideBit) := (bitonicSchedule L).getD lIdx.val (0,
            0); let mask := 2 ^ strideBit
          match diagMaskSlot L mask, decodeProbeTuple v (25 + 5 * lIdx.val),
              decodeProbeTuple (rcvVec mask) (25 + 5 * lIdx.val),
                decodeProbeTuple v (25 + 5 * (lIdx.val + 1)) with
          | some _, some pSelf, some pMate,
            some pOut => decide (pOut = probeCompareExchange w spanBit strideBit r pSelf pMate)
          | _, _, _, _ => false
        let sortedOk := match decodeProbeTuple v (25 + 5 * numLayers) with
          | none => false
          | some pFinal =>
            let curVal := v (30 + 5 * numLayers)
            if r = 0 then sortedMemStepOk w false pFinal 0 pFinal curVal
            else match diagMaskSlot L ((r - 1) ^^^ r),
              decodeProbeTuple (rcvVec ((r - 1) ^^^ r)) (25 + 5 * numLayers) with
              | some _, some pPrev =>
                sortedMemStepOk w true pPrev (rcvVec ((r - 1) ^^^ r) (30 + 5 * numLayers)) pFinal
                  curVal
              | _, _ => false
        ramOk && layerCheck && sortedOk) := by
  dsimp only [diagRamRowBool, diagLayersSortedBool]
  refine congrArg _ (funext fun j => ?_)
  simp only [dite_eq_ite, Bool.and_assoc]
  let y : Fin n → Bool := fun x => dataBits (db + x.val)
  let v : ℕ → ℕ := fun off => readFinBE y w ((4 + A) * w + ((j.val * (4 * L) + 0) * rw + off) * w)
  let rcvM : Fin (2 * L - 1) → ℕ → ℕ := fun m off =>
    if off < rw then readFinBE y w ((4 + A) * w + ((j.val * (4 * L) + (3 + 2 * m.val)) * rw + off) *
      w) else 0
  refine congrArg₂ (· && ·) ?_ (congrArg₂ (· && ·) ?_ ?_)
  · cases decodeProbeTuple v 25 with
    | none => simp only
    | some p0 =>
      simp only
      by_cases h1 : p0.rowNum ≠ i + R * j.val
      · rw [if_pos h1, if_pos h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i + R * j.val < R * A
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : simEnd ≤ i + R * j.val
          · simp only [h3, ↓reduceIte]
          · simp only [h3, ↓reduceIte]
            cases decodeRAMStateVec v with
            | none => simp only
            | some st =>
              simp only
              cases stepRAMMicro w R A u (i + R * j.val) (v 24 == 1) p0.val st with
              | none => simp only
              | some _ =>
                simp only
                by_cases h4 : i + R * j.val + 1 < simEnd
                · simp only [h4, ↓reduceIte]
                  cases diagMaskSlot L ((i + R * j.val) ^^^ (i + R * j.val + 1)) with
                  | none => simp only
                  | some m =>
                    simp only
                    cases decodeRAMStateVec (rcvM m) with
                    | none => simp only
                    | some _ => simp only
                · simp only [h4, ↓reduceIte]
  · refine congrArg _ (funext fun lIdx => ?_)
    cases (bitonicSchedule L).getD lIdx.val (0, 0) with
    | mk _ sb =>
      simp only
      cases diagMaskSlot L (2 ^ sb) with
      | none => simp only
      | some m =>
        simp only
        cases decodeProbeTuple v (25 + 5 * lIdx.val) with
        | none => simp only
        | some _ =>
          cases decodeProbeTuple (rcvM m) (25 + 5 * lIdx.val) with
          | none => simp only
          | some _ =>
            cases decodeProbeTuple v (25 + 5 * (lIdx.val + 1)) with
            | none => simp only
            | some _ => simp only
  · cases decodeProbeTuple v (25 + 5 * Compression.bitonicLayerCount L) with
    | none => simp only
    | some _ =>
      simp only
      by_cases h0 : i + R * j.val = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        cases diagMaskSlot L ((i + R * j.val - 1) ^^^ (i + R * j.val)) with
        | none => simp only
        | some m =>
          simp only
          cases decodeProbeTuple (rcvM m) (25 + 5 * Compression.bitonicLayerCount L) with
          | none => simp only
          | some _ => simp only
def diagHCondRange : MiniExpr 24 :=
  .bin .mul (.bin .lt (.var 6) (.bin .add (.var 3) (.const 1)))
  (.bin .mul (.bin .lt (.var 7) (.bin .add (.var 3) (.const 1)))
    (.bin .mul (.bin .lt (.var 8) (.bin .add (.var 3) (.const 1)))
      (.bin .mul (.bin .lt (.const 15) (.var 8))
        (.bin .mul (.bin .lt (.var 7) (.bin .add (.bin .div (.var 8) (.const 16)) (.const 1)))
          (.bin .lt (.var 9) (.var 6))))))
def diagHPrmSteps : List (Fin 24 × MiniExpr 24) :=
  [(10, .bin .add (.clog2 (.var 6)) (.clog2 (.var 8))),
   (11, .bin .div (.bin .mul (.var 10) (.bin .add (.var 10) (.const 1))) (.const 2)),
   (12, .bin .add (.const 31) (.bin .mul (.const 5) (.var 11))),
   (13, .bin .mul (.bin .add (.const 4) (.var 7)) (.var 4)),
   (14, .bin .mul (.bin .mul (.bin .mul (.const 4) (.var 10)) (.var 8))
     (.bin .mul (.var 12) (.var 4))), (15, .bin .mul (.var 6) (.var 8)),
   (16, .bin .sub (.var 15) (.bin .div (.var 15) (.const 16)))]
def diagHSlotOffE : MiniExpr 24 := .bin .add (.var 13) (.bin .mul (.bin .add
  (.bin .mul (.bin .mul (.var 18) (.bin .mul (.const 4) (.var 10))) (.var 12)) (.const 29)) (.var
    4))
def diagHRowBody (cOffs : CoreOffsets) (dOffs : DiagOffsets) : List MiniInstr := dgSeqs [
  dgCall dOffs.offCheckRamRow (22 : Fin 24) [.var 20, .var 18, .var 4, .var 10],
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 22)),
  dgCall dOffs.offCheckLayersSorted (22 : Fin 24) [.var 20, .var 18, .var 4, .var 10],
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 22)),
  seqMini (((MiniExpr.bin .lt (.var 18) (.var 23) : MiniExpr 24)).compile 0) (ifJzMini (dgSeqs [
    dgCall cOffs.offReadBEData (22 : Fin 24) [.var 4, diagHSlotOffE, .var 1, .var 3],
    dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
      (.bin .mod (.var 22) (.const 2))]) []), dgSet (18 : Fin 24) (.bin .add (.var 18) (.const 1))]
def diagHPrmStores : List (MiniExpr 24 × MiniExpr 24) :=
  [(.const 0, .var 3), (.const 1, .var 1), (.const 2, .var 13), (.const 3, .var 4),
   (.const 4, .var 6), (.const 5, .var 7), (.const 6, .var 8), (.const 7, .var 9),
   (.const 8, .var 10), (.const 9, .var 11), (.const 10, .var 12), (.const 11, .var 15),
   (.const 12, .var 16)]
def diagHJSCheck (offCheckJobStream : ℕ) : List MiniInstr := dgGuardNz (K := 24)
  (.var 17) (dgSeqs [
  dgCall offCheckJobStream (22 : Fin 24)
    [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2],
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 22))])
def diagHAfterOut (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [ dgSets (K := 24)
      [(18, .const 0), (19, .var 8),
    (23, .bin .sub (.var 8) (.bin .div (.var 8) (.const 16)))],
  whileMini (((MiniExpr.bin .lt (.var 18)
    (.var 19) : MiniExpr 24)).compile 0) (diagHRowBody cOffs dOffs),
  diagHJSCheck offCheckJobStream]
def diagHAfterSt (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := seqMini (dgStores 20 diagHPrmStores)
    (seqMini (dgAlloc (21 : Fin 24) (.bin .div (.var 8) (.const 16)))
      (diagHAfterOut cOffs dOffs offCheckJobStream))
def diagHAfterComm (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr :=
  seqMini (dgAlloc (20 : Fin 24) (.const 13)) (diagHAfterSt cOffs dOffs offCheckJobStream)
def diagHPadOk (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [
  dgCall dOffs.offXorCommCheck (22 : Fin 24)
    [.var 3, .var 1, .var 13, .var 4, .var 8, .var 10, .var 12],
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 22)),
  dgGuardNz (K := 24) (.var 17) (diagHAfterComm cOffs dOffs offCheckJobStream)]
def diagHFit (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [
  dgSets (K := 24) [(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)],
  dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0)),
  dgGuardNz (K := 24) (.var 17) (diagHPadOk cOffs dOffs offCheckJobStream)]
def diagHPrmOk (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [ dgSets diagHPrmSteps,
  dgGuardNz (K := 24) (.bin .mul (.bin .lt (.const 0) (.var 10))
    (.bin .lt (.bin .add (.var 13) (.var 14)) (.bin .add (.var 3) (.const 1))))
    (diagHFit cOffs dOffs offCheckJobStream)]
def diagHW4Le (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [
  dgCall cOffs.offReadBEData (6 : Fin 24) [.var 4, .const 0, .var 1, .var 3],
  dgCall cOffs.offReadBEData (7 : Fin 24) [.var 4, .var 4, .var 1, .var 3],
  dgCall cOffs.offReadBEData (8 : Fin 24) [.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3],
  dgCall cOffs.offReadBEData (9 : Fin 24) [.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3],
  dgCall cOffs.offIsPow2 (22 : Fin 24) [.var 6], dgCall cOffs.offIsPow2 (23 : Fin 24) [.var 7],
  dgSet (22 : Fin 24) (.bin .mul (.var 22) (.var 23)),
    dgCall cOffs.offIsPow2 (23 : Fin 24) [.var 8],
  dgSet (22 : Fin 24) (.bin .mul (.var 22) (.var 23)),
    dgSet (22 : Fin 24) (.bin .mul (.var 22) diagHCondRange),
  dgGuardNz (K := 24) (.var 22) (diagHPrmOk cOffs dOffs offCheckJobStream)]
def diagHGe64 (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [
  dgSet (4 : Fin 24) (.bin .mul (.const 64) (.clog2 (.bin .add (.var 3) (.const 2)))),
  dgCall cOffs.offNatRoot200 (5 : Fin 24) [.var 0],
  dgGuardNz (K := 24) (.bin .lt (.bin .mul (.const 4) (.var 4)) (.bin .add (.var 3) (.const 1)))
    (diagHW4Le cOffs dOffs offCheckJobStream)]
def diagHWithOracleBody (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr := dgSeqs [
  dgSets (K := 24) [(17, .const 0), (3, .bin .div (.var 0) (.const 2))],
  dgGuardNz (K := 24) (.bin .lt (.const 63) (.var 3)) (diagHGe64 cOffs dOffs offCheckJobStream),
  seqMini ((MiniExpr.var 17 : MiniExpr 24).compile 0) freeFrameProg]
def diagHWithOracleCode (cOffs : CoreOffsets) (dOffs : DiagOffsets)
    (offCheckJobStream : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 3 24) (diagHWithOracleBody cOffs dOffs offCheckJobStream)
def diagHRowMem (M : ℕ) : ℕ := diagCheckRamRowMem (diagMaxW M) (diagMaxL M) +
  diagCheckLayersSortedMem (diagMaxW M) (diagMaxL M) + diagMaxW M * 140 + 700
def diagHRowTime (M : ℕ) : ℕ := diagCheckRamRowTime (diagMaxW M) (diagMaxL M) +
  diagCheckLayersSortedTime (diagMaxW M) (diagMaxL M) + diagMaxW M * 80 + 320
def diagHBodyMem (M maxOMem : ℕ) : ℕ :=
  (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + M / 32 +
    diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + (M / 2) * diagHRowMem M +
    diagCheckJobStreamMem (diagMaxW M) (natRoot200 M) (M / 32) maxOMem + 4000
def diagHBodyTime (M maxOTime : ℕ) : ℕ :=
  (M + 2) * 7100 + 4 * (diagMaxW M * 80) + (M / 2 + 1) * 50 +
    diagXorCommTime (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) +
    (M / 2 + 1) * (diagHRowTime M + 16) +
    diagCheckJobStreamTime (diagMaxW M) (natRoot200 M) (M / 32) maxOTime + 3500
def diagHMem (M maxOMem : ℕ) : ℕ := 24 + 4 + 14 * 3 + diagHBodyMem M maxOMem
def diagHTime (M maxOTime : ℕ) : ℕ := 2 + 6 * 3 + diagHBodyTime M maxOTime
def diagHEnv (M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prmPtr outPtr rd tmp : ℕ) : Fin 24 → ℕ
  | ⟨0, _⟩ => M | ⟨1, _⟩ => db | ⟨2, _⟩ => ctx | ⟨3, _⟩ => n
  | ⟨4, _⟩ => w | ⟨5, _⟩ => k | ⟨6, _⟩ => R | ⟨7, _⟩ => A
  | ⟨8, _⟩ => u | ⟨9, _⟩ => i | ⟨10, _⟩ => L | ⟨11, _⟩ => nl
  | ⟨12, _⟩ => rw | ⟨13, _⟩ => hdr | ⟨14, _⟩ => trBits | ⟨15, _⟩ => U
  | ⟨16, _⟩ => simEnd | ⟨17, _⟩ => ok | ⟨18, _⟩ => j | ⟨19, _⟩ => lim
  | ⟨20, _⟩ => prmPtr | ⟨21, _⟩ => outPtr | ⟨22, _⟩ => rd | ⟨23, _⟩ => tmp
  | ⟨_ + 24, h⟩ => absurd h (by omega)
private theorem diagH_upd6 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 6 v =
    diagHEnv M db ctx n w k v A u i L nl rw hdr trBits U simEnd ok j lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd7 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 7 v =
    diagHEnv M db ctx n w k R v u i L nl rw hdr trBits U simEnd ok j lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd8 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 8 v =
    diagHEnv M db ctx n w k R A v i L nl rw hdr trBits U simEnd ok j lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd9 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 9 v =
    diagHEnv M db ctx n w k R A u v L nl rw hdr trBits U simEnd ok j lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd17 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 17 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd v j lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd18 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 18 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok v lim prm out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd20 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 20 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j lim v out rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd21 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 21 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j lim prm v rd tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd22 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 22 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j lim prm out v tmp := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd23 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v : ℕ} :
    Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 23 v =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j lim prm out rd v := by
  funext x; fin_cases x <;> rfl
private theorem diagH_upd22_17 {M db ctx n w k R A u i L nl rw hdr trBits U simEnd
    ok j lim prm out rd tmp v22 v17 : ℕ} :
    Function.update (Function.update (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd
      ok j lim prm out rd tmp) 22 v22) 17 v17 =
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd v17 j lim prm out v22 tmp := by
  funext x; fin_cases x <;> rfl
def DiagHPre (cfg : MiniCfg) (CtxOk : List ℕ → ℕ → Prop) (m0 args : List ℕ) : Prop :=
  ∃ M dataBase oracleCtx,
    args = [M, dataBase, oracleCtx] ∧ dataBase + M / 2 ≤ cfg.M ∧
    2 ^ 200 * (M + 1) < 2 ^ cfg.W ∧ 2 * (64 * Nat.clog 2 (M / 2 + 2)) + 5 < cfg.W ∧
    2 ^ (64 * Nat.clog 2 (M / 2 + 2) + 2) < 2 ^ cfg.W ∧ CtxOk m0 oracleCtx
def DiagHPost (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (dataBits : ℕ → Bool) (args res : List ℕ) : Prop :=
  ∃ M dataBase oracleCtx, args = [M, dataBase, oracleCtx] ∧ res = [if diagHWithOracle qOracle M
      (fun j : Fin (M / 2) => dataBits (dataBase + j.val)) then 1 else 0]
private def DiagHPostAll (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp M maxOMem : ℕ) (target : Bool) (s0 : MiniState) (vs cs : List ℕ) (s : MiniState) : Prop :=
  ∃ (LocalMut : ℕ → Prop) (Δ : ℕ) (env : Fin 24 → ℕ),
    (∀ a, Mut a → LocalMut a) ∧
    Δ ≤ diagHBodyMem M maxOMem - 20 ∧ env 17 = (if target then 1 else 0) ∧
    MF cfg dataBits witBits LocalMut fp 24 s0 env vs cs Δ s
private theorem diagHPostAll_safe {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M maxOMem : ℕ} {target : Bool}
    {s0 s : MiniState} {vs cs : List ℕ}
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hp : DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs s) :
    cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem := by
  rcases hp with ⟨_, Δ, _, _, hΔ, _, hmf⟩
  have := hmf.2.2; dsimp only [diagHBodyMem] at *; exact ⟨hmf.1.1.hLen, by omega⟩
private theorem diagHPostAll_pc {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M maxOMem : ℕ} {target : Bool}
    {s0 s : MiniState} {vs cs : List ℕ} (p : ℕ)
    (hp : DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs s) :
    DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs { s with pc := p } := by
  rcases hp with ⟨LM, Δ, env, hSM, hΔ, h17, hmf⟩
  exact ⟨LM, Δ, env, hSM, hΔ, h17, mutFrameInv_with_pc p hmf⟩
private theorem diagH_falseToPost {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M maxOMem : ℕ} {target : Bool}
    {s0 s : MiniState} {vs cs : List ℕ} {env : Fin 24 → ℕ} {Δ : ℕ}
    (hΔ : Δ ≤ diagHBodyMem M maxOMem - 20) (ht : target = false) (h17 : env 17 = 0)
    (hmf : MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s) :
    DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs s :=
  ⟨Mut, Δ, env, fun _ ha => ha, hΔ, by rw [ht, h17]; rfl, hmf⟩
private theorem diagH_guardFalse {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M maxOMem T Δ : ℕ} {target : Bool} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin 24 → ℕ} (e : MiniExpr 24) (b : List MiniInstr)
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem) (ht : target = false)
    (h17 : env 17 = 0) (hT : e.timeCost + 12 ≤ T) (hΔ : Δ + e.memCost + 60 ≤ diagHBodyMem M
      maxOMem) (hSafe : ∀ s, MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s →
      e.safe cfg witBits s.mem env ∧ e.eval cfg witBits s.mem env = 0) :
    Mk lib cfg dataBits witBits (dgGuardNz e b)
      (MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs) T :=
  dgGuardNz_false_ok (e := e) (b := b) hT (fun _ => diagHPostAll_safe hs0Max)
    (fun p _ => diagHPostAll_pc p)
    (fun s hmf => by
      have := hmf.2.2; exact ⟨hmf, (hSafe s hmf).1, by omega, (hSafe s hmf).2⟩)
    (fun _ hmf' => diagH_falseToPost (by omega) ht h17 hmf')
private theorem diagH_prmStores_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {M db ctx k R A u i trBits prmPtr pu Δ maxOMem : ℕ}
    (_hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hΔBd : s0.mem.length + Δ + 430 ≤ cfg.maxMem) (hpp0 : s0.mem.length ≤ prmPtr)
    (hfpP : fp + 24 ≤ prmPtr) (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W)
    (hW2 : 2 * diagMaxW M + 5 < cfg.W) (_h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (hR1 : 1 ≤ R) (_hA1 : 1 ≤ A)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hu16 : 16 ≤ u) (hAu16 : A ≤ u / 16) (hiR : i < R)
    (hR2w : R < 2 ^ diagMaxW M) (hA2w : A < 2 ^ diagMaxW M) (hu2w : u < 2 ^ diagMaxW M)
    (hi2w : i < 2 ^ diagMaxW M) (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hnl2w : Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ diagMaxW M)
    (hrwW : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ diagMaxW M)
    (hhdrW : (4 + A) * diagMaxW M < 2 ^ diagMaxW M) (hUW : R * u < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (htrEq : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M) :
    let n := M / 2; let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
    let nl := Compression.bitonicLayerCount L; let rw := 31 + 5 * nl
    let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let MutP := fun a => Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)
    Mk lib cfg dataBits witBits (dgStores 20 diagHPrmStores)
      (fun s => prmPtr + 13 ≤ s.mem.length ∧ MF cfg dataBits witBits MutP fp 24 s0
          (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr 0 1 pu)
          vs cs Δ s)
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        prmPtr + 13 ≤ s.mem.length ∧ MF cfg dataBits witBits MutP fp 24 s0
          (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr 0 1 pu)
          vs cs (Δ + 416) s) 195 := by
  intro n w L nl rw hdr U simEnd MutP
  have hM_s0 : cfg.M < s0.mem.length := by have := cfg.minAddr_ge; omega
  have hM13 : ∀ t, t < 13 → prmPtr + t ≠ cfg.M := fun t _ => by omega
  have hwW : w < 2 ^ cfg.W := lt_trans (Nat.lt_two_pow_self) h2wW
  let env0 := diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr 0 1 pu
  have hds : Mk lib cfg dataBits witBits (dgStores 20 diagHPrmStores)
      (fun s => MF cfg dataBits witBits MutP fp 24 s0 env0 vs cs Δ s ∧
        prmPtr + 13 ≤ s.mem.length ∧ s.mem.length ≤ s0.mem.length + Δ)
      (fun s => MF cfg dataBits witBits MutP fp 24 s0 env0 vs cs (Δ + 416) s ∧
        prmPtr + 13 ≤ s.mem.length ∧ DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd)
      195 :=
    dgStores_mem_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs) (base := 20)
    (env := env0) (Δ := Δ) (len := 13) (Δ' := 416) (maxT := 195) diagHPrmStores
    (fun m => m.length ≤ s0.mem.length + Δ)
    (fun m1 => DiagPrmOk cfg m1 prmPtr n db hdr w R A u i L nl rw U simEnd) hpp0 hfpP hM13
    (fun _ _ _ => by
      dsimp only [diagHPrmStores, dgStoresSafe, MiniExpr.indep, MiniExpr.eval]
      repeat refine ⟨cW (by decide), trivial, by decide, ?_⟩
      exact trivial)
    (fun m0 m1 hm0L hm0B hm1L _ hvals => by
      change prmPtr + 13 ≤ m0.length at hm0L; change prmPtr + 13 ≤ m1.length at hm1L
      have hdbW : db < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMW
      refine ⟨⟨by simpa only [List.length_cons, List.length_nil] using hm1L,
          lt_of_le_of_lt hm0L (lt_of_le_of_lt (by omega) cfg.hMaxW),
          fun q hq => ?_⟩, hw1, hW2, hdbn, hL1,
        by have := Nat.clog_le_of_le_pow hR2w.le; have := Nat.clog_le_of_le_pow hu2w.le; omega,
        h4LW, rfl, rfl, rfl, rfl,
        hAu16, hu16, hR1, hiR, hUW, rfl, by simpa only [htrEq] using hFit2⟩
      have hq13 : q < 13 := by simpa only [List.length_cons, List.length_nil] using hq
      have hval := hvals q hq13
      change m1.getD (prmPtr + q) 0 =
        dgStoresEval cfg witBits m0 env0 (fun o => m0.getD (prmPtr + o) 0) diagHPrmStores q at hval
      have hEv : dgStoresEval cfg witBits m0 env0 (fun o => m0.getD (prmPtr + o) 0)
          diagHPrmStores q = [n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd][q] := by
        dsimp only [diagHPrmStores, dgStoresEval, MiniExpr.eval, env0, diagHEnv]
        interval_cases q <;> rfl
      rw [hEv] at hval; refine ⟨hM13 q hq13, hval, ?_⟩
      have hnW : n < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hn2W
      have hLW' : L < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h4LW
      have hsimW : simEnd < 2 ^ cfg.W := lt_of_le_of_lt (Nat.sub_le U (U / 16)) (lt_trans hUW h2wW)
      interval_cases q <;> first
        | exact hnW | exact hdbW | exact lt_trans hhdrW h2wW | exact hwW
        | exact lt_trans hR2w h2wW | exact lt_trans hA2w h2wW | exact lt_trans hu2w h2wW
        | exact lt_trans hi2w h2wW | exact hLW' | exact lt_trans hnl2w h2wW
        | exact lt_trans hrwW h2wW | exact lt_trans hUW h2wW | exact hsimW)
    (by decide) (by decide) (by dsimp only [diagHPrmStores, dgStoresMem, MiniExpr.memCost]; omega)
  intro code
  exact miniStateOk_mono (fun s ⟨h1, h2⟩ => ⟨h2, h1, h2.2.2⟩)
    (fun s ⟨hf', hl', hpr⟩ => ⟨hpr, hl', hf'⟩) le_rfl hds
private theorem diagH_rowChkMul_ok {lib : List MiniInstr} {cfg : MiniCfg} {MutH : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {sub : List MiniInstr} {entryOff : ℕ}
    {chkFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {memE timeE : List ℕ → ℕ} {P : List ℕ → Prop}
    {prmPtr j' n db hdr w R A u i L nl rw U simEnd maxEx maxTm Δa Δb ok0 : ℕ}
    {env : Fin 24 → ℕ} (b : Bool) (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits
      (fun m0 a => ∃ pp j0 n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0,
        a = [pp, j0, w0, L0] ∧ j0 < u0 ∧
        DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0)
      (fun m0 a _ res => ∃ pp j0 w0 L0, a = [pp, j0, w0, L0] ∧
        ∀ n0 db0 hd0 R0 A0 u0 i0 nl0 rw0 U0 se0,
          DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 → j0 < u0 →
          res = [if chkFn n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 j0 then 1 else 0])
      memE timeE)
    (hPFr : ∀ s s', P s.mem → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → P s'.mem)
    (hPm : ∀ m, P m → DiagPrmOk cfg m prmPtr n db hdr w R A u i L nl rw U simEnd)
    (he20 : env 20 = prmPtr) (he18 : env 18 = j') (he4 : env 4 = w) (he10 : env 10 = L)
    (he17 : env 17 = ok0) (hok2 : ok0 < 2) (hj' : j' < u)
    (hEm : memE [prmPtr, j', w, L] ≤ maxEx) (hEt : timeE [prmPtr, j', w, L] ≤ maxTm)
    (hMax : s0.mem.length + Δa + maxEx + 84 ≤ cfg.maxMem) (hΔ : Δa + maxEx + 80 ≤ Δb)
    (hChk : chkFn n db hdr w R A u i L nl rw U simEnd j' = b) : let rd1 := if b then 1 else 0
    Mk lib cfg dataBits witBits
      (dgSeqs [dgCall entryOff (22 : Fin 24) [.var 20, .var 18, .var 4, .var 10],
        dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 22))])
      (fun s => P s.mem ∧ MF cfg dataBits witBits MutH fp 24 s0 env vs cs Δa s)
      (fun s => P s.mem ∧ MF cfg dataBits witBits MutH fp 24 s0
        (Function.update (Function.update env 22 rd1) 17 (ok0 * rd1)) vs cs Δb s)
      (maxTm + 39) := by
  intro rd1
  let Mf := fun env' Δ' s => MF cfg dataBits witBits MutH fp 24 s0 env' vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits
  have hSub' := miniSubSpec_post_of_pre hSub
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, hj, hp⟩ ⟨_, _, _, _, ha', hfn⟩ =>
      by rw [ha] at ha'; simp only [List.cons.injEq, and_true] at ha'
         rcases ha' with ⟨rfl, rfl, rfl, rfl⟩
         rw [hfn _ _ _ _ _ _ _ _ _ _ _ hp hj]; rfl)
  have hC : Mk (dgCall entryOff 22 [.var 20, .var 18, .var 4,
    .var 10]) (fun s => P s.mem ∧ Mf env Δa s)
      (fun s => P s.mem ∧ Mf (Function.update env 22 rd1) (Δa + maxEx + 52) s) (maxTm + 25) :=
    dgCallMem_ok hSub'
      (fun _ _ _ hfr ⟨p', j'', n', d', hd', w', R', A', u', i', L', nl', rw', U', s', h1, h2,
        hPm'⟩ =>
        ⟨p', j'', n', d', hd', w', R', A', u', i', L', nl', rw', U', s', h1, h2,
          ⟨arrOk_frameFalse hfr hPm'.1, hPm'.2⟩⟩)
      (fun _ _ _ _ _ h01 _ ⟨hp1, hlen⟩ =>
        ⟨fun ⟨p', j'', n', d', hd', w', R', A', u', i', L', nl', rw', U', s', h1, h2, hPm'⟩ => by
          obtain ⟨_, _, _, _, ha2, hfn⟩ := hp1 ⟨p', j'', n', d', hd', w', R', A', u', i', L',
            nl', rw', U', s', h1, h2, ⟨arrOk_frameFalse h01 hPm'.1, hPm'.2⟩⟩
          rw [h1] at ha2; simp only [List.cons.injEq, and_true] at ha2
          rcases ha2 with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨p', j'', w', L', h1, fun n2 d2 hd2 R2 A2 u2 i2 nl2 rw2 U2 s2 hPm2 hj2 =>
            hfn n2 d2 hd2 R2 A2 u2 i2 nl2 rw2 U2 s2 ⟨arrOk_frameFalse h01 hPm2.1, hPm2.2⟩ hj2⟩,
              hlen⟩) (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2)
      (Δ := Δa) (maxExtra := maxEx) (maxTime := maxTm) (maxΔ := maxEx + 52) (maxT := maxTm + 25)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (fun s ⟨hp, hmf⟩ => by
        have := hmf.2.2
        have hAm : argsMemCost ([.var 20, .var 18, .var 4,
          .var 10] : List (MiniExpr 24)) = 32 := rfl
        have hAr : evalArgs cfg witBits s.mem env [.var 20, .var 18, .var 4, .var 10] =
            [prmPtr, j', w, L] := by simp only [evalArgs, List.map, MiniExpr.eval, he20, he18,
              he4, he10]
        refine ⟨env, hmf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨prmPtr, j', n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd, hAr, hj', hPm s.mem hp⟩,
          by rw [hAr]; exact hEm, by rw [hAr]; exact hEt, by rw [hAr, hAm]; omega,
          fun s' rv hf' hfr ⟨hp1, _⟩ => ?_⟩
        obtain ⟨_, _, _, _, ha2, hfn⟩ := hp1 ⟨prmPtr, j', n, db, hdr, w, R, A, u, i, L, nl,
          rw, U, simEnd, hAr, hj', hPm s.mem hp⟩
        rw [hAr] at ha2; simp only [List.cons.injEq, and_true] at ha2
        rcases ha2 with ⟨rfl, rfl, rfl, rfl⟩
        have hrv := hfn n db hdr R A u i nl rw U simEnd (hPm s.mem hp) hj'
        rw [hChk] at hrv; injection hrv with erv _; subst erv
        exact ⟨hPFr s s' hp hfr, mutFrameInv_mono_delta (by omega) hf'⟩)
  have hM : Mk (dgSet 17 (.bin .mul (.var 17) (.var 22)))
      (fun s => P s.mem ∧ Mf (Function.update env 22 rd1) (Δa + maxEx + 52) s) (fun s => P s.mem ∧
        Mf (Function.update (Function.update env 22 rd1) 17 (ok0 * rd1)) Δb s) 14 :=
    miniStateOk_mono (fun s ⟨h1, h2⟩ => ⟨h2, h1⟩)
      (fun s ⟨h1, h2⟩ => ⟨h2, mutFrameInv_mono_delta (by omega) h1⟩) le_rfl
      (dgSet_mut_ok (i := 17) (e := .bin .mul (.var 17) (.var 22)) (Δ := Δa + maxEx + 52) (Δ' :=
        28) (maxT := 14) (P := fun s => P s.mem) (Q := fun s => P s.mem) (by decide) (by decide)
        (by dsimp only [MiniExpr.memCost]; omega) (fun s _ hp => by
          have hrd : rd1 < 2 := by dsimp only [rd1]; split_ifs <;> decide
          exact ⟨⟨oMl, trivial, trivial, by
              change Function.update env 22 rd1 17 * Function.update env 22 rd1 22 < 2 ^ cfg.W
              rw [Function.update_of_ne (by decide), Function.update_self, he17]
              exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : ok0 ≤ 1) (by omega : rd1 ≤ 1))
                (lt_trans (by decide : 1 * 1 < 2) cW2)⟩,
            by simp [MiniExpr.eval, miniBinEval, he17], fun _ hfr => hPFr _ _ hp hfr⟩))
  intro code
  exact miniStateOk_seq hC hM
private theorem dgCallJobStream_ok {jsProg lib : List MiniInstr} {cfg : MiniCfg}
    {MutH : ℕ → Prop} {dataBits witBits : ℕ → Bool} {offJS maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec jsProg lib offJS cfg dataBits witBits
      (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp w k u outPtr ctx ΔJS0 ΔJS1 : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {outBits : ℕ → Bool} {envOf : ℕ → Fin 24 → ℕ} {envOut : Fin 24 → ℕ}
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx)
    (hMemMax : s0.mem.length + ΔJS0 + 44 + diagCheckJobStreamMem w k (u / 16) maxOMem + 20 ≤
      cfg.maxMem)
    (hΔ1 : ΔJS0 + (diagCheckJobStreamMem w k (u / 16) maxOMem + 64) = ΔJS1)
    (hw1 : 1 ≤ w) (hwW : 2 ^ w < 2 ^ cfg.W) (hkW : k + 1 < 2 ^ cfg.W)
    (hu16W : u / 16 + w + 2 < 2 ^ cfg.W)
    (hEnv : ∀ rdV, envOf rdV 4 = w ∧ envOf rdV 5 = k ∧ envOf rdV 8 = u ∧
      envOf rdV 21 = outPtr ∧ envOf rdV 2 = ctx ∧
      Function.update (envOf rdV) 22
        (if checkJobStreamWith qOracle w k outBits (u / 16) 0 (u / 16 + 1) then 1 else 0) =
        envOut) :
    Mk lib cfg dataBits witBits (dgCall (K := 24) offJS 22
        [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2])
      (fun s => ∃ rdV, BoolArrOk cfg s.mem outPtr (u / 16) outBits ∧
        MF cfg dataBits witBits MutH fp 24 s0 (envOf rdV) vs cs ΔJS0 s)
      (fun s => MF cfg dataBits witBits MutH fp 24 s0 envOut vs cs ΔJS1 s)
      (diagCheckJobStreamTime w k (u / 16) maxOTime + 40) := by
  have hJSSub := miniSubSpec_post_of_pre hJobStream
    (by rintro _ _ _ _ _ ⟨_, _, _, _, _, _, rfl⟩; rfl)
  have hAm : argsMemCost ([.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21,
      .var 2] : List (MiniExpr 24)) = 44 := rfl
  have hAt : argsTimeCost ([.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21,
      .var 2] : List (MiniExpr 24)) ≤ 33 := by decide
  intro code'
  exact dgCallMem_ok hJSSub
    (fun m0 m1 _ hfr ⟨w', k', tb', op', cx', ob', ha', hw', hwW', hkW', htbW', hob', hcx'⟩ =>
      ⟨w', k', tb', op', cx', ob', ha', hw', hwW', hkW', htbW', boolArrOk_frameFalse hfr hob',
        hCtxMono m0.mem m1.mem cx' hcx' hfr.1 (fun a ha hne => hfr.2 a ha (fun h => h) hne)⟩)
    (fun m0 m1 _ _ _ h01 _ ⟨hp1, hlen⟩ =>
      ⟨fun ⟨w', k', tb', op', cx', ob', ha', hw', hwW', hkW', htbW', hob', hcx'⟩ => by
        obtain ⟨_, _, _, _, cx2, ha2, hres⟩ := hp1 ⟨w', k', tb', op', cx', ob', ha', hw', hwW',
          hkW', htbW', boolArrOk_frameFalse h01 hob',
          hCtxMono m0.mem m1.mem cx' hcx' h01.1 (fun a ha hne => h01.2 a ha (fun h => h) hne)⟩
        rw [ha'] at ha2; simp only [List.cons.injEq, and_true] at ha2
        rcases ha2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨w', k', tb', op', cx', by rw [ha'], ?_⟩
        rw [hres]
        exact congrArg (fun b : Bool => [if b then 1 else 0])
          (checkJobStreamWith_congr qOracle w' k' tb'
            (f := fun j => m1.mem.getD (op' + j) 0 == 1)
            (g := fun j => m0.mem.getD (op' + j) 0 == 1) (fun q hq => by
              have hb := boolArrOk_get hob' hq
              have hg := h01.2 (op' + q) hb.1 (fun h => h) hb.2.1
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]) 0 (tb' + 1)),
          hlen⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2)
    (Δ := ΔJS0) (maxExtra := diagCheckJobStreamMem w k (u / 16) maxOMem)
    (maxTime := diagCheckJobStreamTime w k (u / 16) maxOTime)
    (maxΔ := diagCheckJobStreamMem w k (u / 16) maxOMem + 64)
    (maxT := diagCheckJobStreamTime w k (u / 16) maxOTime + 40)
    (by rw [hAm]; omega) (by omega)
    (fun s ⟨rdV, hob, hmf⟩ => by
      obtain ⟨e4, e5, e8, e21, e2, eUpd⟩ := hEnv rdV
      have hArgs : evalArgs cfg witBits s.mem (envOf rdV)
          [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2] =
          [w, k, u / 16, outPtr, ctx] := by
        simp only [evalArgs, MiniExpr.eval, miniBinEval, e4, e5, e8, e21, e2, List.map]; rfl
      have hfrO := memFrame_orig_of_mutFrame hOrigFp hOrigFr hmf
      have hctxS := hCtxMono orig.mem s.mem ctx hctxO hfrO.1
        (fun a ha hne => hfrO.2 a ha (fun h => h) hne)
      have hs := hmf.2.2
      refine ⟨envOf rdV, hmf, ⟨trivial, trivial, ⟨oDv, trivial, cW (by decide), trivial⟩,
          trivial, trivial, trivial⟩,
        ⟨w, k, u / 16, outPtr, ctx, outBits, hArgs, hw1, hwW, hkW, hu16W, hob, hctxS⟩,
        by rw [hArgs]; exact le_rfl, by rw [hArgs]; exact le_rfl,
        by rw [hAm, hArgs]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some]; linarith only [hs, hMemMax],
        fun s' rv hf' _ ⟨hp1, _⟩ => ?_⟩
      obtain ⟨_, _, _, _, _, ha2, hres⟩ := hp1 ⟨w, k, u / 16, outPtr, ctx, outBits, hArgs, hw1,
        hwW, hkW, hu16W, hob, hctxS⟩
      rw [hArgs] at ha2; cases ha2
      have hcon := checkJobStreamWith_congr qOracle w k (u / 16)
        (f := fun q => s.mem.getD (outPtr + q) 0 == 1) (g := outBits) (fun q hq => by
          have hb := boolArrOk_get hob hq; rw [hb.2.2]; cases outBits q <;> rfl) 0 (u / 16 + 1)
      rw [hcon] at hres; injection hres with erv _; subst erv
      rw [eUpd, hΔ1] at hf'; exact hf')
private theorem diagH_jsGuard_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx R A u i trBits prmPtr outPtr ΔRow1 : ℕ} {s0 orig : MiniState}
    {vs cs : List ℕ} {rowsOkB target : Bool} {outBits : ℕ → Bool}
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hpp0 : s0.mem.length ≤ prmPtr) (hopP : prmPtr + 13 ≤ outPtr)
    (hΔRow1 : ΔRow1 ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + M / 32 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) +
      (M / 2) * diagHRowMem M + 3058)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hkW : natRoot200 M + 1 < 2 ^ cfg.W)
    (h64W : 64 < 2 ^ cfg.W) (hUn : u ≤ M / 2) (hu16W : u / 16 + diagMaxW M + 2 < 2 ^ cfg.W)
    (htF_rows : rowsOkB = false → target = false)
    (htT_rows : rowsOkB = true →
      target = checkJobStreamWith qOracle (diagMaxW M) (natRoot200 M) outBits
        (u / 16) 0 (u / 16 + 1)) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let outStart := u - u / 16
    let MutH : ℕ → Prop := fun a =>
      (Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) ∨ (outPtr ≤ a ∧ a < outPtr + u / 16)
    let Er : ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok j rd =>
      diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j u prmPtr outPtr rd outStart
    Mk lib cfg dataBits witBits (diagHJSCheck offCheckJobStream)
      (fun s => ∃ rdV, outPtr + u / 16 ≤ s.mem.length ∧
        (∀ t, outStart ≤ t → t < u →
          s.mem.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0) ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er (if rowsOkB then 1 else 0) u rdV) vs cs ΔRow1 s)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs)
      (diagCheckJobStreamTime w k (u / 16) maxOTime + 70) := by
  intro n w k L nl rw hdr U simEnd outStart MutH Er
  let Env := diagHEnv M db ctx n
  let Mf := fun env' Δ' s => MF cfg dataBits witBits MutH fp 24 s0 env' vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  have hwW : w < 2 ^ cfg.W := lt_trans (Nat.lt_two_pow_self) h2wW
  have hOutNeM : ∀ a, outPtr ≤ a → a ≠ cfg.M := fun _ _ => by have := cfg.minAddr_ge; omega
  have hSM_H : ∀ a, Mut a → MutH a := fun _ ha => Or.inl (Or.inl ha)
  have hRow1Max0 : ΔRow1 + 40 ≤ diagHBodyMem M maxOMem := by
    clear hJobStream hCtxMono hOrigFr hctxO hs0Max hMinFp hfpS0 hpp0 hopP hw1 h2wW hkW h64W hUn
    clear hu16W htF_rows htT_rows hOutNeM hSM_H hwW
    dsimp only [diagHBodyMem]; omega
  dsimp only [diagHJSCheck]
  intro code' he'
  by_cases hRowsF : rowsOkB = false
  · have htF : target = false := htF_rows hRowsF
    exact dgGuardNz_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
      (condE := (.var 17 : MiniExpr 24))
      (body := dgSeqs [dgCall (K := 24) offCheckJobStream 22
          [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (Pre := fun s => ∃ rdV, outPtr + u / 16 ≤ s.mem.length ∧
        (∀ t, outStart ≤ t → t < u →
          s.mem.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0) ∧
        Mf (Er (if rowsOkB then 1 else 0) u rdV) ΔRow1 s)
      (BodyPre := fun _ => False) (Post := Post) (BBody := 10)
      (maxT := diagCheckJobStreamTime w k (u / 16) maxOTime + 70)
      (by dsimp only [MiniExpr.timeCost]; omega)
      (fun _ ⟨rdV, _, _, hmf⟩ => by
        have hs := hmf.2.2
        refine ⟨_, ΔRow1, hmf, trivial,
          by dsimp only [MiniExpr.memCost]; linarith only [hs, hRow1Max0, hs0Max],
          fun s' hmf' _ => ⟨fun _ =>
            ⟨MutH, ΔRow1 + 8, _, hSM_H,
              Nat.le_sub_of_add_le (by linarith only [hRow1Max0]),
              by simp only [htF, hRowsF]; rfl, hmf'⟩,
            fun hnz => by
              dsimp only [MiniExpr.eval, Er, Env, diagHEnv] at hnz
              simp only [hRowsF, Bool.false_eq_true, ↓reduceIte] at hnz; exact absurd rfl hnz⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun _ hp => diagHPostAll_safe hs0Max hp) (fun p _ hp => diagHPostAll_pc p hp) he'
  have hRowsT : rowsOkB = true := by cases h : rowsOkB <;> [exact absurd h hRowsF; rfl]
  let ΔJS0 := ΔRow1 + 10
  let outOkB := checkJobStreamWith qOracle w k outBits (u / 16) 0 (u / 16 + 1)
  let okJS := if outOkB then 1 else 0
  let ΔJS1 := ΔJS0 + diagCheckJobStreamMem w k (u / 16) maxOMem + 64
  have hTargetEq : target = outOkB := htT_rows hRowsT
  have hu32 : u / 16 ≤ M / 32 :=
    le_trans (Nat.div_le_div_right hUn) (by rw [Nat.div_div_eq_div_mul])
  have hJSm1 := (diagCheckJobStream_mono (mo := maxOMem) (mt := maxOTime)
    (le_refl w) (le_refl k) hu32).1
  dsimp only [w, k] at hJSm1
  have hRow1Max : ΔRow1 + diagCheckJobStreamMem w k (u / 16) maxOMem + 128 ≤
      diagHBodyMem M maxOMem := by
    clear hJobStream hCtxMono hOrigFr hctxO hs0Max hMinFp hfpS0 hpp0 hopP hw1 h2wW hkW h64W
    clear hUn hu16W htF_rows htT_rows hOutNeM hSM_H hwW hTargetEq hRow1Max0 hu32
    dsimp only [w, k]; dsimp only [diagHBodyMem]; omega
  have hCallJS : Mk (dgCall (K := 24) offCheckJobStream 22
        [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2])
      (fun s => ∃ rdV, BoolArrOk cfg s.mem outPtr (u / 16) outBits ∧ Mf (Er 1 u rdV) ΔJS0 s)
      (fun s => Mf (Er 1 u okJS) ΔJS1 s) (diagCheckJobStreamTime w k (u / 16) maxOTime + 40) :=
    dgCallJobStream_ok (MutH := MutH) (envOf := Er 1 u) (envOut := Er 1 u okJS) hCtxMono hJobStream
      hOrigFp hOrigFr hctxO (by dsimp only [ΔJS0]; linarith only [hRow1Max, hs0Max])
      (Nat.add_assoc _ _ _).symm hw1 h2wW hkW hu16W
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, diagH_upd22⟩)
  let ΔJS2 := ΔJS1 + 28
  have hMulJS : Mk (dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22)))
      (fun s => Mf (Er 1 u okJS) ΔJS1 s) Post 14 := miniStateOk_mono (fun _ h => h)
      (fun _ hmf => ⟨MutH, ΔJS2, _, hSM_H,
        Nat.le_sub_of_add_le (by dsimp only [ΔJS2, ΔJS1, ΔJS0]; linarith only [hRow1Max]),
        by simp only [hTargetEq, okJS]; cases outOkB <;> rfl, hmf⟩) le_rfl
      (dgSet_mul_ok (i := 17) (a := 17) (b := 22) (env := Er 1 u okJS) (env' := Er okJS u okJS)
        (Δ := ΔJS1) (Δ1 := ΔJS2) le_rfl
        (by dsimp only [ΔJS1, ΔJS0]; linarith only [hRow1Max, hs0Max])
        (by dsimp only [Er, Env, diagHEnv, okJS]
            have h2W := cW (cfg := cfg) (k := 2) (by decide); split_ifs <;> omega)
        (by change Function.update (Er 1 u okJS) 17 (1 * okJS) = Er okJS u okJS
            rw [Nat.one_mul]; exact diagH_upd17))
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
    (dgGuardNz_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
      (condE := (.var 17 : MiniExpr 24))
      (body := dgSeqs [dgCall (K := 24) offCheckJobStream 22
          [.var 4, .var 5, .bin .div (.var 8) (.const 16), .var 21, .var 2],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (Pre := fun s => ∃ rdV, outPtr + u / 16 ≤ s.mem.length ∧
        (∀ t, outStart ≤ t → t < u →
          s.mem.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0) ∧
        Mf (Er (if rowsOkB then 1 else 0) u rdV) ΔRow1 s)
      (BodyPre := fun s => ∃ rdV, BoolArrOk cfg s.mem outPtr (u / 16) outBits ∧
        Mf (Er 1 u rdV) ΔJS0 s)
      (Post := Post) (BBody := diagCheckJobStreamTime w k (u / 16) maxOTime + 54)
      (maxT := diagCheckJobStreamTime w k (u / 16) maxOTime + 70)
      (by dsimp only [MiniExpr.timeCost]; omega) (fun s ⟨rdV, hol, hot, hmf⟩ => by
        have hs := hmf.2.2
        refine ⟨_, ΔRow1, hmf, trivial,
          by dsimp only [MiniExpr.memCost]; linarith only [hs, hRow1Max0, hs0Max],
          fun s' hmf' hfr => ?_⟩
        have hArr : BoolArrOk cfg s'.mem outPtr (u / 16) outBits := by
          refine ⟨by simpa only [List.length_map, List.length_range] using le_trans hol hfr.1,
            ?_, fun q hq => ?_⟩
          · rw [show ((List.range (u / 16)).map fun i => if outBits i then 1 else 0).length =
                u / 16 by simp]
            exact lt_of_le_of_lt (le_trans (le_trans hol hfr.1) hmf'.2.2)
              (lt_of_le_of_lt (by dsimp only [MiniExpr.memCost]; linarith only [hRow1Max0, hs0Max])
                cfg.hMaxW)
          · have hq16 : q < u / 16 := by simpa using hq
            have hg := hfr.2 (outPtr + q) (by omega) (fun h => h) (hOutNeM _ (by omega))
            have hot' := hot (outStart + q) (by omega) (by omega)
            rw [show outStart + q - outStart = q by omega] at hot'
            simp only [List.getElem_map, List.getElem_range]
            refine ⟨hOutNeM _ (by omega), ?_, by split_ifs <;> exact cW (by decide)⟩
            rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; simpa using hot'
        have h1e : Er (if rowsOkB then 1 else 0) u rdV = Er 1 u rdV := by simp [hRowsT]
        exact ⟨fun h0 => by
            dsimp only [MiniExpr.eval, Er, Env, diagHEnv] at h0
            simp only [hRowsT, ↓reduceIte] at h0; exact absurd h0 (by decide),
          fun _ => ⟨rdV, hArr, by
            rw [h1e] at hmf'
            exact mutFrameInv_mono_delta (by dsimp only [ΔJS0, MiniExpr.memCost]; omega) hmf'⟩⟩)
      (miniStateOk_seq hCallJS hMulJS) (fun _ hp => diagHPostAll_safe hs0Max hp)
      (fun p _ hp => diagHPostAll_pc p hp)) he'
private theorem diagH_rowIfOut_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    {fp M db ctx R A u i trBits prmPtr outPtr j' okLay rdIn ΔI4 : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hpp0 : s0.mem.length ≤ prmPtr) (hopP : prmPtr + 13 ≤ outPtr)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (_h64W : 64 < 2 ^ cfg.W) (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (hj' : j' < u)
    (hCurMax : s0.mem.length + (ΔI4 + 18 + (diagMaxW M * 140 + 326 + 50)) + 22 ≤ cfg.maxMem) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let outStart := u - u / 16; let ΔI5 := ΔI4 + 18 + (w * 140 + 326 + 50)
    let MutH : ℕ → Prop := fun a =>
      (Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) ∨ (outPtr ≤ a ∧ a < outPtr + u / 16)
    let Er : ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok j rd =>
      diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j u prmPtr outPtr rd outStart
    let slotWord29 : ℕ → ℕ := fun row =>
      readFinBE (fun x : Fin n => dataBits (db + x.val)) w (hdr + ((row * (4 * L)) * rw + 29) * w)
    let outBits : ℕ → Bool := fun q =>
      if q < u / 16 then
        let row := outStart + q
        if row < u then decide (slotWord29 row % 2 = 1) else false
      else false
    let RowBase : ℕ → List ℕ → Prop := fun jj m =>
      DiagPrmOk cfg m prmPtr n db hdr w R A u i L nl rw U simEnd ∧ outPtr + u / 16 ≤ m.length ∧
      ∀ t, outStart ≤ t → t < jj → t < u →
        m.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0
    Mk lib cfg dataBits witBits
      (seqMini ((MiniExpr.bin .lt (.var 18) (.var 23) : MiniExpr 24).compile 0)
        (ifJzMini (dgSeqs [dgCall (K := 24) cOffs.offReadBEData 22
            [.var 4, diagHSlotOffE, .var 1, .var 3],
          dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
            (.bin .mod (.var 22) (.const 2))]) []))
      (fun s => RowBase j' s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okLay j' rdIn) vs cs ΔI4 s)
      (fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okLay j' rdV') vs cs ΔI5 s) (w * 80 + 216) := by
  intro n w k L nl rw hdr U simEnd outStart ΔI5 MutH Er slotWord29 outBits RowBase
  let Env := diagHEnv M db ctx n
  let Mf := fun env' Δ' s => MF cfg dataBits witBits MutH fp 24 s0 env' vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits
  have hCM : s0.mem.length + (ΔI4 + 18 + (w * 140 + 326 + 50)) + 22 ≤ cfg.maxMem := hCurMax
  have hL1' : 1 ≤ L := hL1; have h4LW' : 4 * L < 2 ^ cfg.W := h4LW
  have h2wW' : 2 ^ w < 2 ^ cfg.W := h2wW; have hdbn' : db + n ≤ cfg.M := hdbn
  have hFit2' : hdr + trBits ≤ n := hFit2; have hsumW' : hdr + trBits < 2 ^ w := hsumW
  have hOutNeM : ∀ a, outPtr ≤ a → a ≠ cfg.M := fun _ _ => by have := cfg.minAddr_ge; omega
  have hRBF : ∀ {s s' : MiniState} {jj : ℕ},
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → RowBase jj s.mem → RowBase jj s'.mem :=
    fun hfr ⟨hPm, hol, hot⟩ => ⟨⟨arrOk_frameDisj hfr (fun t ht => by
        have : t < 13 := by simpa only [List.length_cons, List.length_nil] using ht
        omega) hPm.1,
      hPm.2⟩, le_trans hol hfr.1, fun t h1 h2 h3 => by
      have hg := hfr.2 (outPtr + (t - outStart)) (by omega) (by omega) (hOutNeM _ (by omega))
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact hot t h1 h2 h3⟩
  let swVal := slotWord29 j'; let slotOffVal := hdr + ((j' * (4 * L)) * rw + 29) * w
  have hTrLe : ((j' * (4 * L)) * rw + 29) * w + w ≤ trBits := by
    have h1 : (j' * (4 * L)) * rw + 30 ≤ (j' * (4 * L) + 1) * rw := by
      rw [Nat.succ_mul (j' * (4 * L)) rw]
      exact Nat.add_le_add_left (by change 30 ≤ 31 + 5 * nl; omega) _
    have h2 : j' * (4 * L) + 1 ≤ (j' + 1) * (4 * L) := by
      rw [Nat.succ_mul j' (4 * L)]
      exact Nat.add_le_add_left (show 1 ≤ 4 * L by omega) _
    have h4 : (j' * (4 * L)) * rw + 30 ≤ u * (4 * L) * rw :=
      le_trans h1 (Nat.mul_le_mul_right _ (le_trans h2 (Nat.mul_le_mul_right _ hj')))
    have h5 : ((j' * (4 * L)) * rw + 30) * w ≤ 4 * L * u * rw * w := by
      rw [show 4 * L * u * rw = u * (4 * L) * rw by ring]; exact Nat.mul_le_mul_right _ h4
    have h6 : ((j' * (4 * L)) * rw + 29) * w + w = ((j' * (4 * L)) * rw + 30) * w := by ring
    rw [h6]; exact le_trans h5 hTrBits.symm.le
  have hRdOut : Mk (dgCall (K := 24) cOffs.offReadBEData 22 [.var 4, diagHSlotOffE, .var 1, .var 3])
      (fun s => outStart ≤ j' ∧ RowBase j' s.mem ∧ Mf (Er okLay j' rdIn) (ΔI4 + 18) s)
      (fun s => outStart ≤ j' ∧ RowBase j' s.mem ∧
        Mf (Er okLay j' swVal) (ΔI4 + 18 + (w * 140 + 326)) s) (w * 80 + 180) := by
    have hsW' : hdr + trBits < 2 ^ cfg.W := lt_trans hsumW' h2wW'
    have hSO : slotOffVal + w ≤ hdr + trBits := by dsimp only [slotOffVal]; linarith only [hTrLe]
    have hJrw : j' * (4 * L) ≤ j' * (4 * L) * rw :=
      Nat.le_mul_of_pos_right _ (by dsimp only [rw]; omega)
    have hJrwW : j' * (4 * L) * rw + 29 ≤ (j' * (4 * L) * rw + 29) * w :=
      Nat.le_mul_of_pos_right _ hw1
    have hBd3 : j' * (4 * L) * rw + 29 ≤ hdr + trBits := le_trans hJrwW (by omega)
    have hBd1 : j' * (4 * L) ≤ hdr + trBits :=
      le_trans hJrw (le_trans (Nat.le_add_right _ 29) hBd3)
    have hEvS : diagHSlotOffE.eval cfg witBits [] (Er okLay j' rdIn) = slotOffVal := by
      dsimp only [diagHSlotOffE, MiniExpr.eval, miniBinEval, Er, Env, diagHEnv, slotOffVal]
    have hsw : readBigEndian w (fun t => if t < n then dataBits (db + t) else false)
        slotOffVal = swVal := (readFinBE_eq_readBE_slice dataBits db w slotOffVal).symm
    intro code'
    exact miniStateOk_mono (fun s ⟨hos, hrb, hmf⟩ => ⟨hmf, hos, hrb⟩)
      (fun s ⟨hmf, hos, hrb⟩ => ⟨hos, hrb, hmf⟩) le_rfl
      (dgCallReadBE_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs) (dst := 22)
        (argEs := [.var 4, diagHSlotOffE, .var 1, .var 3]) (env := Er okLay j' rdIn)
        (env' := Er okLay j' swVal) (len := w) (offVal := slotOffVal) (base := db) (limit := n)
        (Δ := ΔI4 + 18) (Δ1 := ΔI4 + 18 + (w * 140 + 326)) (maxT := w * 80 + 180)
        (P := fun s => outStart ≤ j' ∧ RowBase j' s.mem) cSpecs.specReadBEData
        (fun _ _ ⟨hos, hrb⟩ hfr => ⟨hos, hRBF hfr hrb⟩)
        (by have hAm : argsMemCost ([.var 4, diagHSlotOffE, .var 1, .var 3] :
              List (MiniExpr 24)) = 80 := rfl
            rw [hAm]; linarith)
        (by have hAt : argsTimeCost ([.var 4, diagHSlotOffE, .var 1, .var 3] :
              List (MiniExpr 24)) = 40 := rfl
            rw [hAt]; linarith)
        (by have hAm : argsMemCost ([.var 4, diagHSlotOffE, .var 1, .var 3] :
              List (MiniExpr 24)) = 80 := rfl
            rw [hAm]; linarith only [hCM])
        h2wW' hdbn' (lt_of_le_of_lt hSO hsW')
        (lt_of_le_of_lt (by omega : db + slotOffVal + w ≤ cfg.M) cfg.hMW)
        (by rw [hsw]; exact diagH_upd22)
        (fun _ _ _ => ⟨by
            change [w, diagHSlotOffE.eval cfg witBits _ _, db, n] = [w, slotOffVal, db, n]
            rw [show diagHSlotOffE.eval cfg witBits _ _ =
              diagHSlotOffE.eval cfg witBits [] _ by rfl, hEvS],
          ⟨trivial, ⟨oAd, trivial, ⟨oMl, ⟨oAd, ⟨oMl, ⟨oMl, trivial,
              ⟨oMl, cW (by decide), trivial, by change 4 * L < 2 ^ cfg.W; exact h4LW'⟩,
              lt_of_le_of_lt hBd1 hsW'⟩,
            trivial, lt_of_le_of_lt (le_trans (Nat.le_add_right _ 29) hBd3) hsW'⟩,
            cW (by decide), lt_of_le_of_lt hBd3 hsW'⟩, trivial,
              lt_of_le_of_lt (by omega : (j' * (4 * L) * rw + 29) * w ≤ hdr + trBits) hsW'⟩,
            lt_of_le_of_lt (by omega : hdr + (j' * (4 * L) * rw + 29) * w ≤ hdr + trBits)
              hsW'⟩, trivial, trivial, trivial⟩⟩))
  have hStOut : Mk (dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
        (.bin .mod (.var 22) (.const 2))) (fun s => outStart ≤ j' ∧ RowBase j' s.mem ∧
          Mf (Er okLay j' swVal) (ΔI4 + 18 + (w * 140 + 326)) s)
      (fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧ Mf (Er okLay j' rdV') ΔI5 s) 25 :=
    dgStore_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
      (addrE := .bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
      (valE := .bin .mod (.var 22) (.const 2)) (Δ := ΔI4 + 18 + (w * 140 + 326))
      (maxM := 52) (Δ' := 50) (maxT := 25)
      (P := fun s => outStart ≤ j' ∧ RowBase j' s.mem ∧
        Mf (Er okLay j' swVal) (ΔI4 + 18 + (w * 140 + 326)) s)
      (Q := fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧ Mf (Er okLay j' rdV') ΔI5 s)
      (by decide) (by decide) (by decide)
      (fun s ⟨hos, ⟨hPm, hol, hot⟩, hmf⟩ => by
        have hs := hmf.2.2
        have hsm : s.mem.length + 52 ≤ cfg.maxMem := by linarith only [hs, hCM]
        have hAddr : outPtr + (j' - outStart) < 2 ^ cfg.W :=
          lt_of_lt_of_le (by omega) (lt_of_le_of_lt (by omega : s.mem.length ≤ cfg.maxMem)
            cfg.hMaxW)
        refine ⟨_, hmf, ⟨oAd, trivial, ⟨oSb, trivial, trivial, trivial⟩,
            by change outPtr + (j' - outStart) < 2 ^ cfg.W; exact hAddr⟩,
          ⟨oMd, trivial, cW (by decide), trivial⟩, hsm,
          Or.inr ⟨by change outPtr ≤ outPtr + (j' - outStart); omega,
            by change outPtr + (j' - outStart) < outPtr + u / 16; omega⟩,
          by change ¬ (fp ≤ outPtr + (j' - outStart) ∧ outPtr + (j' - outStart) < fp + 24); omega,
          by change s0.mem.length ≤ outPtr + (j' - outStart); omega,
          by change outPtr + (j' - outStart) < s.mem.length; omega,
          fun s' hf' hlen hpres hval => ?_⟩
        have hPm' : DiagPrmOk cfg s'.mem prmPtr n db hdr w R A u i L nl rw U simEnd := by
          refine ⟨⟨le_trans hPm.1.1 hlen, hPm.1.2.1, fun q hq => ?_⟩, hPm.2⟩
          have hq1 := hPm.1.2.2 q hq
          have hqlt : q < 13 := by simpa only [List.length_cons, List.length_nil] using hq
          have hg := hpres (prmPtr + q) (by
            have := hPm.1.1; simp only [List.length_cons, List.length_nil] at this; omega)
            (by change prmPtr + q ≠ outPtr + (j' - outStart); omega) hq1.1
          refine ⟨hq1.1, ?_, hq1.2.2⟩
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact hq1.2.1
        refine ⟨swVal, ⟨hPm', le_trans hol hlen, fun t ht1 ht2 ht3 => ?_⟩,
          mutFrameInv_mono_delta (by
            change ΔI4 + 18 + (w * 140 + 326) + 50 ≤ ΔI4 + 18 + (w * 140 + 326 + 50); linarith)
            hf'⟩
        by_cases htj : t = j'
        · subst htj; have hob : outBits (t - outStart) = decide (swVal % 2 = 1) := by
            dsimp only [outBits]
            rw [if_pos (by omega), show outStart + (t - outStart) = t by omega, if_pos hj']
          change s'.mem[outPtr + (t - outStart)]? = some (swVal % 2) at hval
          rw [hob, List.getD_eq_getElem?_getD, hval]
          rcases Nat.mod_two_eq_zero_or_one swVal with h0 | h1
          · simp [h0]
          · simp [h1]
        · have hg := hpres (outPtr + (t - outStart)) (by omega)
            (by change outPtr + (t - outStart) ≠ outPtr + (j' - outStart); omega)
            (hOutNeM _ (by omega))
          rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD,
            hot t ht1 (by omega) ht3])
  intro code'
  exact dgIf_cond_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs)
    (condE := .bin .lt (.var 18) (.var 23))
    (bThen := dgSeqs [dgCall (K := 24) cOffs.offReadBEData 22
        [.var 4, diagHSlotOffE, .var 1, .var 3],
      dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
        (.bin .mod (.var 22) (.const 2))]) (bElse := [])
    (P := fun s => RowBase j' s.mem ∧ Mf (Er okLay j' rdIn) ΔI4 s)
    (ThenPre := fun s => outStart ≤ j' ∧ RowBase j' s.mem ∧ Mf (Er okLay j' rdIn) (ΔI4 + 18) s)
    (ElsePre := fun s => j' < outStart ∧ RowBase j' s.mem ∧ Mf (Er okLay j' rdIn) (ΔI4 + 18) s)
    (Post := fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧ Mf (Er okLay j' rdV') ΔI5 s)
    (BThen := w * 80 + 205) (BElse := 0) (maxT := w * 80 + 216)
    (by dsimp only [MiniExpr.timeCost]; omega) (fun s ⟨hrb, hmf⟩ => by
      have hs := hmf.2.2
      have hmc : (MiniExpr.bin .lt (.var 18) (.var 23) : MiniExpr 24).memCost ≤ 18 := by decide
      refine ⟨_, ΔI4, hmf, ⟨oLt, trivial, trivial, trivial⟩,
        by linarith only [hs, hmc, hCM],
        fun s' hmf' hfr => ?_⟩
      have hrb' := hRBF hfr hrb
      have hmf18 := mutFrameInv_mono_delta (Nat.add_le_add_left hmc ΔI4) hmf'
      have hev : (MiniExpr.bin .lt (.var 18) (.var 23)).eval cfg witBits s.mem
          (Er okLay j' rdIn) = if j' < outStart then 1 else 0 := rfl
      rw [hev]
      exact ⟨fun hez =>
        ⟨by by_cases h : j' < outStart
            · simp [h] at hez
            · omega, hrb', hmf18⟩,
        fun hnz =>
        ⟨by by_cases h : j' < outStart
            · exact h
            · simp [h] at hnz, hrb', hmf18⟩⟩)
    (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (show (w * 80 + 180) + 25 ≤ w * 80 + 205 by omega) (miniStateOk_seq hRdOut hStOut))
    (fun {_} _ {_ ms4 _ _} _ _ _ hpc4 ⟨_, ⟨hPm, hol, hot⟩, hmf⟩ hct4 => by
      simpa only [Nat.zero_add] using hct4 ms4 hpc4 ⟨_,
        ⟨hPm, hol, fun t ht1 ht2 ht3 => hot t ht1 (by omega) ht3⟩,
        mutFrameInv_mono_delta (by
          change ΔI4 + 18 ≤ ΔI4 + 18 + (w * 140 + 326 + 50); linarith) hmf⟩)
    (fun s ⟨_, _, hmf⟩ => ⟨hmf.1.1.hLen,
      by have hs : s.mem.length ≤ s0.mem.length + (ΔI4 + 18 + (w * 140 + 326 + 50)) := hmf.2.2
         linarith only [hs, hCM]⟩)
    (fun p s ⟨rV, hrb, hmf⟩ => ⟨rV, hrb, mutFrameInv_with_pc p hmf⟩)
private theorem diagH_rowChks_ok {lib sub1 sub2 : List MiniInstr} {cfg : MiniCfg}
    {MutH : ℕ → Prop} {dataBits witBits : ℕ → Bool} {fp off1 off2 : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {mem1 time1 mem2 time2 : List ℕ → ℕ}
    {f1 f2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {M db ctx n w k R A u i L nl rw hdr trBits U simEnd prmPtr outPtr outStart j' : ℕ}
    {okPrev ΔI0 ΔI2 ΔI4 : ℕ} {r1B l2B : Bool} {P : List ℕ → Prop} {env : Fin 24 → ℕ}
    (hS1 : MiniSubSpec sub1 lib off1 cfg dataBits witBits
      (fun m0 a => ∃ pp j0 n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0,
        a = [pp, j0, w0, L0] ∧ j0 < u0 ∧
        DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0)
      (fun m0 a _ res => ∃ pp j0 w0 L0, a = [pp, j0, w0, L0] ∧
        ∀ n0 db0 hd0 R0 A0 u0 i0 nl0 rw0 U0 se0,
          DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 → j0 < u0 →
          res = [if f1 n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 j0 then 1 else 0]) mem1 time1)
    (hS2 : MiniSubSpec sub2 lib off2 cfg dataBits witBits
      (fun m0 a => ∃ pp j0 n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0,
        a = [pp, j0, w0, L0] ∧ j0 < u0 ∧
        DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0)
      (fun m0 a _ res => ∃ pp j0 w0 L0, a = [pp, j0, w0, L0] ∧
        ∀ n0 db0 hd0 R0 A0 u0 i0 nl0 rw0 U0 se0,
          DiagPrmOk cfg m0 pp n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 → j0 < u0 →
          res = [if f2 n0 db0 hd0 w0 R0 A0 u0 i0 L0 nl0 rw0 U0 se0 j0 then 1 else 0]) mem2 time2)
    (hPFr : ∀ s s', P s.mem → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → P s'.mem)
    (hPm : ∀ m, P m → DiagPrmOk cfg m prmPtr n db hdr w R A u i L nl rw U simEnd)
    (hOk2 : okPrev < 2) (hj' : j' < u) {mE1 mT1 mE2 mT2 : ℕ}
    (hm1 : mem1 [prmPtr, j', w, L] ≤ mE1) (ht1 : time1 [prmPtr, j', w, L] ≤ mT1)
    (hm2 : mem2 [prmPtr, j', w, L] ≤ mE2) (ht2 : time2 [prmPtr, j', w, L] ≤ mT2)
    (hB1 : s0.mem.length + ΔI0 + mE1 + 84 ≤ cfg.maxMem) (hD1 : ΔI0 + mE1 + 80 ≤ ΔI2)
    (hB2 : s0.mem.length + ΔI2 + mE2 + 84 ≤ cfg.maxMem) (hD2 : ΔI2 + mE2 + 80 ≤ ΔI4)
    (hb1 : f1 n db hdr w R A u i L nl rw U simEnd j' = r1B)
    (hb2 : f2 n db hdr w R A u i L nl rw U simEnd j' = l2B) :
    let Er : ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok j rd =>
      diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j u prmPtr outPtr rd outStart
    let okRam := okPrev * (if r1B then 1 else 0)
    let okLay := okRam * (if l2B then 1 else 0)
    Mk lib cfg dataBits witBits (dgSeqs [
        dgCall (K := 24) off1 22 [.var 20, .var 18, .var 4, .var 10],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22)),
        dgCall (K := 24) off2 22 [.var 20, .var 18, .var 4, .var 10],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (fun s => (∃ rdV, env = Er okPrev j' rdV ∧ P s.mem) ∧
        MF cfg dataBits witBits MutH fp 24 s0 env vs cs ΔI0 s)
      (fun s => P s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okLay j' (if l2B then 1 else 0)) vs cs ΔI4 s)
      ((mT1 + 39) + (mT2 + 39)) := by
  intro Er okRam okLay
  have hC1 : Mk lib cfg dataBits witBits (dgSeqs [
        dgCall (K := 24) off1 22 [.var 20, .var 18, .var 4, .var 10],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (fun s => (∃ rdV, env = Er okPrev j' rdV ∧ P s.mem) ∧
        MF cfg dataBits witBits MutH fp 24 s0 env vs cs ΔI0 s)
      (fun s => P s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okRam j' (if r1B then 1 else 0)) vs cs ΔI2 s)
      (mT1 + 39) :=
    fun {c1 he1 o1 ms1 b1 rm1 hc1 hr1 hl1 hp1} ⟨⟨rdV, hEnv, hp0⟩, hmf⟩ hct1 =>
      miniStateOk_mono (fun _ h => h) (fun _ ⟨hp, hf⟩ => ⟨hp, by
        rwa [show Function.update (Function.update env 22 (if r1B then 1 else 0)) 17
          (okPrev * if r1B then 1 else 0) = Er okRam j' (if r1B then 1 else 0) by
          rw [hEnv]; exact diagH_upd22_17] at hf⟩) le_rfl
        (diagH_rowChkMul_ok (MutH := MutH) (P := P) (env := env) (ok0 := okPrev) (Δa := ΔI0)
          (Δb := ΔI2) (maxEx := mE1) (maxTm := mT1) r1B hS1 hPFr hPm (by rw [hEnv]; rfl)
          (by rw [hEnv]; rfl) (by rw [hEnv]; rfl) (by rw [hEnv]; rfl) (by rw [hEnv]; rfl)
          hOk2 hj' hm1 ht1 hB1 hD1 hb1) he1 hc1 hr1 hl1 hp1 ⟨hp0, hmf⟩ hct1
  have hC2 : Mk lib cfg dataBits witBits (dgSeqs [
        dgCall (K := 24) off2 22 [.var 20, .var 18, .var 4, .var 10],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (fun s => P s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okRam j' (if r1B then 1 else 0)) vs cs ΔI2 s)
      (fun s => P s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 (Er okLay j' (if l2B then 1 else 0)) vs cs ΔI4 s)
      (mT2 + 39) :=
    miniStateOk_mono (fun _ h => h) (fun _ ⟨hp, hf⟩ => ⟨hp, by
      rwa [show Function.update (Function.update (Er okRam j' (if r1B then 1 else 0)) 22
        (if l2B then 1 else 0)) 17 (okRam * if l2B then 1 else 0) =
        Er okLay j' (if l2B then 1 else 0) from diagH_upd22_17] at hf⟩) le_rfl
      (diagH_rowChkMul_ok (MutH := MutH) (P := P) (env := Er okRam j' (if r1B then 1 else 0))
        (ok0 := okRam) (Δa := ΔI2) (Δb := ΔI4) (maxEx := mE2) (maxTm := mT2) l2B hS2 hPFr hPm
        rfl rfl rfl rfl rfl (by dsimp only [okRam]; split_ifs <;> omega) hj' hm2 ht2 hB2 hD2 hb2)
  intro code'
  exact dgSeq2_seq hC1 hC2
private theorem diagH_rowStep_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    {fp M db ctx R A u i trBits prmPtr outPtr ΔRow0 j' : ℕ} {s0 : MiniState}
    {vs cs : List ℕ} {env : Fin 24 → ℕ}
    (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hpp0 : s0.mem.length ≤ prmPtr) (hopP : prmPtr + 13 ≤ outPtr)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (h64W : 64 < 2 ^ cfg.W) (hu2w : u < 2 ^ diagMaxW M)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hLLe : Nat.clog 2 R + Nat.clog 2 u ≤ diagMaxL M)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (hRowMem : s0.mem.length + ΔRow0 + u * diagHRowMem M + 30 ≤ cfg.maxMem) (hj' : j' < u) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let outStart := u - u / 16
    let MutH := fun a => (Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) ∨ (outPtr ≤ a ∧
      a < outPtr + u / 16)
    let Er : ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok j rd =>
      diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok j u prmPtr outPtr rd outStart
    let slotWord29 : ℕ → ℕ := fun row =>
      readFinBE (fun x : Fin n => dataBits (db + x.val)) w (hdr + ((row * (4 * L)) * rw + 29) * w)
    let outBits : ℕ → Bool := fun q => if q < u / 16 then
      let row := outStart + q; if row < u then decide (slotWord29 row % 2 = 1) else false else false
    let rowOkB : ℕ → Bool := fun q => diagRamRowBool dataBits n db hdr w R A u i L rw simEnd q &&
      diagLayersSortedBool dataBits n db hdr w R u i L nl rw q
    let RowBase : ℕ → List ℕ → Prop := fun jj m =>
      DiagPrmOk cfg m prmPtr n db hdr w R A u i L nl rw U simEnd ∧ outPtr + u / 16 ≤ m.length ∧
      ∀ t, outStart ≤ t → t < jj → t < u →
        m.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0
    let PRow : ℕ → (Fin 24 → ℕ) → List ℕ → Prop := fun jj e m => ∃ rdV,
      e = Er (if (List.finRange jj).all (fun q => rowOkB q.val) then 1 else 0) jj rdV ∧ RowBase jj m
    Mk lib cfg dataBits witBits (diagHRowBody cOffs dOffs)
      (fun s => PRow j' env s.mem ∧
        MF cfg dataBits witBits MutH fp 24 s0 env vs cs (ΔRow0 + j' * diagHRowMem M + 18) s)
      (fun s => ∃ env', PRow (j' + 1) env' s.mem ∧ env' 19 = u ∧ env' 18 = 0 + (j' + 1) ∧
        MF cfg dataBits witBits MutH fp 24 s0 env' vs cs (ΔRow0 + (j' + 1) * diagHRowMem M) s)
      (diagHRowTime M) := by
  intro n w k L nl rw hdr U simEnd outStart MutH Er slotWord29 outBits rowOkB RowBase PRow
  let Mf := fun env' Δ' s => MF cfg dataBits witBits MutH fp 24 s0 env' vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits
  have hOutNeM : ∀ a, outPtr ≤ a → a ≠ cfg.M := fun _ _ => by have := cfg.minAddr_ge; omega
  have hRBF : ∀ {s s' : MiniState} {jj : ℕ},
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → RowBase jj s.mem → RowBase jj s'.mem :=
    fun hfr ⟨hPm, hol, hot⟩ => ⟨⟨arrOk_frameDisj hfr (fun t ht => by
        have : t < 13 := by simpa only [List.length_cons, List.length_nil] using ht
        omega) hPm.1,
      hPm.2⟩, le_trans hol hfr.1, fun t h1 h2 h3 => by
      have hg := hfr.2 (outPtr + (t - outStart)) (by omega) (by omega) (hOutNeM _ (by omega))
      rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact hot t h1 h2 h3⟩
  have hRamM := diagCheckRamRow_mono (le_refl w) hLLe
  have hLayM := diagCheckLayersSorted_mono (le_refl w) hLLe
  have hRowMem_le : diagCheckRamRowMem w L + diagCheckLayersSortedMem w L + w * 140 + 700 ≤
      diagHRowMem M := by dsimp only [w, L] at hRamM hLayM ⊢; dsimp only [diagHRowMem]; omega
  have hFinAllSucc : ∀ (p : ℕ → Bool) k', (List.finRange (k' + 1)).all (fun q => p q.val) =
        ((List.finRange k').all (fun q => p q.val) && p k') := by
    intro p k'; rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    exact ⟨fun h => ⟨fun q => h ⟨q.val, by omega⟩, h ⟨k', by omega⟩⟩,
      fun ⟨h1, h2⟩ ⟨q, hq⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq)).elim
        (fun hlt => h1 ⟨q, hlt⟩) (fun he => he ▸ h2)⟩
  let ΔI0 := ΔRow0 + j' * diagHRowMem M + 18; let ΔI2 := ΔI0 + diagCheckRamRowMem w L + 80
  let ΔI4 := ΔI2 + diagCheckLayersSortedMem w L + 80
  let ΔI5 := ΔI4 + 18 + (w * 140 + 326 + 50)
  let okPrev := if (List.finRange j').all (fun q => rowOkB q.val) then 1 else 0
  let r1B := diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j'
  let l2B := diagLayersSortedBool dataBits n db hdr w R u i L nl rw j'
  let okRam := okPrev * (if r1B then 1 else 0); let okLay := okRam * (if l2B then 1 else 0)
  have hj1u : (j' + 1) * diagHRowMem M ≤ u * diagHRowMem M := Nat.mul_le_mul_right _ hj'
  have hSucc : (j' + 1) * diagHRowMem M = j' * diagHRowMem M + diagHRowMem M :=
    Nat.succ_mul j' _
  have hI5_le : ΔI5 + 22 ≤ ΔRow0 + (j' + 1) * diagHRowMem M := by
    rw [hSucc]
    have h1 : ΔI5 + 22 = ΔRow0 + j' * diagHRowMem M +
        (diagCheckRamRowMem w L + diagCheckLayersSortedMem w L + w * 140 + 594) := by
      dsimp only [ΔI5, ΔI4, ΔI2, ΔI0]; ring
    have h2 : diagCheckRamRowMem w L + diagCheckLayersSortedMem w L + w * 140 + 594 ≤
        diagHRowMem M := le_trans (Nat.add_le_add_left (by decide : 594 ≤ 700) _) hRowMem_le
    linarith only [h1, h2]
  have hCurMax : s0.mem.length + ΔI5 + 22 ≤ cfg.maxMem := by
    linarith only [hRowMem, hj1u, hI5_le]
  have hChks : Mk (dgSeqs [dgCall (K := 24) dOffs.offCheckRamRow 22
          [.var 20, .var 18, .var 4, .var 10], dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22)),
        dgCall (K := 24) dOffs.offCheckLayersSorted 22 [.var 20, .var 18, .var 4, .var 10],
        dgSet (K := 24) 17 (.bin .mul (.var 17) (.var 22))])
      (fun s => PRow j' env s.mem ∧ Mf env ΔI0 s)
      (fun s => RowBase j' s.mem ∧ Mf (Er okLay j' (if l2B then 1 else 0)) ΔI4 s)
      ((diagCheckRamRowTime w L + 39) + (diagCheckLayersSortedTime w L + 39)) :=
    diagH_rowChks_ok (MutH := MutH) (P := RowBase j') (env := env) (okPrev := okPrev) (ΔI0 := ΔI0)
      (ΔI2 := ΔI2) (ΔI4 := ΔI4) (mE1 := diagCheckRamRowMem w L) (mT1 := diagCheckRamRowTime w L)
      (mE2 := diagCheckLayersSortedMem w L) (mT2 := diagCheckLayersSortedTime w L)
      (r1B := r1B) (l2B := l2B) dSpecs.specCheckRamRow
      dSpecs.specCheckLayersSorted (fun _ _ hp hfr => hRBF hfr hp) (fun _ hp => hp.1)
      (by dsimp only [okPrev]; split_ifs <;> decide) hj' le_rfl le_rfl le_rfl le_rfl
      (by have h2 : ΔI0 + diagCheckRamRowMem w L + 84 ≤ ΔI5 + 22 := by
            dsimp only [ΔI5, ΔI4, ΔI2]; linarith
          linarith only [h2, hCurMax]) (by dsimp only [ΔI2]; omega)
      (by have h2 : ΔI2 + diagCheckLayersSortedMem w L + 84 ≤ ΔI5 + 22 := by
            dsimp only [ΔI5, ΔI4]; linarith
          linarith only [h2, hCurMax]) (by dsimp only [ΔI4]; omega) rfl rfl
  have hIfOut : Mk (seqMini ((MiniExpr.bin .lt (.var 18) (.var 23)).compile 0) (ifJzMini
        (dgSeqs [dgCall (K := 24) cOffs.offReadBEData 22 [.var 4, diagHSlotOffE, .var 1, .var 3],
          dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
            (.bin .mod (.var 22) (.const 2))]) []))
      (fun s => RowBase j' s.mem ∧ Mf (Er okLay j' (if l2B then 1 else 0)) ΔI4 s)
      (fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧ Mf (Er okLay j' rdV') ΔI5 s) (w * 80 + 216) :=
    diagH_rowIfOut_ok (Mut := Mut) (okLay := okLay) (rdIn := if l2B then 1 else 0) (ΔI4 := ΔI4)
      cSpecs hMinFp hfpS0 hpp0 hopP hw1 h2wW hdbn h64W hL1 h4LW hsumW hFit2 hTrBits hj' hCurMax
  have hInc : Mk (dgSet (K := 24) 18 (.bin .add (.var 18) (.const 1)))
      (fun s => ∃ rdV', RowBase (j' + 1) s.mem ∧ Mf (Er okLay j' rdV') ΔI5 s)
      (fun s => ∃ env', PRow (j' + 1) env' s.mem ∧ env' 19 = u ∧ env' 18 = 0 + (j' + 1) ∧
        Mf env' (ΔRow0 + (j' + 1) * diagHRowMem M) s) 11 := by
    intro c4 he4 o4 ms4 b4 rm4 hc4 hr4 hl4 hp4 ⟨rdV', hrb, hmf⟩ hct4
    have hj1W : j' + 1 < 2 ^ cfg.W := lt_of_le_of_lt hj'
      (lt_trans hu2w h2wW)
    have hokEq : okLay = if (List.finRange (j' + 1)).all (fun q =>
      rowOkB q.val) then 1 else 0 := by
      rw [hFinAllSucc (fun t => rowOkB t) j']
      dsimp only [okLay, okRam, okPrev]
      change (if (List.finRange j').all (fun q =>
        rowOkB q.val) then 1 else 0) * (if r1B then 1 else 0) *
          (if l2B then 1 else 0) = if ((List.finRange j').all (fun q =>
            rowOkB q.val) && (r1B && l2B))
          then 1 else 0
      generalize (List.finRange j').all (fun q => rowOkB q.val) = b0
      generalize r1B = b1; generalize l2B = b2; cases b0 <;> cases b1 <;> cases b2 <;> decide
    exact miniStateOk_mono (fun _ h => h)
      (fun s ⟨hf', hrb'⟩ => ⟨_, ⟨rdV', by rw [← hokEq], hrb'⟩, rfl, (Nat.zero_add _).symm,
        mutFrameInv_mono_delta hI5_le hf'⟩) le_rfl
      (dgSet_mut_ok (i := 18) (e := .bin .add (.var 18) (.const 1))
        (env := Er okLay j' rdV') (env' := Er okLay (j' + 1) rdV')
        (P := RowBase (j' + 1) ∘ MiniState.mem) (Q := RowBase (j' + 1) ∘ MiniState.mem)
        (Δ := ΔI5) (Δ' := 22) (maxT := 11) (by decide) (by decide)
        (by dsimp only [MiniExpr.memCost]; linarith only [hRowMem, hj1u, hI5_le])
        (fun _ _ hrb0 => ⟨⟨oAd, trivial, cW (by decide), hj1W⟩,
          by exact diagH_upd18,
          fun _ hfr => hRBF hfr hrb0⟩))
      he4 hc4 hr4 hl4 hp4 ⟨hmf, hrb⟩ hct4
  have hTail : Mk (dgSeqs [
        seqMini ((MiniExpr.bin .lt (.var 18) (.var 23) : MiniExpr 24).compile 0) (ifJzMini
          (dgSeqs [dgCall (K := 24) cOffs.offReadBEData 22 [.var 4, diagHSlotOffE, .var 1, .var 3],
            dgStore (K := 24) (.bin .add (.var 21) (.bin .sub (.var 18) (.var 23)))
              (.bin .mod (.var 22) (.const 2))]) []),
        dgSet (K := 24) 18 (.bin .add (.var 18) (.const 1))])
      (fun s => RowBase j' s.mem ∧ Mf (Er okLay j' (if l2B then 1 else 0)) ΔI4 s)
      (fun s => ∃ env', PRow (j' + 1) env' s.mem ∧ env' 19 = u ∧ env' 18 = 0 + (j' + 1) ∧
        Mf env' (ΔRow0 + (j' + 1) * diagHRowMem M) s) ((w * 80 + 216) + 11) :=
    miniStateOk_seq hIfOut hInc
  intro code'
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (show ((diagCheckRamRowTime w L + 39) + (diagCheckLayersSortedTime w L + 39)) +
        ((w * 80 + 216) + 11) ≤ diagHRowTime M by
      have hrt : diagCheckRamRowTime (diagMaxW M) L ≤ diagCheckRamRowTime (diagMaxW M)
        (diagMaxL M) := hRamM.2
      have hlt : diagCheckLayersSortedTime (diagMaxW M) L ≤ diagCheckLayersSortedTime (diagMaxW M)
        (diagMaxL M) := hLayM.2
      dsimp only [w, diagHRowTime]; linarith only [hrt, hlt])
    (dgSeqs_seq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hChks hTail)
private theorem diagH_afterOut_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx R A u i trBits prmPtr outPtr pu ΔAl2 : ℕ} {s0 orig : MiniState}
    {vs cs : List ℕ} {target : Bool} (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hpp0 : s0.mem.length ≤ prmPtr) (hopP : prmPtr + 13 ≤ outPtr)
    (hΔAl2 : ΔAl2 ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + M / 32 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2974)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hkW : natRoot200 M + 1 < 2 ^ cfg.W)
    (hdbn : db + M / 2 ≤ cfg.M) (h64W : 64 < 2 ^ cfg.W) (hUn : u ≤ M / 2)
    (hu2w : u < 2 ^ diagMaxW M) (hu16W : u / 16 + diagMaxW M + 2 < 2 ^ cfg.W)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hLLe : Nat.clog 2 R + Nat.clog 2 u ≤ diagMaxL M)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (htF_rows : let n' := M / 2; let w' := diagMaxW M; let L' := Nat.clog 2 R + Nat.clog 2 u
      let nl' := Compression.bitonicLayerCount L'; let rw' := 31 + 5 * nl'
      let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = false →
      target = false) (htT_rows : let n' := M / 2; let w' := diagMaxW M; let k' := natRoot200 M
      let L' := Nat.clog 2 R + Nat.clog 2 u; let nl' := Compression.bitonicLayerCount L'
      let rw' := 31 + 5 * nl'; let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = true →
      target = checkJobStreamWith qOracle w' k' (fun q => if q < u / 16 then
        let row := u - u / 16 + q
        if row < u then decide (readFinBE (fun x : Fin n' => dataBits (db + x.val)) w'
          ((4 + A) * w' + ((row * (4 * L')) * rw' + 29) * w') % 2 = 1) else false else false)
        (u / 16) 0 (u / 16 + 1)) : let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let MutH := fun a => (Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) ∨ (outPtr ≤ a ∧
      a < outPtr + u / 16)
    Mk lib cfg dataBits witBits (diagHAfterOut cOffs dOffs offCheckJobStream)
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        outPtr + u / 16 ≤ s.mem.length ∧ MF cfg dataBits witBits MutH fp 24 s0
          (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr outPtr 1 pu)
          vs cs ΔAl2 s) (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs)
      ((M / 2 + 1) * (diagHRowTime M + 16) + diagCheckJobStreamTime w k (u / 16) maxOTime + 450) :=
        by
  intro n w k L nl rw hdr U simEnd MutH; let Env := diagHEnv M db ctx n; let outStart := u - u / 16
  let Er : ℕ → ℕ → ℕ → Fin 24 → ℕ :=
    fun ok j rd => Env w k R A u i L nl rw hdr trBits U simEnd ok j u prmPtr outPtr rd outStart
  let Mf := fun env' Δ' s => MF cfg dataBits witBits MutH fp 24 s0 env' vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  have hwW : w < 2 ^ cfg.W := lt_trans (Nat.lt_two_pow_self) h2wW
  have hOutNeM : ∀ a, outPtr ≤ a → a ≠ cfg.M := fun _ _ => by have := cfg.minAddr_ge; omega
  have hSM_H : ∀ a, Mut a → MutH a := fun _ ha => Or.inl (Or.inl ha)
  let slotWord29 : ℕ → ℕ := fun row =>
    readFinBE (fun x : Fin n => dataBits (db + x.val)) w (hdr + ((row * (4 * L)) * rw + 29) * w)
  let outBits : ℕ → Bool := fun q =>
    if q < u / 16 then
      let row := outStart + q
      if row < u then decide (slotWord29 row % 2 = 1) else false
    else false
  let rowOkB : ℕ → Bool := fun q => diagRamRowBool dataBits n db hdr w R A u i L rw simEnd q &&
    diagLayersSortedBool dataBits n db hdr w R u i L nl rw q
  let RowBase : ℕ → List ℕ → Prop := fun j' m =>
    DiagPrmOk cfg m prmPtr n db hdr w R A u i L nl rw U simEnd ∧ outPtr + u / 16 ≤ m.length ∧
    ∀ t, outStart ≤ t → t < j' → t < u →
      m.getD (outPtr + (t - outStart)) 0 = if outBits (t - outStart) then 1 else 0
  have hRowBase_fr : ∀ {s s' : MiniState} {j' : ℕ} {Ex : ℕ → Prop},
      (∀ a, prmPtr ≤ a ∧ a < prmPtr + 13 → ¬ Ex a) →
      (∀ a, outPtr ≤ a ∧ a < outPtr + u / 16 → ¬ Ex a) →
      MemFrame cfg.M Ex s s' → RowBase j' s.mem → RowBase j' s'.mem := by
    intro s s' j' Ex hD1 hD2 hfr ⟨hPm, hol, hot⟩
    refine ⟨⟨arrOk_frameDisj hfr (fun t ht => by
      have : t < 13 := by simpa only [List.length_cons, List.length_nil] using ht
      exact hD1 (prmPtr + t) ⟨by omega, by omega⟩) hPm.1, hPm.2⟩, le_trans hol hfr.1,
        fun t ht1 ht2 htu => ?_⟩
    have hlt : outPtr + (t - outStart) < s.mem.length := by omega
    have hg := hfr.2 (outPtr + (t - outStart)) hlt
      (hD2 (outPtr + (t - outStart)) ⟨by omega, by omega⟩) (hOutNeM _ (by omega))
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD, hot t ht1 ht2 htu]
  have hRBF : ∀ {s s' : MiniState} {j' : ℕ},
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → RowBase j' s.mem → RowBase j' s'.mem :=
    fun hfr hrb => hRowBase_fr (fun _ _ => by omega) (fun _ _ => by omega) hfr hrb
  let ΔRow0 := ΔAl2 + 66
  have hRowPre : Mk (dgSets [(18, .const 0), (19, .var 8),
        (23, .bin .sub (.var 8) (.bin .div (.var 8) (.const 16)))])
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        outPtr + u / 16 ≤ s.mem.length ∧
        Mf (Env w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr outPtr 1 pu) ΔAl2 s)
      (fun s => Mf (Er 1 0 1) ΔRow0 s ∧ RowBase 0 s.mem) 35 :=
    miniStateOk_mono (fun s ⟨h1, h2, hf⟩ => ⟨hf, h1, h2, fun _ _ h2 _ => absurd h2 (by omega)⟩)
      (fun s h => h) le_rfl (dgSets_mut_ok [(18, .const 0), (19, .var 8),
          (23, .bin .sub (.var 8) (.bin .div (.var 8) (.const 16)))]
        (env' := Er 1 0 1) (Δ' := 66) (maxT := 35)
        (Extra := fun s => RowBase 0 s.mem) (fun _ _ hrb hfr => hRBF hfr hrb)
        (by decide) (by decide)
        (by have h0 : ΔAl2 + 66 + 14 ≤ diagHBodyMem M maxOMem := by
              clear hRowBase_fr hRBF cSpecs dSpecs hCtxMono hJobStream hs0Max hOrigFr hctxO
              clear hMinFp hfpS0 hpp0 hopP hw1 h2wW hkW hdbn h64W hUn hu2w hu16W hL1 hLLe h4LW
              clear hsumW hFit2 hTrBits htF_rows htT_rows hOutNeM hSM_H hwW
              dsimp only [diagHBodyMem]; omega
            have hm : dgSetsMem ([(18, .const 0), (19, .var 8),
              (23, .bin .sub (.var 8) (.bin .div (.var 8) (.const 16)))] :
              List (Fin 24 × MiniExpr 24)) ≤ 66 := by decide
            linarith only [h0, hm, hs0Max])
        (fun _ _ _ => ⟨⟨cW (by decide), trivial,
            ⟨oSb, trivial, ⟨oDv, trivial, cW (by decide), trivial⟩, trivial⟩, trivial⟩,
          by funext x; fin_cases x <;> rfl⟩))
  let PRow : ℕ → (Fin 24 → ℕ) → List ℕ → Prop := fun j' env m => ∃ rdV,
    env = Er (if (List.finRange j').all (fun q => rowOkB q.val) then 1 else 0) j' rdV ∧
      RowBase j' m
  have hRowMem : s0.mem.length + ΔRow0 + u * diagHRowMem M + 30 ≤ cfg.maxMem := by
    have hm := Nat.mul_le_mul_right (diagHRowMem M) hUn
    have h0 : ΔRow0 + u * diagHRowMem M + 30 ≤ diagHBodyMem M maxOMem := by
      clear hRowBase_fr hRBF cSpecs dSpecs hCtxMono hJobStream hs0Max hOrigFr hctxO hMinFp hfpS0
      clear hpp0 hopP hw1 h2wW hkW hdbn h64W hUn hu2w hu16W hL1 hLLe h4LW hsumW hFit2 hTrBits
      clear htF_rows htT_rows hOutNeM hSM_H hwW hRowPre
      dsimp only [ΔRow0, diagHBodyMem]; omega
    linarith only [h0, hs0Max]
  let ΔRow1 := ΔRow0 + u * diagHRowMem M + 18
  have hRowLoop : Mk (whileMini ((MiniExpr.bin .lt (.var 18) (.var 19) : MiniExpr 24).compile 0)
        (diagHRowBody cOffs dOffs))
      (fun s => ∃ env0, PRow 0 env0 s.mem ∧ env0 19 = u ∧ env0 18 = 0 ∧ Mf env0 ΔRow0 s)
      (fun s => ∃ env1, PRow u env1 s.mem ∧ env1 19 = u ∧ env1 18 = u ∧ Mf env1 ΔRow1 s)
      ((M / 2 + 1) * (diagHRowTime M + 16)) :=
    dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := MutH) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) PRow (idx := 18)
    (lim := 19) (body := diagHRowBody cOffs dOffs) (startVal := 0) (limVal := u) (baseΔ := ΔRow0)
    (iterΔ := diagHRowMem M) (stepTime := diagHRowTime M) (maxIter := M / 2)
    (maxTotalTime := (M / 2 + 1) * (diagHRowTime M + 16)) (Nat.zero_le _) hUn hRowMem
    (by exact Nat.mul_le_mul_left (M / 2 + 1)
          (by omega : 9 + diagHRowTime M + 2 ≤ diagHRowTime M + 16))
    (fun _ _ _ _ ⟨rdV, he0, hrb⟩ hfr => ⟨rdV, he0, hRBF hfr hrb⟩)
    (fun j' env hj' _ _ =>
      diagH_rowStep_ok (Mut := Mut) (ΔRow0 := ΔRow0) cSpecs dSpecs hMinFp hfpS0 hpp0 hopP hw1 h2wW
        hdbn h64W hu2w hL1 hLLe h4LW hsumW hFit2 hTrBits hRowMem hj')
  let rowsOkB : Bool := (List.finRange u).all fun q => rowOkB q.val
  have hJSGuard : Mk (diagHJSCheck offCheckJobStream)
      (fun s => ∃ env, PRow u env s.mem ∧ env 19 = u ∧ env 18 = u ∧ Mf env ΔRow1 s) Post
      (diagCheckJobStreamTime w k (u / 16) maxOTime + 70) :=
    miniStateOk_mono (fun _ ⟨_, ⟨rdV, rfl, _, hol, hot⟩, _, _, hmf⟩ =>
        ⟨rdV, hol, fun t h1 h2 => hot t h1 h2 h2, hmf⟩)
      (fun _ h => h) le_rfl
      (diagH_jsGuard_ok (Mut := Mut) (R := R) (A := A) (i := i) (trBits := trBits)
        (ΔRow1 := ΔRow1) (rowsOkB := rowsOkB) (outBits := outBits) hCtxMono hJobStream hs0Max
        hOrigFp hOrigFr hctxO hMinFp hfpS0 hpp0 hopP
        (by have := Nat.mul_le_mul_right (diagHRowMem M) hUn
            dsimp only [ΔRow1, ΔRow0]; omega)
        hw1 h2wW hkW h64W hUn hu16W htF_rows htT_rows)
  have hRowPre' : Mk (dgSets (K := 24) [(18, .const 0), (19, .var 8),
        (23, .bin .sub (.var 8) (.bin .div (.var 8) (.const 16)))])
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        outPtr + u / 16 ≤ s.mem.length ∧
        Mf (Env w k R A u i L nl rw hdr trBits U simEnd 1 n n prmPtr outPtr 1 pu) ΔAl2 s)
      (fun s => ∃ env0, PRow 0 env0 s.mem ∧ env0 19 = u ∧ env0 18 = 0 ∧ Mf env0 ΔRow0 s) 35 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨hf, hrb⟩ => ⟨Er 1 0 1, ⟨1, rfl, hrb⟩, rfl, rfl, hf⟩) le_rfl hRowPre
  have hTail : Mk (seqMini (whileMini ((MiniExpr.bin .lt (.var 18) (.var 19) :
          MiniExpr 24).compile 0) (diagHRowBody cOffs dOffs))
        (diagHJSCheck offCheckJobStream))
      (fun s => ∃ env0, PRow 0 env0 s.mem ∧ env0 19 = u ∧ env0 18 = 0 ∧ Mf env0 ΔRow0 s) Post
      ((M / 2 + 1) * (diagHRowTime M + 16) +
        (diagCheckJobStreamTime w k (u / 16) maxOTime + 70)) :=
    miniStateOk_seq hRowLoop hJSGuard
  dsimp only [diagHAfterOut, dgSeqs]; intro code'
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (show 35 + ((M / 2 + 1) * (diagHRowTime M + 16) +
        (diagCheckJobStreamTime w k (u / 16) maxOTime + 70)) ≤
      (M / 2 + 1) * (diagHRowTime M + 16) + diagCheckJobStreamTime w k (u / 16) maxOTime + 450 by
      omega)
    (miniStateOk_seq hRowPre' hTail)
private theorem diagHCondRange_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ}
    {env : Fin 24 → ℕ} (hn1W : env 3 + 1 < 2 ^ cfg.W) (h1W : 1 < 2 ^ cfg.W)
    (h15W : 15 < 2 ^ cfg.W) (h16W : 16 < 2 ^ cfg.W) (hu16W : env 8 / 16 + 1 < 2 ^ cfg.W)
    (h22 : env 22 < 2) :
    (MiniExpr.bin .mul (.var 22) diagHCondRange).safe cfg witBits m env := by
  have hL : ∀ {a b : MiniExpr 24}, a.safe cfg witBits m env → b.safe cfg witBits m env →
      (MiniExpr.bin .lt a b).safe cfg witBits m env ∧
        (MiniExpr.bin .lt a b).eval cfg witBits m env < 2 :=
    fun ha hb => ⟨⟨oLt, ha, hb, trivial⟩, ite01_lt2 _⟩
  have hM : ∀ {a b : MiniExpr 24}, a.safe cfg witBits m env ∧ a.eval cfg witBits m env < 2 →
      b.safe cfg witBits m env ∧ b.eval cfg witBits m env < 2 →
      (MiniExpr.bin .mul a b).safe cfg witBits m env ∧
        (MiniExpr.bin .mul a b).eval cfg witBits m env < 2 :=
    fun ha hb => ⟨⟨oMl, ha.1, hb.1, mul_01_ltW ha.2 hb.2⟩, mul_01_lt2 ha.2 hb.2⟩
  have hAdd3 : (MiniExpr.bin .add (.var 3) (.const 1)).safe cfg witBits m env :=
    ⟨oAd, trivial, h1W, hn1W⟩
  have hDivU : (MiniExpr.bin .add (.bin .div (.var 8) (.const 16)) (.const 1)).safe cfg
      witBits m env := ⟨oAd, ⟨oDv, trivial, h16W, trivial⟩, h1W, hu16W⟩
  have h1 := hL (a := .var 6) (b := .bin .add (.var 3) (.const 1)) trivial hAdd3
  have h2 := hL (a := .var 7) (b := .bin .add (.var 3) (.const 1)) trivial hAdd3
  have h3 := hL (a := .var 8) (b := .bin .add (.var 3) (.const 1)) trivial hAdd3
  have h4 := hL (a := .const 15) (b := .var 8) h15W trivial
  have h5 := hL (a := .var 7) (b := .bin .add (.bin .div (.var 8) (.const 16)) (.const 1))
    trivial hDivU
  have h6 := hL (a := .var 9) (b := .var 6) trivial trivial
  dsimp only [diagHCondRange]
  exact (hM (a := .var 22) ⟨trivial, h22⟩ (hM h1 (hM h2 (hM h3 (hM h4 (hM h5 h6)))))).1
private theorem diagH_condRange_eval {cfg : MiniCfg} {witBits : ℕ → Bool} {env : Fin 24 → ℕ} :
    diagHCondRange.eval cfg witBits [] env =
      if env 6 ≤ env 3 ∧ env 7 ≤ env 3 ∧ env 8 ≤ env 3 ∧ 16 ≤ env 8 ∧
        env 7 ≤ env 8 / 16 ∧ env 9 < env 6 then 1 else 0 := by
  change (if env 6 < env 3 + 1 then 1 else 0) * ((if env 7 < env 3 + 1 then 1 else 0) *
    ((if env 8 < env 3 + 1 then 1 else 0) * ((if 15 < env 8 then 1 else 0) *
    ((if env 7 < env 8 / 16 + 1 then 1 else 0) * (if env 9 < env 6 then 1 else 0))))) = _
  simp only [mul_ite01]
  exact ite_congr_dec (by omega :
    (env 6 < env 3 + 1 ∧ env 7 < env 3 + 1 ∧ env 8 < env 3 + 1 ∧ 15 < env 8 ∧
      env 7 < env 8 / 16 + 1 ∧ env 9 < env 6) ↔
    (env 6 ≤ env 3 ∧ env 7 ≤ env 3 ∧ env 8 ≤ env 3 ∧ 16 ≤ env 8 ∧
      env 7 ≤ env 8 / 16 ∧ env 9 < env 6))
private theorem diagH_hdrRng_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {env env' : Fin 24 → ℕ} {ΔR ΔPow : ℕ}
    (hΔ : ΔR + 401 + 155 ≤ ΔPow)
    (hMax : s0.mem.length + (ΔR + 401) + 145 + 14 ≤ cfg.maxMem)
    (hn1W : env 3 + 1 < 2 ^ cfg.W) (hu16W : env 8 / 16 + 1 < 2 ^ cfg.W) (h22 : env 22 < 2)
    (hUpd : Function.update env 22 (env 22 *
      if env 6 ≤ env 3 ∧ env 7 ≤ env 3 ∧ env 8 ≤ env 3 ∧ 16 ≤ env 8 ∧
        env 7 ≤ env 8 / 16 ∧ env 9 < env 6 then 1 else 0) = env') :
    Mk lib cfg dataBits witBits (dgSet (K := 24) 22 (.bin .mul (.var 22) diagHCondRange))
      (MF cfg dataBits witBits Mut fp 24 s0 env vs cs (ΔR + 401))
      (MF cfg dataBits witBits Mut fp 24 s0 env' vs cs ΔPow) 82 := by
  have hcm : (MiniExpr.bin .mul (.var 22) diagHCondRange).memCost ≤ 145 := by decide
  have hct : (MiniExpr.bin .mul (.var 22) diagHCondRange).timeCost + 5 ≤ 82 := by decide
  intro code'
  exact miniStateOk_mono (fun _ h => ⟨h, trivial⟩)
    (fun _ ⟨hf, _⟩ => mutFrameInv_mono_delta hΔ hf) le_rfl
    (dgSet_mut_ok (i := 22) (e := .bin .mul (.var 22) diagHCondRange) (Δ := ΔR + 401)
      (Δ' := 155) (maxT := 82) (P := fun _ => True) (Q := fun _ => True)
      (by omega) hct (by linarith only [hcm, hMax])
      (fun s _ _ =>
        ⟨diagHCondRange_safe hn1W (cW (by decide)) (cW (by decide)) (cW (by decide)) hu16W h22,
         by dsimp only [MiniExpr.eval, miniBinEval]
            rw [show diagHCondRange.eval cfg witBits s.mem env =
              diagHCondRange.eval cfg witBits [] env from rfl, diagH_condRange_eval]
            exact hUpd,
         fun _ _ => trivial⟩))
private theorem diagH_hdrReads_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {fp M db ctx k maxOMem : ℕ}
    {s0 : MiniState} {vs cs : List ℕ} (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hn2W : M / 2 + 2 < 2 ^ cfg.W)
    (_h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M) (h4w : 4 * diagMaxW M ≤ M / 2) :
    let n := M / 2; let w := diagMaxW M; let y : Fin n → Bool := fun j => dataBits (db + j.val)
    let R := readFinBE y w 0; let A := readFinBE y w w
    let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
    let Δ4w := (M + 1) * 14000 + 251; let ΔR := Δ4w + 4 * w * 140 + 1144
    Mk lib cfg dataBits witBits
      (dgSeqs [dgCall (K := 24) cOffs.offReadBEData 6 [.var 4, .const 0, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 7 [.var 4, .var 4, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 8
          [.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 9
          [.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3]])
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs Δ4w)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs ΔR)
      (4 * (w * 80) + 640) := by
  intro n w y R A u i Δ4w ΔR
  let Eh : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun R0 A0 u0 i0 rd0 tmp0 =>
    diagHEnv M db ctx n w k R0 A0 u0 i0 0 0 0 0 0 0 0 0 0 0 0 0 rd0 tmp0
  let Mf := fun env' Δ' => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs Δ'
  let ΔR1 := Δ4w + w * 140 + 286
  let ΔR2 := ΔR1 + w * 140 + 286; let ΔR3 := ΔR2 + w * 140 + 286
  have hBE : ∀ (dst : Fin 24) (offE : MiniExpr 24) (offVal : ℕ) (env0 env1 : Fin 24 → ℕ)
      (Δ Δ1 : ℕ),
      argsMemCost [.var 4, offE, .var 1, .var 3] + (w * 140 + 246) ≤ w * 140 + 286 →
      argsTimeCost [.var 4, offE, .var 1, .var 3] + (w * 80 + 133) ≤ w * 80 + 160 →
      Δ + (w * 140 + 286) ≤ Δ1 → Δ1 ≤ diagHBodyMem M maxOMem → offVal + w ≤ n →
      (∀ s : MiniState,
        evalArgs cfg witBits s.mem env0 [.var 4, offE, .var 1, .var 3] = [w, offVal, db, n] ∧
        argsSafe cfg witBits s.mem env0 [.var 4, offE, .var 1, .var 3]) →
      Function.update env0 dst (readFinBE y w offVal) = env1 →
      Mk lib cfg dataBits witBits (dgCall cOffs.offReadBEData dst [.var 4, offE, .var 1, .var 3])
        (Mf env0 Δ) (Mf env1 Δ1) (w * 80 + 160) :=
    fun dst offE offVal env0 env1 Δ Δ1 hAm hAt hD hDM hOff hPre hUpd =>
      miniStateOk_mono (fun _ h => ⟨h, trivial⟩) (fun _ ⟨hf, _⟩ => hf) le_rfl
        (dgCallReadBE_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs) (dst := dst)
          (argEs := [.var 4, offE, .var 1, .var 3]) (env := env0) (env' := env1) (len := w)
          (offVal := offVal) (base := db) (limit := n) (Δ := Δ) (Δ1 := Δ1) (maxT := w * 80 + 160)
          (P := fun _ => True) cSpecs.specReadBEData (fun _ _ h _ => h)
          (by linarith only [hAm, hD]) hAt (by linarith only [hAm, hD, hDM, hs0Max]) h2wW hdbn
          (lt_of_le_of_lt hOff (lt_trans (by omega : n < n + 2) hn2W))
          (lt_of_le_of_lt (by omega : db + offVal + w ≤ cfg.M) cfg.hMW)
          (by rw [show readBigEndian w (fun t => if t < n then dataBits (db + t) else false)
                offVal = readFinBE y w offVal from (readFinBE_eq_readBE_slice _ _ _ _).symm]
              exact hUpd) (fun s _ _ => hPre s))
  have hΔR_le : ΔR ≤ diagHBodyMem M maxOMem := by
    clear hBE cSpecs hs0Max h2wW hn2W hdbn h4w
    dsimp only [ΔR, Δ4w, w, diagHBodyMem]; omega
  have hC6 : Mk lib cfg dataBits witBits
      (dgCall (K := 24) cOffs.offReadBEData 6 [.var 4, .const 0, .var 1, .var 3])
      (Mf (Eh 0 0 0 0 0 0) Δ4w) (Mf (Eh R 0 0 0 0 0) ΔR1) (w * 80 + 160) :=
    hBE 6 (.const 0) 0 (Eh 0 0 0 0 0 0) (Eh R 0 0 0 0 0) Δ4w ΔR1
    (by have hAm : argsMemCost ([.var 4, .const 0, .var 1, .var 3] : List (MiniExpr 24)) = 26 := rfl
        rw [hAm]; linarith)
    (by have hAt : argsTimeCost ([.var 4, .const 0, .var 1, .var 3] :
          List (MiniExpr 24)) = 13 := rfl
        rw [hAt]; linarith)
    (Nat.add_assoc Δ4w (w * 140) 286).symm.le
    (by dsimp only [ΔR1, ΔR] at hΔR_le ⊢; linarith only [hΔR_le]) (by omega)
    (fun _ => ⟨rfl, ⟨trivial, cW (by decide), trivial, trivial, trivial⟩⟩)
    diagH_upd6
  have hC7 : Mk lib cfg dataBits witBits
      (dgCall (K := 24) cOffs.offReadBEData 7 [.var 4, .var 4, .var 1, .var 3])
      (Mf (Eh R 0 0 0 0 0) ΔR1) (Mf (Eh R A 0 0 0 0) ΔR2) (w * 80 + 160) :=
    hBE 7 (.var 4) w (Eh R 0 0 0 0 0) (Eh R A 0 0 0 0) ΔR1 ΔR2
    (by have hAm : argsMemCost ([.var 4, .var 4, .var 1, .var 3] : List (MiniExpr 24)) = 32 := rfl
        rw [hAm]; linarith)
    (by have hAt : argsTimeCost ([.var 4, .var 4, .var 1, .var 3] : List (MiniExpr 24)) = 16 := rfl
        rw [hAt]; linarith)
    (Nat.add_assoc ΔR1 (w * 140) 286).symm.le
    (by dsimp only [ΔR2, ΔR1, ΔR] at hΔR_le ⊢; linarith only [hΔR_le]) (by omega)
    (fun _ => ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩)
    diagH_upd7
  have hC8 : Mk lib cfg dataBits witBits
      (dgCall (K := 24) cOffs.offReadBEData 8 [.var 4, .bin .mul (.const 2) (.var 4),
        .var 1, .var 3]) (Mf (Eh R A 0 0 0 0) ΔR2) (Mf (Eh R A u 0 0 0) ΔR3) (w * 80 + 160) :=
    hBE 8 (.bin .mul (.const 2) (.var 4)) (2 * w) (Eh R A 0 0 0 0)
    (Eh R A u 0 0 0) ΔR2 ΔR3
    (by have hAm : argsMemCost ([.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3] :
          List (MiniExpr 24)) = 36 := rfl
        rw [hAm]; linarith)
    (by have hAt : argsTimeCost ([.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3] :
          List (MiniExpr 24)) = 18 := rfl
        rw [hAt]; linarith)
    (Nat.add_assoc ΔR2 (w * 140) 286).symm.le
    (by dsimp only [ΔR3, ΔR2, ΔR1, ΔR] at hΔR_le ⊢; linarith only [hΔR_le]) (by omega)
    (fun _ => ⟨rfl, ⟨trivial, ⟨oMl, cW (by decide), trivial,
      lt_of_le_of_lt (by omega : 2 * w ≤ n) (lt_trans (by omega : n < n + 2) hn2W)⟩,
      trivial, trivial, trivial⟩⟩) diagH_upd8
  have hC9 : Mk lib cfg dataBits witBits
      (dgCall (K := 24) cOffs.offReadBEData 9 [.var 4, .bin .mul (.const 3) (.var 4),
        .var 1, .var 3]) (Mf (Eh R A u 0 0 0) ΔR3) (Mf (Eh R A u i 0 0) ΔR) (w * 80 + 160) :=
    hBE 9 (.bin .mul (.const 3) (.var 4)) (3 * w) (Eh R A u 0 0 0)
    (Eh R A u i 0 0) ΔR3 ΔR
    (by have hAm : argsMemCost ([.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3] :
          List (MiniExpr 24)) = 36 := rfl
        rw [hAm]; linarith)
    (by have hAt : argsTimeCost ([.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3] :
          List (MiniExpr 24)) = 18 := rfl
        rw [hAt]; linarith)
    (by dsimp only [ΔR, ΔR3, ΔR2, ΔR1]; linarith) hΔR_le
    (by omega) (fun _ => ⟨rfl, ⟨trivial, ⟨oMl, cW (by decide), trivial,
      lt_of_le_of_lt (by omega : 3 * w ≤ n) (lt_trans (by omega : n < n + 2) hn2W)⟩,
      trivial, trivial, trivial⟩⟩) diagH_upd9
  intro code'
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (show (w * 80 + 160) + ((w * 80 + 160) + ((w * 80 + 160) + (w * 80 + 160))) ≤
      4 * (w * 80) + 640 by linarith)
    (miniStateOk_seq hC6 (miniStateOk_seq hC7 (miniStateOk_seq hC8 hC9)))
private theorem diagH_hdrIsPow2_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {offIsPow2 fp M db ctx n w k R A u i ΔR : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hSub : MiniSubSpec isPow2Code lib offIsPow2 cfg dataBits witBits
      (fun _ args => ∃ n, args = [n] ∧ 2 * n < 2 ^ cfg.W)
      (fun _ args _ res => ∃ n, args = [n] ∧ res = [if isPow2Bool n then 1 else 0])
      (fun _ => 1 + 4 + 14 * 1 + 64) (fun _ => 2 + 6 * 1 + 30))
    (hMax : s0.mem.length + ΔR + 600 ≤ cfg.maxMem)
    (h2R : 2 * R < 2 ^ cfg.W) (h2A : 2 * A < 2 ^ cfg.W) (h2u : 2 * u < 2 ^ cfg.W) :
    let Eh : ℕ → ℕ → Fin 24 → ℕ :=
      diagHEnv M db ctx n w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0
    let pR := if isPow2Bool R then 1 else 0; let pA := if isPow2Bool A then 1 else 0
    let pu := if isPow2Bool u then 1 else 0
    Mk lib cfg dataBits witBits
      (dgSeqs [dgCall (K := 24) offIsPow2 22 [.var 6], dgCall (K := 24) offIsPow2 23 [.var 7],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgCall (K := 24) offIsPow2 23 [.var 8],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23))])
      (MF cfg dataBits witBits Mut fp 24 s0 (Eh 0 0) vs cs ΔR)
      (MF cfg dataBits witBits Mut fp 24 s0 (Eh (pR * pA * pu) pu) vs cs (ΔR + 401))
      (50 + (50 + (14 + (50 + 14)))) := by
  intro Eh pR pA pu
  let Mf := fun env' Δ' => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs Δ'
  have hP1 : Mk lib cfg dataBits witBits (dgCall (K := 24) offIsPow2 22 [.var 6])
      (Mf (Eh 0 0) ΔR) (Mf (Eh pR 0) (ΔR + 115)) 50 :=
    dgCallIsPow2_ok hSub (Δ := ΔR) (Δ1 := ΔR + 115) le_rfl (by linarith only [hMax]) h2R rfl
      diagH_upd22
  have hP2 : Mk lib cfg dataBits witBits (dgCall (K := 24) offIsPow2 23 [.var 7])
      (Mf (Eh pR 0) (ΔR + 115)) (Mf (Eh pR pA) (ΔR + 230)) 50 :=
    dgCallIsPow2_ok hSub (Δ := ΔR + 115) (Δ1 := ΔR + 230) le_rfl (by linarith only [hMax]) h2A rfl
      diagH_upd23
  have hM1 : Mk lib cfg dataBits witBits (dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)))
      (Mf (Eh pR pA) (ΔR + 230)) (Mf (Eh (pR * pA) pA) (ΔR + 258)) 14 :=
    dgSet_mul_ok (i := 22) (a := 22) (b := 23) (Δ := ΔR + 230) (Δ1 := ΔR + 258) le_rfl
      (by linarith only [hMax]) (by change pR * pA < 2 ^ cfg.W; dsimp only [pR, pA]
                                    exact cW_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _))) diagH_upd22
  have hP3 : Mk lib cfg dataBits witBits (dgCall (K := 24) offIsPow2 23 [.var 8])
      (Mf (Eh (pR * pA) pA) (ΔR + 258)) (Mf (Eh (pR * pA) pu) (ΔR + 373)) 50 :=
    dgCallIsPow2_ok hSub (Δ := ΔR + 258) (Δ1 := ΔR + 373) le_rfl (by linarith only [hMax]) h2u rfl
      diagH_upd23
  have hM2 : Mk lib cfg dataBits witBits (dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)))
      (Mf (Eh (pR * pA) pu) (ΔR + 373)) (Mf (Eh (pR * pA * pu) pu) (ΔR + 401)) 14 :=
    dgSet_mul_ok (i := 22) (a := 22) (b := 23) (Δ := ΔR + 373) (Δ1 := ΔR + 401) le_rfl
      (by linarith only [hMax])
      (by change pR * pA * pu < 2 ^ cfg.W; dsimp only [pR, pA, pu]
          exact cW_le1 (mul_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _)) (ite01_le1 _)))
      diagH_upd22
  intro code'
  exact miniStateOk_seq hP1 (miniStateOk_seq hP2 (miniStateOk_seq hM1 (miniStateOk_seq hP3 hM2)))
private theorem diagH_hdrPow_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {fp M db ctx k maxOMem : ℕ}
    {s0 : MiniState} {vs cs : List ℕ} (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hWp2 : 2 ^ (diagMaxW M + 2) < 2 ^ cfg.W)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (h4w : 4 * diagMaxW M ≤ M / 2) :
    let n := M / 2; let w := diagMaxW M; let y : Fin n → Bool := fun j => dataBits (db + j.val)
    let R := readFinBE y w 0; let A := readFinBE y w w
    let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
    let pR := if isPow2Bool R then 1 else 0; let pA := if isPow2Bool A then 1 else 0
    let pu := if isPow2Bool u then 1 else 0
    let pRng := if R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R then 1 else 0
    let Δ4w := (M + 1) * 14000 + 251; let ΔPow := Δ4w + 4 * w * 140 + 1700
    Mk lib cfg dataBits witBits
      (dgSeqs [ dgCall (K := 24) cOffs.offReadBEData 6 [.var 4, .const 0, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 7 [.var 4, .var 4, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 8
          [.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 9
          [.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3],
        dgCall (K := 24) cOffs.offIsPow2 22 [.var 6],
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 7],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 8],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgSet (K := 24) 22 (.bin .mul (.var 22) diagHCondRange)])
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs Δ4w)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0 (pR * pA * pu * pRng) pu)
        vs cs ΔPow) (4 * (w * 80) + 900) := by
  intro n w y R A u i pR pA pu pRng Δ4w ΔPow
  let Eh : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun R0 A0 u0 i0 rd0 tmp0 =>
    diagHEnv M db ctx n w k R0 A0 u0 i0 0 0 0 0 0 0 0 0 0 0 0 0 rd0 tmp0
  let Mf := fun env' Δ' => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs Δ'
  let ΔR := Δ4w + 4 * w * 140 + 1144
  have hReads : Mk lib cfg dataBits witBits
      (dgSeqs [dgCall (K := 24) cOffs.offReadBEData 6 [.var 4, .const 0, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 7 [.var 4, .var 4, .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 8
          [.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3],
        dgCall (K := 24) cOffs.offReadBEData 9
          [.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3]])
      (Mf (Eh 0 0 0 0 0 0) Δ4w) (Mf (Eh R A u i 0 0) ΔR) (4 * (w * 80) + 640) :=
    diagH_hdrReads_ok (Mut := Mut) (fp := fp) (ctx := ctx) (k := k) (vs := vs) (cs := cs)
      cSpecs hs0Max h2wW hn2W h64W hdbn h4w
  have h2WBound : ∀ x, x < 2 ^ w → 2 * x < 2 ^ cfg.W := fun _ hx =>
    lt_trans (b := 2 ^ (w + 1)) (by
        rw [Nat.pow_succ']; exact Nat.mul_lt_mul_of_pos_left hx (by decide))
      (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega)) hWp2)
  have hΔR_600 : ΔR + 600 ≤ diagHBodyMem M maxOMem := by
    clear cSpecs hs0Max h2wW hWp2 hn2W h64W hdbn h4w hReads h2WBound
    dsimp only [ΔR, Δ4w, w, diagHBodyMem]; omega
  have hPow : Mk lib cfg dataBits witBits
      (dgSeqs [dgCall (K := 24) cOffs.offIsPow2 22 [.var 6],
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 7],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 8],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23))])
      (Mf (Eh R A u i 0 0) ΔR) (Mf (Eh R A u i (pR * pA * pu) pu) (ΔR + 401))
      (50 + (50 + (14 + (50 + 14)))) :=
    diagH_hdrIsPow2_ok cSpecs.specIsPow2 (by linarith only [hΔR_600, hs0Max])
      (h2WBound R (readFinBE_lt_two_pow y w 0)) (h2WBound A (readFinBE_lt_two_pow y w w))
      (h2WBound u (readFinBE_lt_two_pow y w (2 * w)))
  have hu16W : u / 16 + 1 < 2 ^ cfg.W := by
    have h1 : u / 16 ≤ u := Nat.div_le_self u 16
    have h2 : u < 2 ^ w := readFinBE_lt_two_pow y w (2 * w)
    linarith only [h1, h2, h2wW]
  have hΔRng : ΔR + 401 + 155 ≤ ΔPow := by
    clear cSpecs hs0Max h2wW hWp2 hn2W h64W hdbn h4w hReads h2WBound hΔR_600 hPow hu16W
    dsimp only [ΔPow, ΔR]; omega
  have hM3 : Mk lib cfg dataBits witBits
      (dgSeqs [dgSet (K := 24) 22 (.bin .mul (.var 22) diagHCondRange)])
      (Mf (Eh R A u i (pR * pA * pu) pu) (ΔR + 401))
      (Mf (Eh R A u i (pR * pA * pu * pRng) pu) ΔPow) 82 :=
    diagH_hdrRng_ok (env := Eh R A u i (pR * pA * pu) pu)
      (env' := Eh R A u i (pR * pA * pu * pRng) pu) (ΔR := ΔR) (ΔPow := ΔPow) hΔRng
      (by linarith only [hΔR_600, hs0Max]) (lt_trans (Nat.lt_succ_self (n + 1)) hn2W) hu16W
      (by change pR * pA * pu < 2; dsimp only [pR, pA, pu]
          exact lt_of_le_of_lt
            (mul_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _)) (ite01_le1 _)) (by decide))
      diagH_upd22
  have hPowTail : Mk lib cfg dataBits witBits
      (dgSeqs [dgCall (K := 24) cOffs.offIsPow2 22 [.var 6],
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 7],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgCall (K := 24) cOffs.offIsPow2 23 [.var 8],
        dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
        dgSet (K := 24) 22 (.bin .mul (.var 22) diagHCondRange)])
      (Mf (Eh R A u i 0 0) ΔR) (Mf (Eh R A u i (pR * pA * pu * pRng) pu) ΔPow)
      ((50 + (50 + (14 + (50 + 14)))) + 82) :=
    dgSeqs_seq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hPow hM3
  intro code'
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (show (4 * (w * 80) + 640) + ((50 + (50 + (14 + (50 + 14)))) + 82) ≤
      4 * (w * 80) + 900 by linarith)
    (dgSeqs_seq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hReads hPowTail)
private theorem diagH_padLoop_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M db ctx k R A u i trBits pr prm pu ΔP1 maxOMem : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hMinFp : cfg.minAddr ≤ fp) (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hdbn : db + M / 2 ≤ cfg.M) (_h64W : 64 < 2 ^ cfg.W) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hΔP1 : ΔP1 ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + 2269) :
    let n := M / 2; let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
    let nl := Compression.bitonicLayerCount L; let rw := 31 + 5 * nl
    let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let padOkB : Bool := (List.finRange n).all fun idx =>
      if hdr + trBits ≤ idx.val then !(dataBits (db + idx.val)) else true
    let okPad : ℕ := if padOkB then 1 else 0; let ΔPad1 := ΔP1 + 58 + (M / 2) * 100 + 18
    Mk lib cfg dataBits witBits
      (dgSeqs [ dgSets (K := 24)
          [(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)],
        dgProdLoopCode (K := 24) 17 18 19
          (.bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0))])
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 pr prm pu) vs cs ΔP1)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd okPad n n 0 pr prm pu)
        vs cs ΔPad1) ((M / 2 + 1) * 50 + 30) := by
  intro n w L nl rw hdr U simEnd padOkB okPad ΔPad1
  let Env := diagHEnv M db ctx n; let ΔPad0 := ΔP1 + 58
  let Mf := fun env' Δ' => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs Δ'
  have hPadPre : MiniStateOk lib
      (dgSets [(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)]) cfg dataBits
      witBits (Mf (Env w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 pr prm pu) ΔP1)
      (Mf (Env w k R A u i L nl rw hdr trBits U simEnd 1 (hdr + trBits) n 0 pr prm pu) ΔPad0) 30 :=
    dgSetsPure_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs)
      [(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)]
      (env := Env w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 pr prm pu)
      (env' := Env w k R A u i L nl rw hdr trBits U simEnd 1 (hdr + trBits) n 0 pr prm pu)
      (Δ := ΔP1) (Δ1 := ΔPad0) (maxT := 30) le_rfl (by decide)
      (by have hm : dgSetsMem ([(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)] :
            List (Fin 24 × MiniExpr 24)) = 58 := rfl
          have h0 : ΔP1 + 58 + 14 ≤ diagHBodyMem M maxOMem := by
            clear hMinFp hdbn h2wW hsumW hFit2 hs0Max
            dsimp only [diagHBodyMem]; omega
          rw [hm]; linarith only [h0, hs0Max])
      (fun _ _ => ⟨⟨cW (by decide), ⟨oAd, trivial, trivial, lt_trans hsumW h2wW⟩, trivial,
        trivial⟩, by funext x; fin_cases x <;> rfl⟩)
  have hdbnW : db + n < 2 ^ cfg.W := lt_of_le_of_lt hdbn cfg.hMW
  let EStart : Fin 24 → ℕ :=
    Env w k R A u i L nl rw hdr trBits U simEnd 1 (hdr + trBits) n 0 pr prm pu
  have hPL : Mk lib cfg dataBits witBits
      (dgProdLoopCode (K := 24) 17 18 19
        (.bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0)))
      (fun s => ∃ (env0 : Fin 24 → ℕ), (env0 = EStart ∧ db + n ≤ s.mem.length ∧
        ∀ t, t < n → s.mem[db + t]? = some (if dataBits (db + t) then 1 else 0)) ∧
        env0 19 = n ∧ env0 18 = hdr + trBits ∧ env0 17 < 2 ∧ Mf env0 ΔPad0 s)
      (fun s => ∃ (env0 env1 : Fin 24 → ℕ), (env0 = EStart ∧ db + n ≤ s.mem.length ∧
        ∀ t, t < n → s.mem[db + t]? = some (if dataBits (db + t) then 1 else 0)) ∧
        (∀ k', k' ≠ 17 → k' ≠ 18 → env1 k' = env0 k') ∧ env1 19 = n ∧ env1 18 = n ∧
        (env1 17 = if env0 17 = 1 ∧ ∀ t, hdr + trBits ≤ t → t < n → dataBits (db + t) = false
          then 1 else 0) ∧ Mf env1 (ΔPad0 + (n - (hdr + trBits)) * 100 + 18) s)
      ((M / 2 + 1) * 50) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨e0, e1, hP, hro, h19, h18, h17, hmf⟩ =>
        ⟨e0, e1, hP, hro, h19, h18, by rw [h17]; exact ite_congr_dec Iff.rfl, hmf⟩) le_rfl
      (dgProdLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
    (okIdx := (17 : Fin 24)) (idx := 18) (limIdx := 19)
    (predE := .bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0)) (by decide) (by decide)
    (by decide) (P := fun m env0 => env0 = EStart ∧
      db + n ≤ m.length ∧ ∀ t, t < n → m[db + t]? = some (if dataBits (db + t) then 1 else 0))
    (test := fun _ _ t => dataBits (db + t) = false) (startVal := hdr + trBits) (limVal := n)
    (baseΔ := ΔPad0) (iterΔ := 100) (stepTime := 39) (maxIter := M / 2)
    (maxTotalTime := (M / 2 + 1) * 50) hFit2 (Nat.sub_le _ _) (by decide) (by decide) le_rfl
    (by have hm : (n - (hdr + trBits)) * 100 ≤ (M / 2) * 100 :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h0 : ΔPad0 + (n - (hdr + trBits)) * 100 + 30 ≤ diagHBodyMem M maxOMem := by
          clear hPadPre hMinFp hdbn h2wW hsumW hFit2 hs0Max hdbnW
          dsimp only [ΔPad0, n, diagHBodyMem] at hm ⊢; omega
        linarith only [h0, hs0Max])
    (fun _ _ _ ⟨he0, hsl, hdat⟩ hfr =>
      ⟨he0, le_trans hsl hfr.1, fun t ht => by
        have := cfg.minAddr_ge
        rw [hfr.2 (db + t) (by omega) (by omega) (by omega), hdat t ht]⟩)
    (fun _ _ _ _ _ _ _ _ => Iff.rfl) (fun s env _ t ht ⟨he0, _, hdat⟩ _ hidx _ hro => by
      subst he0
      have e10 : env 1 = db := hro 1 (by decide) (by decide)
      have hgd : s.mem.getD (db + (hdr + trBits + t)) 0 =
          if dataBits (db + (hdr + trBits + t)) then 1 else 0 := by
        rw [List.getD_eq_getElem?_getD, hdat (hdr + trBits + t) (by omega)]; rfl
      refine ⟨⟨oEq, ⟨⟨oAd, trivial, trivial, by
          dsimp only [MiniBinSafe, MiniExpr.eval, miniBinEval]; rw [e10, hidx]
          exact lt_of_le_of_lt (by omega) hdbnW⟩,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [e10, hidx]; omega,
        by dsimp only [MiniExpr.eval, miniBinEval]; rw [e10, hidx]; omega⟩,
        cW (by decide), trivial⟩, ?_⟩
      simp only [MiniExpr.eval, miniBinEval, e10, hidx, hgd]
      cases dataBits (db + (hdr + trBits + t)) <;> simp))
  have hPadLoop : MiniStateOk lib
      (dgProdLoopCode 17 18 19 (.bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0)))
      cfg dataBits witBits
      (Mf (Env w k R A u i L nl rw hdr trBits U simEnd 1 (hdr + trBits) n 0 pr prm pu) ΔPad0)
      (Mf (Env w k R A u i L nl rw hdr trBits U simEnd okPad n n 0 pr prm pu) ΔPad1)
      ((M / 2 + 1) * 50) := miniStateOk_mono (fun _ hmf =>
        ⟨_, ⟨rfl, by have := hmf.1.1.hLen; have := cfg.minAddr_ge; omega,
            fun t ht => hmf.1.1.hData (db + t) (by omega)⟩,
          rfl, rfl, by change 1 < 2; decide, hmf⟩)
      (fun _ ⟨_, env1, ⟨he0, _⟩, hro, _, h18, h17, hmf⟩ => by
        subst he0
        have h17eq : env1 17 = okPad := by
          dsimp only [okPad, padOkB]; rw [h17]
          exact ite_congr_dec ⟨fun ⟨_, h⟩ => (diagH_padOk_iff _ _ _ _ _).mpr h,
            fun h => ⟨rfl, (diagH_padOk_iff _ _ _ _ _).mp h⟩⟩
        have heq : env1 = Env w k R A u i L nl rw hdr trBits U simEnd okPad n n 0 pr prm pu := by
          funext x
          by_cases h17x : x = 17
          · subst h17x; exact h17eq
          · by_cases h18x : x = 18
            · subst h18x; exact h18
            · rw [hro x h17x h18x]
              fin_cases x <;> first | exact absurd rfl h17x | exact absurd rfl h18x | rfl
        have hle : ΔPad0 + (n - (hdr + trBits)) * 100 + 18 ≤ ΔPad1 := by
          have hm : (n - (hdr + trBits)) * 100 ≤ (M / 2) * 100 :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _); dsimp only [ΔPad1]; omega
        rw [heq] at hmf; exact mutFrameInv_mono_delta hle hmf) le_rfl hPL
  dsimp only [dgSeqs]; intro code'
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (Nat.add_comm _ _).le
    (miniStateOk_seq hPadPre hPadLoop)
private theorem diagH_setPrms_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp M db ctx n w k R A u i pAll pu ΔPrmG : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hMax : s0.mem.length + ΔPrmG + 274 ≤ cfg.maxMem)
    (hw1 : 1 ≤ w) (h2wW : 2 ^ w < 2 ^ cfg.W)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hLL1W : (Nat.clog 2 R + Nat.clog 2 u) * (Nat.clog 2 R + Nat.clog 2 u + 1) < 2 ^ w)
    (hrwW : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ w)
    (hhdrW : (4 + A) * w < 2 ^ w)
    (h4LuW : 4 * (Nat.clog 2 R + Nat.clog 2 u) * u < 2 ^ w)
    (hrwwW : (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * w < 2 ^ w)
    (htrW : 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * w < 2 ^ w)
    (hUW : R * u < 2 ^ w) :
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let trBits := 4 * L * u * rw * w
    let U := R * u; let simEnd := U - U / 16
    Mk lib cfg dataBits witBits (dgSets diagHPrmSteps)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0 pAll pu) vs cs ΔPrmG)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 0 pAll pu)
        vs cs (ΔPrmG + 260)) 150 := by
  intro L nl rw hdr trBits U simEnd
  have hnlEq : L * (L + 1) / 2 = nl := (bitonicLayerCount_eq L).symm
  have hL2w : L < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right L (Nat.succ_pos _)) hLL1W
  have hL12w : L + 1 < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left (L + 1) hL1) hLL1W
  have h5n : 5 * (L * (L + 1) / 2) < rw := by rw [hnlEq]; dsimp only [rw]; omega
  have hm : dgSetsMem diagHPrmSteps ≤ 260 := by decide
  have ht : dgSetsTime diagHPrmSteps ≤ 150 := by decide
  intro code'
  exact dgSetsPure_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs) diagHPrmSteps
    (env := diagHEnv M db ctx n w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0 pAll pu)
    (env' := diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 0 pAll pu)
    (Δ := ΔPrmG) (Δ1 := ΔPrmG + 260) (maxT := 150) (by omega) ht (by omega)
    (fun _ _ => ⟨by
      dsimp only [diagHPrmSteps, dgSetsSafe, dgSetsEval, MiniExpr.indep, MiniExpr.eval,
        miniBinEval, diagHEnv]
      refine ⟨⟨oAd, trivial, trivial, lt_trans hL2w h2wW⟩,
        ⟨⟨oDv, ⟨oMl, trivial, ⟨oAd, trivial, cW (by decide), lt_trans hL12w h2wW⟩,
          lt_trans hLL1W h2wW⟩, cW (by decide), trivial⟩,
        ⟨⟨oAd, cW (by decide), ⟨oMl, cW (by decide), trivial,
          lt_trans h5n (lt_trans hrwW h2wW)⟩,
          by change 31 + 5 * (L * (L + 1) / 2) < 2 ^ cfg.W
             rw [hnlEq]; exact lt_trans hrwW h2wW⟩,
        ⟨⟨oMl, ⟨oAd, cW (by decide), trivial,
          lt_of_le_of_lt (Nat.le_mul_of_pos_right (4 + A) hw1) (lt_trans hhdrW h2wW)⟩, trivial,
          lt_trans hhdrW h2wW⟩,
        ⟨⟨oMl, ⟨oMl, ⟨oMl, cW (by decide), trivial, h4LW⟩, trivial, lt_trans h4LuW h2wW⟩,
          ⟨oMl, trivial, trivial,
            by change (31 + 5 * (L * (L + 1) / 2)) * w < 2 ^ cfg.W
               rw [hnlEq]; exact lt_trans hrwwW h2wW⟩,
          by change 4 * L * u * ((31 + 5 * (L * (L + 1) / 2)) * w) < 2 ^ cfg.W
             rw [hnlEq]
             rw [show 4 * L * u * ((31 + 5 * nl) * w) = trBits by dsimp only [trBits, rw]; ring]
             exact lt_trans htrW h2wW⟩, ⟨⟨oMl, trivial, trivial, lt_trans hUW h2wW⟩,
        ⟨⟨oSb, trivial, ⟨oDv, trivial, cW (by decide), trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩,
      by
        funext x; rcases x with ⟨k', hk'⟩
        match k' with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 15 | 16
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
        | 11 => exact hnlEq
        | 12 => change 31 + 5 * (L * (L + 1) / 2) = 31 + 5 * nl; rw [hnlEq]
        | 14 =>
          change 4 * L * u * ((31 + 5 * (L * (L + 1) / 2)) * w) = 4 * L * u * rw * w
          rw [hnlEq]; dsimp only [rw]; ring
        | _ + 24 => exact absurd hk' (by omega)⟩)
private theorem diagH_fitCond_safe {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ}
    {env : Fin 24 → ℕ} (hSum : env 13 + env 14 < 2 ^ cfg.W) (hN1 : env 3 + 1 < 2 ^ cfg.W) :
    (MiniExpr.bin .mul (.bin .lt (.const 0) (.var 10))
      (.bin .lt (.bin .add (.var 13) (.var 14))
        (.bin .add (.var 3) (.const 1)))).safe cfg witBits m env :=
  ⟨oMl, ⟨oLt, cW0, trivial, trivial⟩,
    ⟨oLt, ⟨oAd, trivial, trivial, hSum⟩, ⟨oAd, trivial, cW1, hN1⟩, trivial⟩,
    cW_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _))⟩
private theorem diagH_fitCond_eval {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ}
    {env : Fin 24 → ℕ} :
    (MiniExpr.bin .mul (.bin .lt (.const 0) (.var 10))
      (.bin .lt (.bin .add (.var 13) (.var 14))
        (.bin .add (.var 3) (.const 1)))).eval cfg witBits m env =
    (if 0 < env 10 then 1 else 0) * (if env 13 + env 14 < env 3 + 1 then 1 else 0) := rfl
private theorem bool_and4_f1 {a b c d : Bool} (h : a = false) :
    (a && b && c && d) = false := by subst h; rfl
private theorem bool_and4_f2 {a b c d : Bool} (h : b = false) :
    (a && b && c && d) = false := by subst h; simp only [Bool.and_false, Bool.false_and]
private theorem bool_and4_f3 {a b c d : Bool} (h : c = false) :
    (a && b && c && d) = false := by subst h; simp only [Bool.and_false, Bool.false_and]
private theorem bool_and4_t {a b c d : Bool} (ha : a = true) (hb : b = true)
    (hc : c = true) : (a && b && c && d) = d := by subst ha hb hc; rfl
private theorem diagHWithOracle_nofit {qOracle : (k : ℕ) → (Fin k → Bool) → Bool}
    {M : ℕ} {y : Fin (M / 2) → Bool} (hn64 : 64 ≤ M / 2) (h4w : 4 * diagMaxW M ≤ M / 2)
    (hPrm : let n := M / 2; let w := diagMaxW M
      let R := readFinBE y w 0; let A := readFinBE y w w
      let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
      (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
        decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true)
    (hNF : let w := diagMaxW M; let R := readFinBE y w 0; let A := readFinBE y w w
      let u := readFinBE y w (2 * w); let L := Nat.clog 2 R + Nat.clog 2 u
      ¬ (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2) :
    diagHWithOracle qOracle M y = false := by
  dsimp only [diagHWithOracle]
  exact (if_neg (by omega : ¬ M / 2 < 64)).trans
    ((if_pos h4w).trans ((if_pos hPrm).trans (if_neg (fun h => hNF h.2.2))))
private theorem diagH_outBits_eq {n w A u L rw : ℕ} {y : Fin n → Bool} :
    (fun j => if j < u / 16 then
      let row := u - u / 16 + j
      if hrow : row < u then
        decide (readFinBE y w ((4 + A) * w +
          (((⟨row, hrow⟩ : Fin u).val * (4 * L) + 0) * rw + 29) * w) % 2 = 1)
      else false else false) =
    (fun q => if q < u / 16 then
      let row := u - u / 16 + q
      if row < u then
        decide (readFinBE y w ((4 + A) * w + ((row * (4 * L)) * rw + 29) * w) % 2 = 1)
      else false else false) := by
  funext q; by_cases h1 : q < u / 16
  · rw [if_pos h1, if_pos h1]; by_cases h2 : u - u / 16 + q < u
    · exact (dif_pos h2).trans (if_pos h2).symm
    · exact (dif_neg h2).trans (if_neg h2).symm
  · rw [if_neg h1, if_neg h1]
private theorem diagHWithOracle_fit_eq {qOracle : (k : ℕ) → (Fin k → Bool) → Bool}
    {M db : ℕ} {dataBits : ℕ → Bool} (hn64 : 64 ≤ M / 2) (h4w : 4 * diagMaxW M ≤ M / 2)
    (hPrm : let n := M / 2; let w := diagMaxW M
      let y : Fin n → Bool := fun j => dataBits (db + j.val)
      let R := readFinBE y w 0; let A := readFinBE y w w
      let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
      (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
        decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true)
    (hFit : let n := M / 2; let w := diagMaxW M
      let y : Fin n → Bool := fun j => dataBits (db + j.val)
      let R := readFinBE y w 0; let A := readFinBE y w w
      let u := readFinBE y w (2 * w); let L := Nat.clog 2 R + Nat.clog 2 u
      1 ≤ L ∧ (4 + A) * w + 4 * L * u * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ n) :
    let n := M / 2; let w := 64 * Nat.clog 2 (n + 2); let k := natRoot200 M
    let y : Fin n → Bool := fun j => dataBits (db + j.val)
    let R := readFinBE y w 0; let A := readFinBE y w w
    let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let trBits := 4 * L * u * rw * w
    let U := R * u; let simEnd := U - U / 16
    let sw : Fin u → ℕ → ℕ → ℕ := fun j' sl off =>
      readFinBE y w (hdr + ((j'.val * (4 * L) + sl) * rw + off) * w)
    diagHWithOracle qOracle M y =
      (((List.finRange n).all fun idx => if hdr + trBits ≤ idx.val then !y idx else true) &&
      diagXorCommCheck (L := L) (rowWords := rw) (fun j' d => sw j' 0 d.val)
        (fun j' d => sw j' 1 d.val) (fun j' m d => sw j' (2 + 2 * m.val) d.val) &&
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n db hdr w R A u i L rw simEnd q.val &&
        diagLayersSortedBool dataBits n db hdr w R u i L nl rw q.val) &&
      checkJobStreamWith qOracle w k (fun q => if q < u / 16 then
        let row := u - u / 16 + q
        if row < u then decide (readFinBE y w (hdr + ((row * (4 * L)) * rw + 29) * w) % 2 = 1)
        else false else false) (u / 16) 0 (u / 16 + 1)) := by
  intro n w k y R A u i L nl rw hdr trBits U simEnd sw
  rw [diagHWithOracle]
  refine (if_neg (by omega : ¬ M / 2 < 64)).trans ((if_pos h4w).trans ((if_pos hPrm).trans
    ((if_pos ⟨hFit.1, bitonicSchedule_length L, hFit.2⟩).trans ?_)))
  refine congrArg₂ (· && ·) ?_ (congrArg (fun f =>
    checkJobStreamWith qOracle w k f (u / 16) 0 (u / 16 + 1)) diagH_outBits_eq)
  refine congrArg₂ (· && ·) rfl ?_
  clear hn64 h4w hPrm hFit
  refine congrArg (List.all (List.finRange u)) (funext fun j => ?_)
  rw [diagRamRowBool, diagLayersSortedBool]
  refine (Bool.and_assoc _ _ _).trans (congrArg₂ (· && ·) ?_ (congrArg₂ (· && ·) ?_ ?_))
  · let v : ℕ → ℕ := fun off =>
      readFinBE y w (hdr + ((j.val * (4 * L) + 0) * rw + off) * w)
    let rcvM : Fin (2 * L - 1) → ℕ → ℕ := fun m off =>
      if off < rw then readFinBE y w (hdr + ((j.val * (4 * L) + (3 + 2 * m.val)) * rw + off) * w)
      else 0
    cases decodeProbeTuple v 25 with
    | none => simp -zeta only
    | some p0 =>
      simp -zeta only
      by_cases h1 : p0.rowNum ≠ i + R * j.val
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i + R * j.val < R * A
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : simEnd ≤ i + R * j.val
          · rw [if_pos h3, if_pos h3]
          · rw [if_neg h3, if_neg h3]
            cases decodeRAMStateVec v with
            | none => simp -zeta only
            | some st =>
              simp -zeta only
              cases stepRAMMicro w R A u (i + R * j.val) (v 24 == 1) p0.val st with
              | none => simp -zeta only
              | some _ =>
                simp -zeta only
                by_cases h4 : i + R * j.val + 1 < simEnd
                · rw [if_pos h4, if_pos h4]
                  cases diagMaskSlot L ((i + R * j.val) ^^^ (i + R * j.val + 1)) with
                  | none => simp -zeta only; rfl
                  | some m =>
                    simp -zeta only [dite_eq_ite]
                    cases decodeRAMStateVec (rcvM m) with
                    | none => simp -zeta only; rfl
                    | some _ => simp -zeta only; rfl
                · rw [if_neg h4, if_neg h4]
  · let v : ℕ → ℕ := fun off =>
      readFinBE y w (hdr + ((j.val * (4 * L) + 0) * rw + off) * w)
    let rcvM : Fin (2 * L - 1) → ℕ → ℕ := fun m off =>
      if off < rw then readFinBE y w (hdr + ((j.val * (4 * L) + (3 + 2 * m.val)) * rw + off) * w)
      else 0
    refine congrArg (List.all (List.finRange nl)) (funext fun lIdx => ?_)
    cases (bitonicSchedule L).getD lIdx.val (0, 0) with
    | mk _ sb =>
      simp -zetaDelta only
      cases diagMaskSlot L (2 ^ sb) with
      | none => simp -zetaDelta only
      | some m =>
        simp -zetaDelta only [dite_eq_ite]
        cases decodeProbeTuple v (25 + 5 * lIdx.val) with
        | none => simp -zetaDelta only
        | some _ =>
          cases decodeProbeTuple (rcvM m) (25 + 5 * lIdx.val) with
          | none => simp -zetaDelta only
          | some _ =>
            cases decodeProbeTuple v (25 + 5 * (lIdx.val + 1)) with
            | none => simp -zetaDelta only
            | some _ => simp -zetaDelta only; rfl
  · let v : ℕ → ℕ := fun off =>
      readFinBE y w (hdr + ((j.val * (4 * L) + 0) * rw + off) * w)
    let rcvM : Fin (2 * L - 1) → ℕ → ℕ := fun m off =>
      if off < rw then readFinBE y w (hdr + ((j.val * (4 * L) + (3 + 2 * m.val)) * rw + off) * w)
      else 0
    cases decodeProbeTuple v (25 + 5 * nl) with
    | none => simp -zeta only
    | some _ =>
      simp -zeta only
      by_cases h0 : i + R * j.val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        cases diagMaskSlot L ((i + R * j.val - 1) ^^^ (i + R * j.val)) with
        | none => simp -zeta only
        | some m =>
          simp -zeta only [dite_eq_ite]
          cases decodeProbeTuple (rcvM m) (25 + 5 * nl) with
          | none => simp -zeta only
          | some _ => simp -zeta only; rfl
private theorem diagH_fitTime_le (M maxOTime : ℕ) :
    (M / 2 + 1) * 50 + diagXorCommTime (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) +
      ((M / 2 + 1) * (diagHRowTime M + 16) +
        diagCheckJobStreamTime (diagMaxW M) (natRoot200 M) (M / 32) maxOTime) + 1200 ≤
    diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (diagMaxW M * 80) - 1250 := by
  dsimp only [diagHBodyTime]; omega
private theorem diagH_commMem_le (M maxOMem : ℕ) :
    (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2463 + M / 32 + 1000 ≤
    diagHBodyMem M maxOMem := by
  dsimp only [diagHBodyMem]; omega
private theorem diagH_commMem0_le (M maxOMem : ℕ) :
    (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2463 + 1000 ≤
    diagHBodyMem M maxOMem := by
  dsimp only [diagHBodyMem]; omega
private theorem diagH_padMem_le (M maxOMem : ℕ) :
    (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + 2345 + 100 ≤
    diagHBodyMem M maxOMem := by
  dsimp only [diagHBodyMem]; omega
private theorem diagH_afterComm_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx R A u i trBits pu ΔC0 : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {target : Bool} (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hΔC0 : ΔC0 ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2473)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hW2 : 2 * diagMaxW M + 5 < cfg.W)
    (hkW : natRoot200 M + 1 < 2 ^ cfg.W) (h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (hR1 : 1 ≤ R) (hA1 : 1 ≤ A) (hUn : u ≤ M / 2) (hu16 : 16 ≤ u)
    (hAu16 : A ≤ u / 16) (hiR : i < R) (hR2w : R < 2 ^ diagMaxW M) (hA2w : A < 2 ^ diagMaxW M)
    (hu2w : u < 2 ^ diagMaxW M) (hi2w : i < 2 ^ diagMaxW M)
    (hu16W : u / 16 + diagMaxW M + 2 < 2 ^ cfg.W)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hLLe : Nat.clog 2 R + Nat.clog 2 u ≤ diagMaxL M)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hLL1W : (Nat.clog 2 R + Nat.clog 2 u) * (Nat.clog 2 R + Nat.clog 2 u + 1) < 2 ^ diagMaxW M)
    (hrwW : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ diagMaxW M)
    (hhdrW : (4 + A) * diagMaxW M < 2 ^ diagMaxW M) (hUW : R * u < 2 ^ diagMaxW M)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (htF_rows : let n' := M / 2; let w' := diagMaxW M; let L' := Nat.clog 2 R + Nat.clog 2 u
      let nl' := Compression.bitonicLayerCount L'; let rw' := 31 + 5 * nl'
      let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = false →
      target = false)
    (htT_rows : let n' := M / 2; let w' := diagMaxW M; let k' := natRoot200 M
      let L' := Nat.clog 2 R + Nat.clog 2 u; let nl' := Compression.bitonicLayerCount L'
      let rw' := 31 + 5 * nl'; let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = true →
      target = checkJobStreamWith qOracle w' k' (fun q => if q < u / 16 then
        let row := u - u / 16 + q
        if row < u then decide (readFinBE (fun x : Fin n' => dataBits (db + x.val)) w'
          ((4 + A) * w' + ((row * (4 * L')) * rw' + 29) * w') % 2 = 1) else false else false)
        (u / 16) 0 (u / 16 + 1)) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let rowJST := (M / 2 + 1) * (diagHRowTime M + 16) +
      diagCheckJobStreamTime w k (M / 32) maxOTime
    Mk lib cfg dataBits witBits (diagHAfterComm cOffs dOffs offCheckJobStream)
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n 0 0 1 pu) vs cs ΔC0)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs) (rowJST + 770) := by
  intro n w k L nl rw hdr U simEnd rowJST
  let Ep : ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok0 prm0 out0 rd0 =>
    diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd ok0 n n prm0 out0 rd0 pu
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let Mk := Mk lib cfg dataBits witBits
  have hCM := diagH_commMem_le M maxOMem
  have hCM0 := diagH_commMem0_le M maxOMem
  have hu32 : u / 16 ≤ M / 32 :=
    le_trans (Nat.div_le_div_right hUn) (by rw [Nat.div_div_eq_div_mul])
  have hJSm2 := (diagCheckJobStream_mono (mo := maxOMem) (mt := maxOTime)
    (le_refl w) (le_refl k) hu32).2
  let ΔAl1 := ΔC0 + 45; let ΔSt := ΔAl1 + 416; let ΔAl2 := ΔSt + u / 16 + 40
  have hAllocP : Mk (dgAlloc (K := 24) 20 (.const 13)) (Mf (Ep 1 0 0 1) ΔC0)
      (fun s => ∃ prmPtr, s0.mem.length ≤ prmPtr ∧ prmPtr + 13 ≤ s.mem.length ∧
        MutFrameInv cfg (fun a => Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) (fun _ => False)
          dataBits witBits fp 24 s0 (Ep 1 prmPtr 0 1) vs cs ΔAl1 s) 14 :=
    dgAlloc_ok (K := 24) (Δ := ΔC0) (len := 13) (maxM := 32) (maxT := 14) (by decide) (by decide)
      (fun _ hmf => by
        have hs := hmf.2.2
        refine ⟨_, hmf, lt_of_le_of_lt (by decide) h64W, rfl, by
            linarith only [hs, hΔC0, hCM0, hs0Max],
          fun _ pp hf' _ hsp hpp => ?_⟩
        have heq : Function.update (Ep 1 0 0 1) 20 pp = Ep 1 pp 0 1 := diagH_upd20
        rw [heq] at hf'; exact ⟨pp, le_trans hmf.2.1.1 hsp, hpp, hf'⟩)
  have hRest : Mk (diagHAfterSt cOffs dOffs offCheckJobStream)
      (fun s => ∃ prmPtr, s0.mem.length ≤ prmPtr ∧ prmPtr + 13 ≤ s.mem.length ∧
        MutFrameInv cfg (fun a => Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)) (fun _ => False)
          dataBits witBits fp 24 s0 (Ep 1 prmPtr 0 1) vs cs ΔAl1 s)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs) (rowJST + 756) := by
    intro c3 he3 o3 ms3 b3 rm3 hc3 hr3 hl3 hp3 ⟨prmPtr, hpp0, hppL, hmfP⟩ hct3
    let MutP : ℕ → Prop := fun a => Mut a ∨ (prmPtr ≤ a ∧ a < prmPtr + 13)
    have hSt : Mk (dgStores 20 diagHPrmStores)
        (fun s => prmPtr + 13 ≤ s.mem.length ∧ MF cfg dataBits witBits MutP fp 24 s0
          (Ep 1 prmPtr 0 1) vs cs ΔAl1 s)
        (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
          prmPtr + 13 ≤ s.mem.length ∧ MF cfg dataBits witBits MutP fp 24 s0
            (Ep 1 prmPtr 0 1) vs cs ΔSt s) 195 :=
      diagH_prmStores_ok (Mut := Mut) (pu := pu) (Δ := ΔAl1) hs0Max hMinFp hfpS0
        (by dsimp only [ΔAl1]; linarith only [hΔC0, hCM0, hs0Max]) hpp0 (by omega) hw1 h2wW hW2 h64W
        hdbn hn2W hR1 hA1 hL1 hu16 hAu16 hiR hR2w hA2w hu2w hi2w h4LW
        (by rw [bitonicLayerCount_eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hLL1W)
        hrwW hhdrW hUW hFit2 hTrBits
    have hAllocOut : Mk (dgAlloc (K := 24) 21 (.bin .div (.var 8) (.const 16)))
        (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
          prmPtr + 13 ≤ s.mem.length ∧ MF cfg dataBits witBits MutP fp 24 s0
            (Ep 1 prmPtr 0 1) vs cs ΔSt s) (fun s => ∃ outPtr, prmPtr + 13 ≤ outPtr ∧
          DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
          outPtr + u / 16 ≤ s.mem.length ∧
          MutFrameInv cfg (fun a => MutP a ∨ (outPtr ≤ a ∧ a < outPtr + u / 16))
            (fun _ => False) dataBits witBits fp 24 s0 (Ep 1 prmPtr outPtr 1) vs cs ΔAl2 s) 18 :=
      dgAlloc_ok (K := 24) (Δ := ΔSt) (len := u / 16) (maxM := 40) (maxT := 18)
        (by decide) (by decide)
        (fun _ ⟨hPrm, hppL', hmf⟩ => by
          have hs := hmf.2.2
          refine ⟨_, hmf, ⟨oDv, trivial, cW (by decide), trivial⟩, rfl,
            by dsimp only [ΔSt, ΔAl1] at hs; linarith only [hs, hu32, hΔC0, hCM, hs0Max],
            fun _ op hf' hfr hop0 hopL => ?_⟩
          have heq : Function.update (Ep 1 prmPtr 0 1) 21 op = Ep 1 prmPtr op 1 := diagH_upd21
          rw [heq] at hf'
          exact ⟨op, le_trans hppL' hop0, ⟨arrOk_frameDisj hfr (fun t ht => by
            simp only [List.length_cons, List.length_nil] at ht; omega) hPrm.1, hPrm.2⟩,
            hopL, hf'⟩)
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [rowJST]; linarith only [hJSm2])
      (miniStateOk_seq hSt (miniStateOk_seq hAllocOut
        (fun {c4 he4 o4 ms4 b4 rm4 hc4 hr4 hl4 hp4} ⟨outPtr, hopP, hPm4, hol4, hmf4⟩ hct4 =>
          diagH_afterOut_ok (Mut := Mut) (pu := pu) (ΔAl2 := ΔAl2) cSpecs dSpecs hCtxMono
            hJobStream hs0Max hOrigFp hOrigFr hctxO hMinFp hfpS0 hpp0 hopP
            (by dsimp only [ΔAl2, ΔSt, ΔAl1]; linarith only [hu32, hΔC0]) hw1 h2wW hkW hdbn h64W
            hUn hu2w hu16W hL1 hLLe h4LW hsumW hFit2 hTrBits htF_rows htT_rows
            he4 hc4 hr4 hl4 hp4 ⟨hPm4, hol4, hmf4⟩ hct4)))
      he3 hc3 hr3 hl3 hp3 ⟨hppL, hmfP⟩ hct3
  intro code'
  exact mOkT (show 14 + (rowJST + 756) ≤ rowJST + 770 by linarith only [])
    (miniStateOk_seq hAllocP hRest)
private theorem diagH_commGuard_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx R A u i trBits pu ΔComm : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {commOkB target : Bool} (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hΔComm_le : ΔComm ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2463)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hW2 : 2 * diagMaxW M + 5 < cfg.W)
    (hkW : natRoot200 M + 1 < 2 ^ cfg.W) (h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (hR1 : 1 ≤ R) (hA1 : 1 ≤ A) (hUn : u ≤ M / 2) (hu16 : 16 ≤ u)
    (hAu16 : A ≤ u / 16) (hiR : i < R) (hR2w : R < 2 ^ diagMaxW M) (hA2w : A < 2 ^ diagMaxW M)
    (hu2w : u < 2 ^ diagMaxW M) (hi2w : i < 2 ^ diagMaxW M)
    (hu16W : u / 16 + diagMaxW M + 2 < 2 ^ cfg.W)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hLLe : Nat.clog 2 R + Nat.clog 2 u ≤ diagMaxL M)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hLL1W : (Nat.clog 2 R + Nat.clog 2 u) * (Nat.clog 2 R + Nat.clog 2 u + 1) < 2 ^ diagMaxW M)
    (hrwW : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ diagMaxW M)
    (hhdrW : (4 + A) * diagMaxW M < 2 ^ diagMaxW M) (hUW : R * u < 2 ^ diagMaxW M)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (htF_comm : commOkB = false → target = false)
    (htF_rows : commOkB = true →
      let n' := M / 2; let w' := diagMaxW M; let L' := Nat.clog 2 R + Nat.clog 2 u
      let nl' := Compression.bitonicLayerCount L'; let rw' := 31 + 5 * nl'
      let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = false →
      target = false)
    (htT_rows : commOkB = true →
      let n' := M / 2; let w' := diagMaxW M; let k' := natRoot200 M
      let L' := Nat.clog 2 R + Nat.clog 2 u; let nl' := Compression.bitonicLayerCount L'
      let rw' := 31 + 5 * nl'; let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = true →
      target = checkJobStreamWith qOracle w' k' (fun q => if q < u / 16 then
        let row := u - u / 16 + q
        if row < u then decide (readFinBE (fun x : Fin n' => dataBits (db + x.val)) w'
          ((4 + A) * w' + ((row * (4 * L')) * rw' + 29) * w') % 2 = 1) else false else false)
        (u / 16) 0 (u / 16 + 1)) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let okComm := if commOkB then 1 else 0
    let rowJST := (M / 2 + 1) * (diagHRowTime M + 16) +
      diagCheckJobStreamTime w k (M / 32) maxOTime
    Mk lib cfg dataBits witBits (dgGuardNz (K := 24) (.var 17)
        (diagHAfterComm cOffs dOffs offCheckJobStream))
      (MF cfg dataBits witBits Mut fp 24 s0 (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits
        U simEnd okComm n n 0 0 okComm pu) vs cs ΔComm)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs) (rowJST + 800) := by
  intro n w k L nl rw hdr U simEnd okComm rowJST
  let Env := diagHEnv M db ctx n
  let Ep : ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok0 prm0 out0 rd0 =>
    Env w k R A u i L nl rw hdr trBits U simEnd ok0 n n prm0 out0 rd0 pu
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  have hCM := diagH_commMem0_le M maxOMem
  intro code'
  by_cases hCommF : commOkB = false
  · intro he'
    exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := ΔComm)
      (T := rowJST + 800) (env := Ep okComm 0 0 okComm) (.var 17)
      (diagHAfterComm cOffs dOffs offCheckJobStream)
      hs0Max (htF_comm hCommF) (by simp [Ep, Env, diagHEnv, okComm, hCommF])
      (by dsimp only [MiniExpr.timeCost]; linarith only [])
      (by dsimp only [MiniExpr.memCost]; linarith only [hΔComm_le, hCM])
      (fun _ _ => ⟨trivial, by
        dsimp only [MiniExpr.eval, Ep, Env, diagHEnv, okComm]; simp [hCommF]⟩) he'
  have hCommT : commOkB = true := by cases h : commOkB <;> [exact absurd h hCommF; rfl]
  let ΔC0 := ΔComm + 10
  have hAfterComm : Mk lib cfg dataBits witBits (diagHAfterComm cOffs dOffs offCheckJobStream)
      (Mf (Ep 1 0 0 1) ΔC0) Post (rowJST + 770) :=
    diagH_afterComm_ok (Mut := Mut) (pu := pu) (ΔC0 := ΔC0) cSpecs dSpecs hCtxMono hJobStream
      hs0Max hOrigFp hOrigFr hctxO hMinFp hfpS0
      (by dsimp only [ΔC0]; linarith only [hΔComm_le]) hw1 h2wW hW2 hkW h64W hdbn hn2W hR1 hA1
      hUn hu16 hAu16 hiR hR2w hA2w hu2w hi2w hu16W hL1 hLLe h4LW hLL1W hrwW hhdrW hUW hsumW
      hFit2 hTrBits (htF_rows hCommT) (htT_rows hCommT)
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
    (dgGuardNz_true_ok (Pre := Mf (Ep okComm 0 0 okComm) ΔComm) (BBody := rowJST + 770)
      (maxT := rowJST + 800) (by dsimp only [MiniExpr.timeCost]; linarith only [])
      (fun _ hmf => by
        have hs := hmf.2.2
        refine ⟨hmf, trivial, by
            dsimp only [MiniExpr.memCost]; linarith only [hs, hΔComm_le, hCM, hs0Max],
          by dsimp only [MiniExpr.eval, Ep, Env, diagHEnv, okComm]; simp [hCommT],
          fun _ hmf' _ => mutFrameInv_mono_delta
            (Δ1 := ΔComm + (MiniExpr.var 17 : MiniExpr 24).memCost)
            (by dsimp only [MiniExpr.memCost, ΔC0]; linarith only [])
            (by simpa only [okComm, hCommT, ↓reduceIte] using hmf')⟩)
      hAfterComm (fun _ hp => diagHPostAll_safe hs0Max hp)
        (fun p _ hp => diagHPostAll_pc p hp))
private theorem diagH_callComm_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    {fp M db ctx R A u i trBits pAll pu ΔPad2 maxOMem : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hΔBd : ΔPad2 + diagXorCommMem (diagMaxW M) u (Nat.clog 2 R + Nat.clog 2 u)
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) + 108 ≤
      (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
        diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2463)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let y : Fin n → Bool := fun j => dataBits (db + j.val)
    let sw : Fin u → ℕ → ℕ → ℕ := fun j' sl off =>
      readFinBE y w (hdr + ((j'.val * (4 * L) + sl) * rw + off) * w)
    let okComm := if diagXorCommCheck (L := L) (rowWords := rw) (fun j' d => sw j' 0 d.val)
      (fun j' d => sw j' 1 d.val) (fun j' m d => sw j' (2 + 2 * m.val) d.val) then 1 else 0
    Mk lib cfg dataBits witBits (dgCall (K := 24) dOffs.offXorCommCheck 22
        [.var 3, .var 1, .var 13, .var 4, .var 8, .var 10, .var 12])
      (MF cfg dataBits witBits Mut fp 24 s0 (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits
        U simEnd 1 n n 0 0 pAll pu) vs cs ΔPad2)
      (MF cfg dataBits witBits Mut fp 24 s0 (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits
        U simEnd 1 n n 0 0 okComm pu) vs cs (ΔPad2 + diagXorCommMem w u L rw + 80))
      (diagXorCommTime w u L rw + 38) := by
  intro n w k L nl rw hdr U simEnd y sw okComm
  have hCM := diagH_commMem0_le M maxOMem
  let e0 := diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n 0 0 pAll pu
  let e1 := diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 1 n n 0 0 okComm pu
  intro code'
  exact dgCallPure_ok (Mut := Mut) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
    (iOut := 22) (argEs := [.var 3, .var 1, .var 13, .var 4, .var 8, .var 10, .var 12])
    (P := MF cfg dataBits witBits Mut fp 24 s0 e0 vs cs ΔPad2)
    (Q := MF cfg dataBits witBits Mut fp 24 s0 e1 vs cs (ΔPad2 + diagXorCommMem w u L rw + 80))
    dSpecs.specXorCommCheck
    (fun _ _ ⟨_, _, _, _, _, _, _, _, hr⟩ => congrArg List.length hr)
    (Δ := ΔPad2) (maxExtra := diagXorCommMem w u L rw) (maxTime := diagXorCommTime w u L rw)
    (maxΔ := diagXorCommMem w u L rw + 80) (maxT := diagXorCommTime w u L rw + 38)
    (by dsimp only [argsMemCost, MiniExpr.memCost]; linarith only [])
    (by dsimp only [argsTimeCost, MiniExpr.timeCost]; linarith only [])
    (fun s hmf => by
      have hs := hmf.2.2
      have hAm : argsMemCost ([.var 3, .var 1, .var 13, .var 4, .var 8, .var 10, .var 12] :
        List (MiniExpr 24)) = 56 := rfl
      refine ⟨e0, hmf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
        ⟨n, db, hdr, w, u, L, rw, rfl, hw1, h2wW, hdbn, hL1, h4LW, by dsimp only [rw]; omega,
          hTrBits ▸ hFit2⟩, le_rfl, le_rfl, by
            rw [hAm]
            change s.mem.length + 56 + diagXorCommMem (diagMaxW M) u (Nat.clog 2 R + Nat.clog 2 u)
              (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) + 20 ≤
              cfg.maxMem
            linarith only [hs, hΔBd, hCM, hs0Max],
        fun _ _ hf' _ ⟨_, _, _, _, _, _, _, ha, hres⟩ => ?_⟩
      cases ha; dsimp only at hres; injection hres with erv _; subst erv
      have heq : Function.update e0 22 okComm = e1 := diagH_upd22
      have hf'' : MF cfg dataBits witBits Mut fp 24 s0 (Function.update e0 22 okComm) vs cs
          (ΔPad2 + (diagXorCommMem w u L rw + 80)) _ := hf'
      rw [heq] at hf''
      exact mutFrameInv_mono_delta (show ΔPad2 + (diagXorCommMem w u L rw + 80) ≤
        ΔPad2 + diagXorCommMem w u L rw + 80 by linarith only []) hf'')
private theorem diagH_padGuard_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx R A u i trBits pAll pu ΔPad1 : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    {padOkB target : Bool} (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hΔPad1_eq : ΔPad1 = (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + 2345)
    (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W) (hW2 : 2 * diagMaxW M + 5 < cfg.W)
    (hkW : natRoot200 M + 1 < 2 ^ cfg.W) (h64W : 64 < 2 ^ cfg.W) (hdbn : db + M / 2 ≤ cfg.M)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (hR1 : 1 ≤ R) (hA1 : 1 ≤ A) (hUn : u ≤ M / 2) (hu16 : 16 ≤ u)
    (hAu16 : A ≤ u / 16) (hiR : i < R) (hR2w : R < 2 ^ diagMaxW M) (hA2w : A < 2 ^ diagMaxW M)
    (hu2w : u < 2 ^ diagMaxW M) (hi2w : i < 2 ^ diagMaxW M)
    (hu16W : u / 16 + diagMaxW M + 2 < 2 ^ cfg.W)
    (hL1 : 1 ≤ Nat.clog 2 R + Nat.clog 2 u) (hLLe : Nat.clog 2 R + Nat.clog 2 u ≤ diagMaxL M)
    (h4LW : 4 * (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ cfg.W)
    (hLL1W : (Nat.clog 2 R + Nat.clog 2 u) * (Nat.clog 2 R + Nat.clog 2 u + 1) < 2 ^ diagMaxW M)
    (hrwW : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) < 2 ^ diagMaxW M)
    (hrwMax : 31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u) ≤ diagMaxRW M)
    (hhdrW : (4 + A) * diagMaxW M < 2 ^ diagMaxW M) (hUW : R * u < 2 ^ diagMaxW M)
    (hsumW : (4 + A) * diagMaxW M + trBits < 2 ^ diagMaxW M)
    (hFit2 : (4 + A) * diagMaxW M + trBits ≤ M / 2)
    (hTrBits : trBits = 4 * (Nat.clog 2 R + Nat.clog 2 u) * u *
      (31 + 5 * Compression.bitonicLayerCount (Nat.clog 2 R + Nat.clog 2 u)) * diagMaxW M)
    (htF_pad : padOkB = false → target = false)
    (htF_comm : padOkB = true →
      (let n := M / 2; let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
       let rw := 31 + 5 * Compression.bitonicLayerCount L; let hdr := (4 + A) * w
       let y : Fin n → Bool := fun j => dataBits (db + j.val)
       let sw : Fin u → ℕ → ℕ → ℕ := fun j' sl off =>
         readFinBE y w (hdr + ((j'.val * (4 * L) + sl) * rw + off) * w)
       diagXorCommCheck (L := L) (rowWords := rw) (fun j' d => sw j' 0 d.val)
         (fun j' d => sw j' 1 d.val) (fun j' m d => sw j' (2 + 2 * m.val) d.val)) = false →
      target = false)
    (htF_rows : padOkB = true →
      (let n := M / 2; let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
       let rw := 31 + 5 * Compression.bitonicLayerCount L; let hdr := (4 + A) * w
       let y : Fin n → Bool := fun j => dataBits (db + j.val)
       let sw : Fin u → ℕ → ℕ → ℕ := fun j' sl off =>
         readFinBE y w (hdr + ((j'.val * (4 * L) + sl) * rw + off) * w)
       diagXorCommCheck (L := L) (rowWords := rw) (fun j' d => sw j' 0 d.val)
         (fun j' d => sw j' 1 d.val) (fun j' m d => sw j' (2 + 2 * m.val) d.val)) = true →
      let n' := M / 2; let w' := diagMaxW M; let L' := Nat.clog 2 R + Nat.clog 2 u
      let nl' := Compression.bitonicLayerCount L'; let rw' := 31 + 5 * nl'
      let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = false →
      target = false)
    (htT_rows : padOkB = true →
      (let n := M / 2; let w := diagMaxW M; let L := Nat.clog 2 R + Nat.clog 2 u
       let rw := 31 + 5 * Compression.bitonicLayerCount L; let hdr := (4 + A) * w
       let y : Fin n → Bool := fun j => dataBits (db + j.val)
       let sw : Fin u → ℕ → ℕ → ℕ := fun j' sl off =>
         readFinBE y w (hdr + ((j'.val * (4 * L) + sl) * rw + off) * w)
       diagXorCommCheck (L := L) (rowWords := rw) (fun j' d => sw j' 0 d.val)
         (fun j' d => sw j' 1 d.val) (fun j' m d => sw j' (2 + 2 * m.val) d.val)) = true →
      let n' := M / 2; let w' := diagMaxW M; let k' := natRoot200 M
      let L' := Nat.clog 2 R + Nat.clog 2 u; let nl' := Compression.bitonicLayerCount L'
      let rw' := 31 + 5 * nl'; let U' := R * u; let simEnd' := U' - U' / 16
      ((List.finRange u).all fun q =>
        diagRamRowBool dataBits n' db ((4 + A) * w') w' R A u i L' rw' simEnd' q.val &&
        diagLayersSortedBool dataBits n' db ((4 + A) * w') w' R u i L' nl' rw' q.val) = true →
      target = checkJobStreamWith qOracle w' k' (fun q => if q < u / 16 then
        let row := u - u / 16 + q
        if row < u then decide (readFinBE (fun x : Fin n' => dataBits (db + x.val)) w'
          ((4 + A) * w' + ((row * (4 * L')) * rw' + 29) * w') % 2 = 1) else false else false)
        (u / 16) 0 (u / 16 + 1)) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let U := R * u; let simEnd := U - U / 16
    let rowJST := (M / 2 + 1) * (diagHRowTime M + 16) +
      diagCheckJobStreamTime w k (M / 32) maxOTime
    Mk lib cfg dataBits witBits (dgGuardNz (K := 24) (.var 17)
        (diagHPadOk cOffs dOffs offCheckJobStream))
      (MF cfg dataBits witBits Mut fp 24 s0 (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits
        U simEnd (if padOkB then 1 else 0) n n 0 0 pAll pu) vs cs ΔPad1)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs)
      (diagXorCommTime w n (diagMaxL M) (diagMaxRW M) + rowJST + 1000) := by
  intro n w k L nl rw hdr U simEnd rowJST
  let Env := diagHEnv M db ctx n
  let y : Fin n → Bool := fun j => dataBits (db + j.val)
  let okPad : ℕ := if padOkB then 1 else 0; let ΔPad2 := ΔPad1 + 10
  let Ep : ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok0 prm0 out0 rd0 =>
    Env w k R A u i L nl rw hdr trBits U simEnd ok0 n n prm0 out0 rd0 pu
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let Mk := Mk lib cfg dataBits witBits
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  have hCM := diagH_commMem0_le M maxOMem
  have hPM := diagH_padMem_le M maxOMem
  have hXm1 := (diagXorComm_mono (le_refl w) hUn hLLe hrwMax).1
  have hXm2 := (diagXorComm_mono (le_refl w) hUn hLLe hrwMax).2
  intro code'
  by_cases hPadF : padOkB = false
  · intro he'
    exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := ΔPad1)
      (T := diagXorCommTime w n (diagMaxL M) (diagMaxRW M) + rowJST + 1000)
      (env := Ep okPad 0 0 pAll) (.var 17) (diagHPadOk cOffs dOffs offCheckJobStream)
      hs0Max (htF_pad hPadF) (by simp [Ep, Env, diagHEnv, okPad, hPadF])
      (by dsimp only [MiniExpr.timeCost]; linarith only [])
      (by dsimp only [MiniExpr.memCost]; linarith only [hΔPad1_eq, hPM])
      (fun _ _ => ⟨trivial, by
        dsimp only [MiniExpr.eval, Ep, Env, diagHEnv, okPad]; simp [hPadF]⟩) he'
  have hPadT : padOkB = true := by cases h : padOkB <;> [exact absurd h hPadF; rfl]
  let slotWord : Fin u → ℕ → ℕ → ℕ := fun j' slot off =>
    readFinBE y w (hdr + ((j'.val * (4 * L) + slot) * rw + off) * w)
  let commOkB : Bool := diagXorCommCheck (L := L) (rowWords := rw)
    (fun j' d => slotWord j' 0 d.val) (fun j' d => slotWord j' 1 d.val)
    (fun j' m d => slotWord j' (2 + 2 * m.val) d.val)
  let okComm := if commOkB then 1 else 0
  let ΔComm0 := ΔPad2 + diagXorCommMem w u L rw + 80; let ΔComm := ΔComm0 + 28
  have hΔComm_le : ΔComm ≤ (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 +
      diagXorCommMem (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + 2463 := by
    dsimp only [ΔComm, ΔComm0, ΔPad2, w, n] at hXm1 ⊢; linarith only [hΔPad1_eq, hXm1]
  have hCallComm : Mk (dgCall dOffs.offXorCommCheck 22
        [.var 3, .var 1, .var 13, .var 4, .var 8, .var 10, .var 12])
      (Mf (Ep 1 0 0 pAll) ΔPad2) (Mf (Ep 1 0 0 okComm) ΔComm0) (diagXorCommTime w u L rw + 38) :=
    diagH_callComm_ok (Mut := Mut) (pAll := pAll) (pu := pu) (ΔPad2 := ΔPad2) dSpecs hs0Max
      (by dsimp only [ΔComm, ΔComm0, w, L, nl, rw] at hΔComm_le; linarith only [hΔComm_le])
      hw1 h2wW hdbn hL1 h4LW hFit2 hTrBits
  have hCommGuard :
      Mk (dgGuardNz (K := 24) (.var 17) (diagHAfterComm cOffs dOffs offCheckJobStream))
      (Mf (Ep okComm 0 0 okComm) ΔComm) Post (rowJST + 800) :=
    diagH_commGuard_ok (Mut := Mut) (pu := pu) (ΔComm := ΔComm) (commOkB := commOkB) cSpecs dSpecs
      hCtxMono hJobStream hs0Max hOrigFp hOrigFr hctxO hMinFp hfpS0 hΔComm_le hw1 h2wW hW2 hkW h64W
      hdbn hn2W hR1 hA1 hUn hu16 hAu16 hiR hR2w hA2w hu2w hi2w hu16W hL1 hLLe h4LW hLL1W hrwW
      hhdrW hUW hsumW hFit2 hTrBits (htF_comm hPadT) (htF_rows hPadT) (htT_rows hPadT)
  refine miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
    (dgGuardNz_true_ok (Pre := Mf (Ep okPad 0 0 pAll) ΔPad1)
      (BBody := diagXorCommTime w u L rw + rowJST + 900)
      (maxT := diagXorCommTime w n (diagMaxL M) (diagMaxRW M) + rowJST + 1000)
      (by dsimp only [MiniExpr.timeCost]; linarith only [hXm2])
      (fun _ hmf => by
        have hs := hmf.2.2
        refine ⟨hmf, trivial, by
            dsimp only [MiniExpr.memCost]; linarith only [hs, hΔPad1_eq, hPM, hs0Max],
          by dsimp only [MiniExpr.eval, Ep, Env, diagHEnv, okPad]; simp [hPadT],
          fun _ hmf' _ => mutFrameInv_mono_delta
            (Δ1 := ΔPad1 + (MiniExpr.var 17 : MiniExpr 24).memCost)
            (by dsimp only [MiniExpr.memCost, ΔPad2]; linarith only [])
            (by simpa only [okPad, hPadT, ↓reduceIte] using hmf')⟩)
      (miniStateOk_mono (fun _ h => h) (fun _ h => h) (by linarith only [])
        (miniStateOk_seq hCallComm (miniStateOk_seq
          (dgSet_mul_ok (env := Ep 1 0 0 okComm) (env' := Ep okComm 0 0 okComm)
            (i := 17) (a := 17) (b := 22) (Δ := ΔComm0) (Δ1 := ΔComm) le_rfl
            (by dsimp only [ΔComm] at hΔComm_le; linarith only [hΔComm_le, hCM, hs0Max])
            (by change 1 * okComm < 2 ^ cfg.W; dsimp only [okComm]; rw [Nat.one_mul]
                exact cW_le1 (ite01_le1 _))
            (by change Function.update (Ep 1 0 0 okComm) 17 (1 * okComm) = Ep okComm 0 0 okComm
                rw [Nat.one_mul]; exact diagH_upd17))
          hCommGuard)))
      (fun _ hp => diagHPostAll_safe hs0Max hp)
      (fun p _ hp => diagHPostAll_pc p hp))
private theorem diagH_fitGuard_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx pAll pu ΔP0 : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hdbn : db + M / 2 ≤ cfg.M) (hW2 : 2 * diagMaxW M + 5 < cfg.W)
    (hn64 : 64 ≤ M / 2) (hw1 : 1 ≤ diagMaxW M) (h2wW : 2 ^ diagMaxW M < 2 ^ cfg.W)
    (hn2W : M / 2 + 2 < 2 ^ cfg.W) (hkW : natRoot200 M + 1 < 2 ^ cfg.W) (h64W : 64 < 2 ^ cfg.W)
    (h4w : 4 * diagMaxW M ≤ M / 2)
    (hΔP0_eq : ΔP0 = (M + 1) * 14000 + 4 * diagMaxW M * 140 + 2221) :
    let n := M / 2; let w := diagMaxW M; let k := natRoot200 M
    let y : Fin n → Bool := fun j => dataBits (db + j.val)
    let R := readFinBE y w 0; let A := readFinBE y w w
    let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let trBits := 4 * L * u * rw * w
    let U := R * u; let simEnd := U - U / 16
    isPow2Bool R = true → isPow2Bool A = true → isPow2Bool u = true →
    R ≤ n → A ≤ n → u ≤ n → 16 ≤ u → A ≤ u / 16 → i < R →
    1 ≤ R → 1 ≤ A → 1 ≤ L → L ≤ diagMaxL M → 4 * L < 2 ^ cfg.W →
    L * (L + 1) < 2 ^ w → rw < 2 ^ w → rw ≤ diagMaxRW M → hdr < 2 ^ w →
    4 * L * u < 2 ^ w → rw * w < 2 ^ w → trBits < 2 ^ w → hdr + trBits < 2 ^ w →
    U < 2 ^ w → u / 16 + w + 2 < 2 ^ cfg.W →
    Mk lib cfg dataBits witBits
      (dgGuardNz (K := 24) (.bin .mul (.bin .lt (.const 0) (.var 10))
        (.bin .lt (.bin .add (.var 13) (.var 14)) (.bin .add (.var 3) (.const 1))))
        (diagHFit cOffs dOffs offCheckJobStream))
      (MF cfg dataBits witBits Mut fp 24 s0
        (diagHEnv M db ctx n w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 0 pAll pu) vs cs ΔP0)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem (diagHWithOracle qOracle M y) s0 vs cs)
      (diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1250) := by
  intro n w k y R A u i L nl rw hdr trBits U simEnd
    hRp hAp hUp hRn hAn hUn hu16 hAu16 hiR hR1 hA1 hL1 hLLe h4LW hLL1W hrwW hrwMax hhdrW
    h4LuW hrwwW htrW hsumW hUW hu16W
  let Env := diagHEnv M db ctx n
  let target := diagHWithOracle qOracle M y
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let Mk := Mk lib cfg dataBits witBits
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  have hR2w : R < 2 ^ w := readFinBE_lt_two_pow y w 0
  have hA2w : A < 2 ^ w := readFinBE_lt_two_pow y w w
  have hu2w : u < 2 ^ w := readFinBE_lt_two_pow y w (2 * w)
  let Ep : ℕ → ℕ → ℕ → ℕ → Fin 24 → ℕ := fun ok0 prm0 out0 rd0 =>
    Env w k R A u i L nl rw hdr trBits U simEnd ok0 n n prm0 out0 rd0 pu
  let EpL := Env w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 0 pAll pu
  have hi2w : i < 2 ^ w := readFinBE_lt_two_pow y w (3 * w)
  let ΔP1 := ΔP0 + 48
  have hΔP1_eq : ΔP1 = (M + 1) * 14000 + 4 * diagMaxW M * 140 + 2269 := by
    dsimp only [ΔP1]; linarith only [hΔP0_eq]
  have hΔP0_le : (M + 1) * 14000 + 4 * diagMaxW M * 140 + 2221 + 120 ≤ diagHBodyMem M maxOMem := by
    dsimp only [diagHBodyMem]; omega
  let fitCondE : MiniExpr 24 := .bin .mul (.bin .lt (.const 0) (.var 10))
    (.bin .lt (.bin .add (.var 13) (.var 14)) (.bin .add (.var 3) (.const 1)))
  have hFitCond : ∀ s : MiniState, fitCondE.safe cfg witBits s.mem EpL :=
    fun _ => diagH_fitCond_safe (lt_trans hsumW h2wW) (lt_trans (Nat.lt_succ_self (n + 1)) hn2W)
  have hPrmT : (isPow2Bool R && isPow2Bool A && isPow2Bool u &&
      decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)) = true := by
    simp only [hRp, hAp, hUp, hRn, hAn, hUn, hu16, hAu16, hiR,
      and_self, decide_true, Bool.and_self]
  intro code'
  by_cases hFitN : ¬ hdr + trBits ≤ n
  · have htF : target = false := diagHWithOracle_nofit hn64 h4w hPrmT hFitN
    intro he'
    exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := ΔP0)
      (T := diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1250) (env := EpL)
      fitCondE (diagHFit cOffs dOffs offCheckJobStream) hs0Max htF rfl
      (by dsimp only [diagHBodyTime, fitCondE, MiniExpr.timeCost, w]; omega)
      (by have hmc : fitCondE.memCost ≤ 46 := by decide
          rw [hΔP0_eq]
          linarith only [hmc, hΔP0_le])
      (fun s _ => ⟨hFitCond s, by
        dsimp only [fitCondE]; rw [diagH_fitCond_eval (env := EpL)]
        rw [show EpL 13 = hdr from rfl, show EpL 14 = trBits from rfl, show EpL 3 = n from rfl,
          if_neg (by omega : ¬ hdr + trBits < n + 1), Nat.mul_zero]⟩) he'
  have hFit2 : hdr + trBits ≤ n := by omega
  have htEq := diagHWithOracle_fit_eq (qOracle := qOracle) (db := db) (dataBits := dataBits)
    hn64 h4w hPrmT ⟨hL1, hFit2⟩
  let ΔPad1 := ΔP1 + 58 + (M / 2) * 100 + 18
  have hΔPad1_eq : ΔPad1 = (M + 1) * 14000 + 4 * diagMaxW M * 140 + (M / 2) * 100 + 2345 := by
    dsimp only [ΔPad1]; rw [hΔP1_eq]; omega
  let padOkB : Bool :=
    (List.finRange n).all fun idx => if hdr + trBits ≤ idx.val then !y idx else true
  let okPad : ℕ := if padOkB then 1 else 0; let ΔPad2 := ΔPad1 + 10
  have hPadL : Mk (dgSeqs [dgSets (K := 24)
          [(17, .const 1), (18, .bin .add (.var 13) (.var 14)), (19, .var 3)],
        dgProdLoopCode (K := 24) 17 18 19
          (.bin .eq (.load (.bin .add (.var 1) (.var 18))) (.const 0))])
      (Mf EpL ΔP1) (Mf (Ep okPad 0 0 pAll) ΔPad1) ((M / 2 + 1) * 50 + 30) :=
    diagH_padLoop_ok (lib := lib) (Mut := Mut) (fp := fp) (ctx := ctx) (k := k) (R := R) (i := i)
      (trBits := trBits) (pr := 0) (prm := pAll) (pu := pu) (ΔP1 := ΔP1) (vs := vs) (cs := cs)
      hMinFp hs0Max hdbn h64W h2wW hsumW hFit2 (by rw [hΔP1_eq])
  let rowJST := (M / 2 + 1) * (diagHRowTime M + 16) +
    diagCheckJobStreamTime (diagMaxW M) (natRoot200 M) (M / 32) maxOTime
  suffices hPadGuard :
      Mk (dgGuardNz (K := 24) (.var 17) (diagHPadOk cOffs dOffs offCheckJobStream))
      (Mf (Ep okPad 0 0 pAll) ΔPad1) Post
      (diagXorCommTime (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + rowJST + 1000) by
    have hFitOk : Mk (diagHFit cOffs dOffs offCheckJobStream) (Mf EpL ΔP1) Post
        ((M / 2 + 1) * 50 + diagXorCommTime (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) +
          rowJST + 1050) :=
      mOkT (by linarith only []) (dgSeq2_seq hPadL hPadGuard)
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
      (dgGuardNz_true_ok (Pre := Mf EpL ΔP0) (BBody := (M / 2 + 1) * 50 +
          diagXorCommTime (diagMaxW M) (M / 2) (diagMaxL M) (diagMaxRW M) + rowJST + 1050)
          (maxT := diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1250)
          (by have htc : fitCondE.timeCost ≤ 30 := by decide
              dsimp only [fitCondE] at htc
              have hT := diagH_fitTime_le M maxOTime
              dsimp only [rowJST, w]; linarith only [htc, hT])
        (fun s hmf => by
          have hs := hmf.2.2; rw [hΔP0_eq] at hs
          have hmc : fitCondE.memCost ≤ 46 := by decide
          dsimp only [fitCondE] at hmc
          refine ⟨hmf, hFitCond s, by linarith only [hs, hmc, hΔP0_le, hs0Max], ?_,
            fun _ hmf' _ => mutFrameInv_mono_delta (by dsimp only [ΔP1]; linarith only [hmc]) hmf'⟩
          rw [diagH_fitCond_eval (env := EpL), show EpL 10 = L from rfl,
            show EpL 13 = hdr from rfl, show EpL 14 = trBits from rfl, show EpL 3 = n from rfl,
            if_pos (by omega : 0 < L), if_pos (by omega : hdr + trBits < n + 1)]; decide)
        hFitOk (fun _ hp => diagHPostAll_safe hs0Max hp)
        (fun p _ hp => diagHPostAll_pc p hp))
  exact diagH_padGuard_ok (Mut := Mut) (pAll := pAll) (pu := pu) (ΔPad1 := ΔPad1)
    (padOkB := padOkB) cSpecs dSpecs hCtxMono hJobStream hs0Max hOrigFp hOrigFr hctxO hMinFp
    hfpS0 hΔPad1_eq hw1 h2wW hW2 hkW h64W hdbn hn2W hR1 hA1 hUn hu16 hAu16 hiR hR2w hA2w hu2w
    hi2w hu16W hL1 hLLe h4LW hLL1W hrwW hrwMax hhdrW hUW hsumW hFit2 rfl
    (fun h => htEq.trans (bool_and4_f1 h)) (fun _ h => htEq.trans (bool_and4_f2 h))
    (fun _ _ h => htEq.trans (bool_and4_f3 h)) (fun hp hc h => htEq.trans (bool_and4_t hp hc h))
private theorem diagH_ge64_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime))
    {fp M db ctx : ℕ} {s0 orig : MiniState} {vs cs : List ℕ}
    (hOrigFp : orig.mem.length + 2 = fp) (hOrigFr : MemFrame cfg.M (fun _ => False) orig s0)
    (hctxO : CtxOk orig.mem ctx) (hMinFp : cfg.minAddr ≤ fp) (hfpS0 : fp + 24 ≤ s0.mem.length)
    (hs0Max : s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem)
    (hdbn : db + M / 2 ≤ cfg.M) (h200 : 2 ^ 200 * (M + 1) < 2 ^ cfg.W)
    (hW2 : 2 * diagMaxW M + 5 < cfg.W) (hWp2 : 2 ^ (diagMaxW M + 2) < 2 ^ cfg.W)
    (hn64 : 64 ≤ M / 2) : let n := M / 2; let Env := diagHEnv M db ctx n
    let target := diagHWithOracle qOracle M (fun j : Fin n => dataBits (db + j.val))
    Mk lib cfg dataBits witBits (diagHGe64 cOffs dOffs offCheckJobStream)
      (MF cfg dataBits witBits Mut fp 24 s0 (Env 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) vs cs 46)
      (DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs)
      (diagHBodyTime M maxOTime - 40) := by
  intro n Env target; let y : Fin n → Bool := fun j => dataBits (db + j.val)
  obtain ⟨_, hw1, _, h2wW, h4wW, hn2W, hkW, h64W⟩ := diagH_pre_bounds hn64 h200 hW2 hWp2
  let w := diagMaxW M; let k := natRoot200 M
  have hwW : w < 2 ^ cfg.W := lt_trans (Nat.lt_two_pow_self) h2wW
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let Mk := Mk lib cfg dataBits witBits
  let Post := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  let E0 := Env 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  let Ew := Env w 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  let Ewk := Env w k 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  have hSet4 : Mk (dgSet (K := 24) 4
        (.bin .mul (.const 64) (.clog2 (.bin .add (.var 3) (.const 2)))))
      (Mf E0 46) (Mf Ew 74) 14 :=
    miniStateOk_mono (fun _ h => ⟨h, trivial⟩) (fun _ ⟨hf, _⟩ => hf) le_rfl
      (dgSet_mut_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs) (i := 4)
        (e := .bin .mul (.const 64) (.clog2 (.bin .add (.var 3) (.const 2)))) (env := E0)
        (env' := Ew) (Δ := 46) (Δ' := 28) (maxT := 14) (P := fun _ => True) (Q := fun _ => True)
        (by decide) (by decide)
        (by dsimp only [MiniExpr.memCost, diagHBodyMem] at hs0Max ⊢; omega)
        (fun _ _ _ => ⟨⟨oMl, h64W,
              ⟨oAd, trivial, cW (by decide), by change n + 2 < 2 ^ cfg.W; exact hn2W⟩,
            by change 64 * Nat.clog 2 (n + 2) < 2 ^ cfg.W; exact hwW⟩,
          by funext x; fin_cases x <;> rfl, fun _ _ => trivial⟩))
  let ΔK := (M + 1) * 14000 + 225
  have hCallK : Mk (dgCall (K := 24) cOffs.offNatRoot200 5 [.var 0]) (Mf Ew 74) (Mf Ewk ΔK)
      ((M + 2) * 7100 + 50) :=
    dgCallPure_ok cSpecs.specNatRoot200 (by rintro _ _ ⟨_, _, rfl⟩; rfl) (Δ := 74)
      (maxExtra := 23 + ((M + 1) * 14000 + 100)) (maxTime := 8 + (28 + (M + 2) * 7100))
      (maxΔ := (M + 1) * 14000 + 151) (maxT := (M + 2) * 7100 + 50)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (fun s hmf => by
        have := hmf.2.2; dsimp only [diagHBodyMem] at hs0Max
        have ham : argsMemCost ([.var 0] : List (MiniExpr 24)) = 8 := rfl
        have hargs : evalArgs cfg witBits s.mem Ew [.var 0] = [M] := rfl
        refine ⟨Ew, hmf, ⟨trivial, trivial⟩, ⟨M, rfl, h200⟩,
          by rw [hargs]; exact le_rfl,
          by rw [hargs]; exact le_rfl,
          by rw [hargs, ham]
             change s.mem.length + 8 + (5 + 4 + 14 * 1 + ((M + 1) * 14000 + 100)) + 20 ≤ cfg.maxMem
             have h0 : 74 + 8 + (5 + 4 + 14 * 1 + ((M + 1) * 14000 + 100)) + 20 ≤
                 diagHBodyMem M maxOMem := by dsimp only [diagHBodyMem]; omega
             dsimp only [diagHBodyMem] at h0; linarith only [this, h0, hs0Max],
          fun _ _ hf' _ hPost => ?_⟩
        rcases hPost with ⟨_, hM', hres⟩
        cases hM'; injection hres with ek _; subst ek
        have heq : Function.update Ew 5 k = Ewk := by funext x; fin_cases x <;> rfl
        dsimp only [MiniExpr.eval, Ew, Env, diagHEnv] at hf'
        rw [heq] at hf'
        exact mutFrameInv_mono_delta (le_of_eq (by dsimp only [ΔK]; ring)) hf')
  let Δ4w := ΔK + 26; let R := readFinBE y w 0; let A := readFinBE y w w
  let u := readFinBE y w (2 * w); let i := readFinBE y w (3 * w)
  have hW4Guard : Mk (dgGuardNz (K := 24) (.bin .lt (.bin .mul (.const 4) (.var 4))
        (.bin .add (.var 3) (.const 1))) (diagHW4Le cOffs dOffs offCheckJobStream))
      (Mf Ewk ΔK) Post (diagHBodyTime M maxOTime - (M + 2) * 7100 - 120) := by
    by_cases h4wN : ¬ 4 * w ≤ n
    · have htF : target = false := by
        dsimp only [target, diagHWithOracle]
        dsimp only [w, diagMaxW, n] at h4wN hn64
        rw [if_neg (by omega : ¬ M / 2 < 64), if_neg h4wN]
      intro he'
      exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := ΔK)
        (T := diagHBodyTime M maxOTime - (M + 2) * 7100 - 120) (env := Ewk)
        (.bin .lt (.bin .mul (.const 4) (.var 4)) (.bin .add (.var 3) (.const 1)))
        (diagHW4Le cOffs dOffs offCheckJobStream) hs0Max htF rfl
        (by dsimp only [diagHBodyTime, MiniExpr.timeCost]; omega)
        (by dsimp only [diagHBodyMem, MiniExpr.memCost, ΔK]; omega) (fun _ _ =>
          ⟨⟨oLt, ⟨oMl, cW (by decide), trivial, by change 4 * w < 2 ^ cfg.W; exact h4wW⟩,
            ⟨oAd, trivial, cW (by decide), lt_trans (by omega : n + 1 < n + 2) hn2W⟩, trivial⟩,
           (if_neg (by omega : ¬ 4 * w < n + 1) : miniBinEval .lt (4 * w) (n + 1) = 0)⟩) he'
    have h4w : 4 * w ≤ n := (by omega)
    let pR := if isPow2Bool R then 1 else 0; let pA := if isPow2Bool A then 1 else 0
    let pu := if isPow2Bool u then 1 else 0
    let pRng := if R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R then 1 else 0
    let pAll := pR * pA * pu * pRng; let EhP := Env w k R A u i 0 0 0 0 0 0 0 0 0 0 0 0 pAll pu
    let ΔPow := Δ4w + 4 * w * 140 + 1700
    have hΔPow_eq : ΔPow = (M + 1) * 14000 + 4 * diagMaxW M * 140 + 1951 := by
      dsimp only [ΔPow, Δ4w, ΔK, w]; omega
    have hΔPow_600 : ΔPow + 600 ≤ diagHBodyMem M maxOMem := by
      rw [hΔPow_eq]
      clear cSpecs dSpecs hCtxMono hJobStream hOrigFp hOrigFr hctxO hMinFp hfpS0 hs0Max hdbn h200
      clear hW2 hWp2 hn64 hw1 h2wW h4wW hn2W hkW h64W hwW hSet4 hCallK h4wN h4w
      clear hΔPow_eq
      dsimp only [diagHBodyMem]; omega
    let ΔPrmG := ΔPow + 10
    have hHdrPow : Mk (dgSeqs [
          dgCall (K := 24) cOffs.offReadBEData 6 [.var 4, .const 0, .var 1, .var 3],
          dgCall (K := 24) cOffs.offReadBEData 7 [.var 4, .var 4, .var 1, .var 3],
          dgCall (K := 24) cOffs.offReadBEData 8
            [.var 4, .bin .mul (.const 2) (.var 4), .var 1, .var 3],
          dgCall (K := 24) cOffs.offReadBEData 9
            [.var 4, .bin .mul (.const 3) (.var 4), .var 1, .var 3],
          dgCall (K := 24) cOffs.offIsPow2 22 [.var 6],
          dgCall (K := 24) cOffs.offIsPow2 23 [.var 7],
          dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
          dgCall (K := 24) cOffs.offIsPow2 23 [.var 8],
          dgSet (K := 24) 22 (.bin .mul (.var 22) (.var 23)),
          dgSet (K := 24) 22 (.bin .mul (.var 22) diagHCondRange)])
        (Mf Ewk Δ4w) (Mf EhP ΔPow) (4 * (w * 80) + 900) :=
      diagH_hdrPow_ok (Mut := Mut) (fp := fp) (ctx := ctx) (k := k) (vs := vs) (cs := cs)
        cSpecs hs0Max h2wW hWp2 hn2W h64W hdbn h4w
    suffices hPrmGuard :
        Mk (dgGuardNz (K := 24) (.var 22) (diagHPrmOk cOffs dOffs offCheckJobStream))
        (Mf EhP ΔPow) Post
        (diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1050) by
      have hPrmSingle : Mk (dgSeqs [dgGuardNz (K := 24) (.var 22)
            (diagHPrmOk cOffs dOffs offCheckJobStream)]) (Mf EhP ΔPow) Post
          (diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1050) := hPrmGuard
      have hW4Body : Mk (diagHW4Le cOffs dOffs offCheckJobStream) (Mf Ewk Δ4w) Post
          (diagHBodyTime M maxOTime - (M + 2) * 7100 - 150) :=
        mOkT (show (4 * (w * 80) + 900) +
              (diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1050) ≤
            diagHBodyTime M maxOTime - (M + 2) * 7100 - 150 by
          dsimp only [diagHBodyTime, diagMaxW, w]; omega)
          (dgSeqs_seq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hHdrPow hPrmSingle)
      intro he'
      exact dgGuardNz_true_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs)
        (e := .bin .lt (.bin .mul (.const 4) (.var 4)) (.bin .add (.var 3) (.const 1)))
        (b := diagHW4Le cOffs dOffs offCheckJobStream) (env := Ewk) (Δ := ΔK)
        (Pre := Mf Ewk ΔK) (BodyPre := Mf Ewk Δ4w) (Post := Post)
        (BBody := diagHBodyTime M maxOTime - (M + 2) * 7100 - 150)
        (maxT := diagHBodyTime M maxOTime - (M + 2) * 7100 - 120)
        (by have htc : (MiniExpr.bin .lt (.bin .mul (.const 4) (.var 4))
              (.bin .add (.var 3) (.const 1)) : MiniExpr 24).timeCost ≤ 28 := by decide
            dsimp only [diagHBodyTime, diagMaxW, w]; omega)
        (fun _ hmf => by
          have hs := hmf.2.2
          have hmc : (MiniExpr.bin .lt (.bin .mul (.const 4) (.var 4))
            (.bin .add (.var 3) (.const 1)) : MiniExpr 24).memCost ≤ 26 := by decide
          refine ⟨hmf, ⟨oLt, ⟨oMl, cW (by decide), trivial,
              by change 4 * w < 2 ^ cfg.W; exact h4wW⟩,
            ⟨oAd, trivial, cW (by decide), lt_trans (by omega : n + 1 < n + 2) hn2W⟩, trivial⟩,
            by have h0 : ΔK + 38 ≤ diagHBodyMem M maxOMem := by
                 dsimp only [ΔK, diagHBodyMem]; omega
               linarith only [hs, hmc, h0, hs0Max], ?_,
            fun _ hmf' _ => mutFrameInv_mono_delta (by dsimp only [Δ4w]; linarith) hmf'⟩
          dsimp only [MiniExpr.eval, miniBinEval, Ewk, Env, diagHEnv]
          exact (if_pos (by omega : 4 * w < n + 1)).trans_ne one_ne_zero)
        hW4Body (fun _ hp => diagHPostAll_safe hs0Max hp) (fun p _ hp => diagHPostAll_pc p hp)
        he'
    let prmOkB : Bool := isPow2Bool R && isPow2Bool A && isPow2Bool u &&
      decide (R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R)
    have hPrmEq : (pAll = 0) ↔ prmOkB = false := by
      dsimp only [pAll, pR, pA, pu, pRng, prmOkB]
      cases isPow2Bool R <;> cases isPow2Bool A <;> cases isPow2Bool u <;>
        by_cases h4 : R ≤ n ∧ A ≤ n ∧ u ≤ n ∧ 16 ≤ u ∧ A ≤ u / 16 ∧ i < R <;> simp [h4]
    intro code'
    by_cases hPBF : prmOkB = false
    · have htF : target = false := by
        dsimp only [target, diagHWithOracle]
        rw [if_neg (by omega : ¬ M / 2 < 64), if_pos (by exact h4w)]
        exact if_neg (by change ¬ (prmOkB = true); rw [hPBF]; decide)
      intro he'
      exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := ΔPow)
        (T := diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1050) (env := EhP)
        (.var 22) (diagHPrmOk cOffs dOffs offCheckJobStream) hs0Max htF rfl
        (by dsimp only [diagHBodyTime, MiniExpr.timeCost, w]; omega)
        (by dsimp only [MiniExpr.memCost]; linarith only [hΔPow_600])
        (fun _ _ => ⟨trivial, by
          dsimp only [MiniExpr.eval, EhP, Env, diagHEnv]; exact hPrmEq.mpr hPBF⟩) he'
    have hPB : prmOkB = true := by cases h : prmOkB <;> [exact absurd h hPBF; rfl]
    have hAnd := hPB; simp only [prmOkB, Bool.and_eq_true, decide_eq_true_eq] at hAnd
    rcases hAnd with ⟨⟨⟨hRp, hAp⟩, hUp⟩, hRn, hAn, hUn, hu16, hAu16, hiR⟩
    obtain ⟨hR1, hA1, hL1, hLLe, h4LW, hLL1W, hrwW, hrwMax, hhdrW, h4LuW, hrwwW, htrW, hsumW,
        hUW, hu16W⟩ := diagH_prm_bounds hn64 hWp2 hRp hAp hUp hRn hAn hUn hu16
    let L := Nat.clog 2 R + Nat.clog 2 u; let nl := Compression.bitonicLayerCount L
    let rw := 31 + 5 * nl; let hdr := (4 + A) * w; let trBits := 4 * L * u * rw * w
    let U := R * u; let simEnd := U - U / 16; let ΔP0 := ΔPrmG + 260
    let EpL := Env w k R A u i L nl rw hdr trBits U simEnd 0 0 0 0 0 pAll pu
    have hSetPrms : Mk (dgSets diagHPrmSteps) (Mf EhP ΔPrmG) (Mf EpL ΔP0) 150 :=
      diagH_setPrms_ok (Mut := Mut) (fp := fp) (ctx := ctx) (k := k) (pAll := pAll) (pu := pu)
        (ΔPrmG := ΔPrmG) (vs := vs) (cs := cs)
        (by dsimp only [ΔPrmG]; linarith only [hΔPow_600, hs0Max])
        hw1 h2wW hL1 h4LW hLL1W hrwW hhdrW h4LuW hrwwW htrW hUW
    let fitCondE : MiniExpr 24 := .bin .mul (.bin .lt (.const 0) (.var 10))
      (.bin .lt (.bin .add (.var 13) (.var 14)) (.bin .add (.var 3) (.const 1)))
    have hΔP0_eq : ΔP0 = (M + 1) * 14000 + 4 * diagMaxW M * 140 + 2221 := by
      dsimp only [ΔP0, ΔPrmG]; linarith only [hΔPow_eq]
    suffices hFitGuard :
        Mk (dgGuardNz (K := 24) fitCondE (diagHFit cOffs dOffs offCheckJobStream))
        (Mf EpL ΔP0) Post (diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1250) by
      intro he'
      exact dgGuardNz_true_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs)
        (e := .var 22) (b := diagHPrmOk cOffs dOffs offCheckJobStream) (env := EhP) (Δ := ΔPow)
        (Pre := Mf EhP ΔPow) (BodyPre := Mf EhP ΔPrmG) (Post := Post)
        (BBody := diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1100)
        (maxT := diagHBodyTime M maxOTime - (M + 2) * 7100 - 4 * (w * 80) - 1050)
        (by dsimp only [MiniExpr.timeCost, diagHBodyTime, diagMaxW, w]; omega)
        (fun _ hmf => by
          have hs := hmf.2.2
          have hmc : (MiniExpr.var 22 : MiniExpr 24).memCost ≤ 10 := by decide
          refine ⟨hmf, trivial,
            by linarith only [hs, hmc, hΔPow_600, hs0Max], ?_,
            fun _ hmf' _ => mutFrameInv_mono_delta (by dsimp only [ΔPrmG]; linarith) hmf'⟩
          dsimp only [MiniExpr.eval, EhP, Env, diagHEnv]
          intro hz; exact absurd (hPrmEq.mp hz) (by simp [hPB]))
        (mOkT (by dsimp only [diagHBodyTime, diagMaxW, w]; omega)
          (miniStateOk_seq hSetPrms hFitGuard))
        (fun _ hp => diagHPostAll_safe hs0Max hp) (fun p _ hp => diagHPostAll_pc p hp) he'
    intro code'
    exact diagH_fitGuard_ok cSpecs dSpecs hCtxMono hJobStream hOrigFp hOrigFr hctxO hMinFp hfpS0
      hs0Max hdbn hW2 hn64 hw1 h2wW hn2W hkW h64W h4w hΔP0_eq hRp hAp hUp hRn hAn hUn hu16 hAu16
      hiR hR1 hA1 hL1 hLLe h4LW hLL1W hrwW hrwMax hhdrW h4LuW hrwwW htrW hsumW hUW hu16W
  have hTail : Mk (seqMini (dgCall (K := 24) cOffs.offNatRoot200 5 [.var 0])
        (dgGuardNz (K := 24) (.bin .lt (.bin .mul (.const 4) (.var 4))
          (.bin .add (.var 3) (.const 1))) (diagHW4Le cOffs dOffs offCheckJobStream)))
      (Mf Ew 74) Post (((M + 2) * 7100 + 50) + (diagHBodyTime M maxOTime - (M + 2) * 7100 - 120)) :=
    miniStateOk_seq hCallK hW4Guard
  have hAll : Mk (diagHGe64 cOffs dOffs offCheckJobStream) (Mf E0 46) Post
      (14 + (((M + 2) * 7100 + 50) + (diagHBodyTime M maxOTime - (M + 2) * 7100 - 120))) :=
    miniStateOk_seq hSet4 hTail
  intro code'
  exact mOkT (show 14 + (((M + 2) * 7100 + 50) +
      (diagHBodyTime M maxOTime - (M + 2) * 7100 - 120)) ≤ diagHBodyTime M maxOTime - 40 by
    dsimp only [diagHBodyTime]; omega) hAll
theorem diagHWithOracle_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime)) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagHWithOracleCode cOffs dOffs offCheckJobStream) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagHPre cfg CtxOk s.mem args ∧
          s.mem.length + diagHMem (args.getD 0 0) maxOMem + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagHMem (args.getD 0 0) maxOMem ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagHPost qOracle dataBits args res)
        (fun _ => diagHTime (args.getD 0 0) maxOTime) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagHPre cfg CtxOk m0 a)
    (PostMem := fun _ a _ res => DiagHPost qOracle dataBits a res)
    (fun _ a ⟨_, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun m0 _ _ hfr ⟨M, db, ctx, ha, hdb, h200, hW2, hWp2, hctx⟩ => ⟨M, db, ctx, ha, hdb, h200,
      hW2, hWp2, hCtxMono m0.mem _ ctx hctx hfr.1 (fun a ha' hne => hfr.2 a ha' (fun h => h) hne)⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun a => diagHBodyMem (a.getD 0 0) maxOMem)
    (fun a => diagHBodyTime (a.getD 0 0) maxOTime) ?_
  intro Mut args vs cs fp s0 _ hfpMin hfpLen hMutB code hext off ms0 b rem hc hrel hlen hpc
    hAll hcont
  rcases hAll with ⟨hsEq, hf0, ⟨orig, hOrigFp, hOrigFr, hPreO⟩, hCur, hs0Max⟩
  rcases hCur with ⟨M, db, ctx, hArgs, hdbn, h200, hW2, hWp2, _⟩
  rcases hPreO with ⟨_, _, _, haO, _, _, _, _, hctxO⟩; subst ms0; subst hArgs; cases haO
  change s0.mem.length + diagHBodyMem M maxOMem ≤ cfg.maxMem at hs0Max
  change ∀ ms', _ → _ → MiniHaltsWith cfg.W cfg.maxMem cfg.M cfg.wLen code ms' b rem at hcont
  dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hcont ⊢
  let n := M / 2; let Env := diagHEnv M db ctx n
  let y : Fin n → Bool := fun j => dataBits (db + j.val)
  let target : Bool := diagHWithOracle qOracle M y
  let PostAll := DiagHPostAll cfg Mut dataBits witBits fp M maxOMem target s0 vs cs
  let Mf := fun env Δ => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ
  let E0 := Env 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  have hInit : MiniStateOk lib (dgSets [(17, .const 0), (3, .bin .div (.var 0) (.const 2))]) cfg
      dataBits witBits (Mf (fun idx : Fin 24 => [M, db, ctx].getD idx.1 0) 0) (Mf E0 34) 17 :=
    dgSetsPure_ok [(17, .const 0), (3, .bin .div (.var 0) (.const 2))]
      (by dsimp only [dgSetsMem, MiniExpr.memCost]; omega)
      (by dsimp only [dgSetsTime, MiniExpr.timeCost]; omega)
      (by dsimp only [diagHBodyMem] at hs0Max; dsimp only [dgSetsMem, MiniExpr.memCost]; omega)
      (fun _ _ => ⟨⟨cW (by decide), ⟨oDv, trivial, cW (by decide), trivial⟩, trivial⟩,
        by funext x; fin_cases x <;> rfl⟩)
  have h63W : 63 < 2 ^ cfg.W := lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hOuter : Mk lib cfg dataBits witBits (dgGuardNz (K := 24) (.bin .lt (.const 63) (.var 3))
        (diagHGe64 cOffs dOffs offCheckJobStream)) (Mf E0 34) PostAll
      (diagHBodyTime M maxOTime - 25) := by
    by_cases hn64 : 64 ≤ n
    · intro he'
      exact dgGuardNz_true_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (ms0 := s0) (vs := vs) (cs := cs)
        (e := .bin .lt (.const 63) (.var 3)) (b := diagHGe64 cOffs dOffs offCheckJobStream)
        (env := E0) (Δ := 34) (BBody := diagHBodyTime M maxOTime - 40)
        (maxT := diagHBodyTime M maxOTime - 25) (Pre := Mf E0 34) (BodyPre := Mf E0 46)
        (Post := PostAll)
        (by dsimp only [diagHBodyTime, MiniExpr.timeCost]; omega)
        (fun _ hmf => by
          have := hmf.2.2; dsimp only [diagHBodyMem] at hs0Max
          refine ⟨hmf, ⟨oLt, h63W, trivial, trivial⟩,
            by dsimp only [MiniExpr.memCost]; omega, ?_,
            fun _ hmf' _ => mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega) hmf'⟩
          exact (if_pos (by dsimp only [n] at hn64; omega) :
            miniBinEval .lt 63 n = 1).trans_ne one_ne_zero)
        (diagH_ge64_ok cSpecs dSpecs hCtxMono hJobStream hOrigFp hOrigFr hctxO hfpMin hfpLen
          hs0Max hdbn h200 hW2 hWp2 hn64)
        (fun _ hp => diagHPostAll_safe hs0Max hp) (fun p _ hp => diagHPostAll_pc p hp) he'
    · have htF : target = false := by
        dsimp only [target, diagHWithOracle]; rw [if_pos (by dsimp only [n] at hn64; omega)]
      intro he'
      exact diagH_guardFalse (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (M := M) (maxOMem := maxOMem) (Δ := 34)
        (T := diagHBodyTime M maxOTime - 25) (env := E0)
        (.bin .lt (.const 63) (.var 3)) (diagHGe64 cOffs dOffs offCheckJobStream) hs0Max htF rfl
        (by dsimp only [diagHBodyTime, MiniExpr.timeCost]; omega)
        (by dsimp only [diagHBodyMem, MiniExpr.memCost]; omega) (fun _ _ =>
          ⟨⟨oLt, h63W, trivial, trivial⟩,
           (if_neg (by dsimp only [n] at hn64; omega) : miniBinEval .lt 63 n = 0)⟩) he'
  have hRet : Mk lib cfg dataBits witBits
      (seqMini ((MiniExpr.var 17 : MiniExpr 24).compile 0) freeFrameProg)
      PostAll (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagHBodyMem M maxOMem ∧
        DiagHPost qOracle dataBits [M, db, ctx] res) 6 := by
    intro c1 he1 o1 ms1 b1 rm1 hc1 hr1 hl1 hp1 ⟨LM, Δ, env, hSM, hΔ, h17, hmf⟩ hct1
    exact miniStateOk_mono (fun _ h => h) (fun _ ⟨res, hok, hfr, hlen, hp⟩ =>
        ⟨res, hok, hfr, by dsimp only [diagHBodyMem] at hΔ hlen ⊢; omega, hp⟩) le_rfl
      (dgReturn_ok (lib := lib) (cfg := cfg) (Mut := LM) (OuterMut := Mut)
        (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs)
        (cs := cs) (e := (.var 17 : MiniExpr 24)) (Δ := Δ) (maxMemRet := 20) (maxT := 6)
        (args := [M, db, ctx]) (PostMem := fun _ a _ res => DiagHPost qOracle dataBits a res)
        hSM hMutB (by decide) (by decide) (P := MF cfg dataBits witBits LM fp 24 s0 env vs cs Δ)
        (fun _ hmf' => by
          have := hmf'.2.2; dsimp only [diagHBodyMem] at hΔ hs0Max
          exact ⟨_, hmf', trivial, by dsimp only [MiniExpr.memCost]; omega,
            fun _ _ => ⟨M, db, ctx, rfl, by dsimp only [MiniExpr.eval]; rw [h17]⟩⟩))
      he1 hc1 hr1 hl1 hp1 hmf hct1
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by dsimp only [diagHBodyTime]; omega)
    (miniStateOk_seq hInit (miniStateOk_seq hOuter hRet)) hext hc hrel hlen hpc hf0 hcont

end DiagOracleAndVerifier
/-! ### 18. Library assembly: `diagLibOf`, `diagOffsOf`, `diagSpecs_diagLibOf` -/

section DiagLibAssembly
def diagLib1Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib baseLib diagMaskSlotCode
def diagLib2Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib1Of baseLib) diagProbeKeyCmpCode
def diagLib3Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib2Of baseLib) diagDecodeProbeCode
def diagLib4Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib3Of baseLib) (diagProbeCompareExchangeCode (diagLib1Of baseLib).length)
def diagLib5Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib4Of baseLib) (diagSortedMemStepOkCode (diagLib1Of baseLib).length)
def diagLib6Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib5Of baseLib) diagDecodeRAMStateVecCode
def diagLib7Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib6Of baseLib) diagStepRAMALU08Code
def diagLib8Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib7Of baseLib) (diagStepRAMPhase5Code (diagLib6Of baseLib).length)
def diagLib9Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib8Of baseLib) (diagStepRAMMicroCode (diagLib7Of baseLib).length)
def diagLib10Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib9Of baseLib) (diagAllocSlotSliceCode coreOffs.offReadBEData)
def diagLib11Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib10Of baseLib) (diagXorCommCheckCode (diagLib9Of baseLib).length)
def diagLib12Of (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib11Of baseLib) (diagCheckRamRowCode coreOffs.offReadBEData baseLib.length
    (diagLib2Of baseLib).length (diagLib5Of baseLib).length (diagLib8Of baseLib).length
    (diagLib9Of baseLib).length)
def diagLibOf (baseLib : List MiniInstr) : List MiniInstr :=
  appendSubLib (diagLib12Of baseLib) (diagCheckLayersSortedCode baseLib.length
    (diagLib2Of baseLib).length (diagLib3Of baseLib).length (diagLib4Of baseLib).length
    (diagLib9Of baseLib).length)
def diagOffsOf (baseLib : List MiniInstr) : DiagOffsets where
  offMaskSlot := baseLib.length
  offProbeKeyCmp := (diagLib1Of baseLib).length
  offDecodeProbe := (diagLib2Of baseLib).length
  offProbeCE := (diagLib3Of baseLib).length
  offSortedMemStep := (diagLib4Of baseLib).length
  offDecodeRAMState := (diagLib5Of baseLib).length
  offStepRAMALU08 := (diagLib6Of baseLib).length
  offStepRAMPhase5 := (diagLib7Of baseLib).length
  offStepRAMMicro := (diagLib8Of baseLib).length
  offAllocSlotSlice := (diagLib9Of baseLib).length
  offXorCommCheck := (diagLib10Of baseLib).length
  offCheckRamRow := (diagLib11Of baseLib).length
  offCheckLayersSorted := (diagLib12Of baseLib).length
theorem codeExtends_base_diagLibOf (baseLib : List MiniInstr) :
    CodeExtends baseLib (diagLibOf baseLib) :=
  codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_trans
    (codeExtends_appendSubLib _ _) (codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_trans
    (codeExtends_appendSubLib _ _) (codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_trans
    (codeExtends_appendSubLib _ _) (codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_trans (codeExtends_appendSubLib _ _) (codeExtends_trans
    (codeExtends_appendSubLib _ _) (codeExtends_trans (codeExtends_appendSubLib _ _)
    (codeExtends_appendSubLib _ _))))))))))))
theorem codeExtends_coreLib_diagLibOf {baseLib : List MiniInstr}
    (hCoreBase : CodeExtends coreLib baseLib) : CodeExtends coreLib (diagLibOf baseLib) :=
  codeExtends_trans hCoreBase (codeExtends_base_diagLibOf baseLib)
theorem diagSpecs_diagLibOf {baseLib : List MiniInstr}
    (hCoreBase : CodeExtends coreLib baseLib) (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    DiagSpecs (diagLibOf baseLib) coreOffs (diagOffsOf baseLib) cfg dataBits witBits := by
  have he0_1 := codeExtends_appendSubLib baseLib diagMaskSlotCode
  have he1_2 := codeExtends_appendSubLib (diagLib1Of baseLib) diagProbeKeyCmpCode
  have he2_3 := codeExtends_appendSubLib (diagLib2Of baseLib) diagDecodeProbeCode
  have he3_4 := codeExtends_appendSubLib (diagLib3Of baseLib)
    (diagProbeCompareExchangeCode (diagLib1Of baseLib).length)
  have he4_5 := codeExtends_appendSubLib (diagLib4Of baseLib)
    (diagSortedMemStepOkCode (diagLib1Of baseLib).length)
  have he5_6 := codeExtends_appendSubLib (diagLib5Of baseLib) diagDecodeRAMStateVecCode
  have he6_7 := codeExtends_appendSubLib (diagLib6Of baseLib) diagStepRAMALU08Code
  have he7_8 := codeExtends_appendSubLib (diagLib7Of baseLib)
    (diagStepRAMPhase5Code (diagLib6Of baseLib).length)
  have he8_9 := codeExtends_appendSubLib (diagLib8Of baseLib)
    (diagStepRAMMicroCode (diagLib7Of baseLib).length)
  have he9_10 := codeExtends_appendSubLib (diagLib9Of baseLib)
    (diagAllocSlotSliceCode coreOffs.offReadBEData)
  have he10_11 := codeExtends_appendSubLib (diagLib10Of baseLib)
    (diagXorCommCheckCode (diagLib9Of baseLib).length)
  have he11_12 := codeExtends_appendSubLib (diagLib11Of baseLib) (diagCheckRamRowCode
    coreOffs.offReadBEData baseLib.length (diagLib2Of baseLib).length (diagLib5Of baseLib).length
    (diagLib8Of baseLib).length (diagLib9Of baseLib).length)
  have he12_13 := codeExtends_appendSubLib (diagLib12Of baseLib) (diagCheckLayersSortedCode
    baseLib.length (diagLib2Of baseLib).length (diagLib3Of baseLib).length
    (diagLib4Of baseLib).length (diagLib9Of baseLib).length)
  have he11_13 := codeExtends_trans he11_12 he12_13
  have he10_13 := codeExtends_trans he10_11 he11_13
  have he9_13 := codeExtends_trans he9_10 he10_13
  have he8_13 := codeExtends_trans he8_9 he9_13
  have he7_13 := codeExtends_trans he7_8 he8_13
  have he6_13 := codeExtends_trans he6_7 he7_13
  have he5_13 := codeExtends_trans he5_6 he6_13
  have he4_13 := codeExtends_trans he4_5 he5_13
  have he3_13 := codeExtends_trans he3_4 he4_13
  have he2_13 := codeExtends_trans he2_3 he3_13
  have he1_13 := codeExtends_trans he1_2 he2_13
  have he9_11 := codeExtends_trans he9_10 he10_11
  have he6_11 := codeExtends_trans he6_7 (codeExtends_trans he7_8 (codeExtends_trans he8_9 he9_11))
  have he3_11 := codeExtends_trans he3_4 (codeExtends_trans he4_5 (codeExtends_trans he5_6 he6_11))
  have he2_4 := codeExtends_trans he2_3 he3_4
  have he1_11 := codeExtends_trans he1_2 (codeExtends_trans he2_3 he3_11)
  have he0_9 := codeExtends_trans he0_1 (codeExtends_trans he1_2 (codeExtends_trans he2_3
    (codeExtends_trans he3_4 (codeExtends_trans he4_5 (codeExtends_trans he5_6
      (codeExtends_trans he6_7 (codeExtends_trans he7_8 he8_9)))))))
  have hCore9 := coreSpecs_mono_lib (codeExtends_trans hCoreBase he0_9)
    (coreSpecs_coreLib cfg dataBits witBits)
  have hCore11 := coreSpecs_mono_lib (codeExtends_trans hCoreBase (codeExtends_trans he0_9 he9_11))
    (coreSpecs_coreLib cfg dataBits witBits)
  have s1 := miniSubSpec_appendSubLib (lib := baseLib) (sub := diagMaskSlotCode) (cfg := cfg)
    (dataBits := dataBits) (witBits := witBits)
    (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
    (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0))
    (fun _ _ _ _ _ {_} he => diagMaskSlot_execOk he)
  have s2 := miniSubSpec_appendSubLib (lib := diagLib1Of baseLib) (sub := diagProbeKeyCmpCode)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagProbeKeyCmpPre cfg m0 a)
    (fun m0 a _ res => DiagProbeKeyCmpPostCfg cfg m0 a res)
    (fun _ => diagProbeKeyCmpMem) (fun _ => diagProbeKeyCmpTime)
    (fun _ _ _ _ _ {_} he => diagProbeKeyCmp_execOk he)
  have s3 := miniSubSpec_appendSubLib (lib := diagLib2Of baseLib) (sub := diagDecodeProbeCode)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
    (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime)
    (fun _ _ _ _ _ {_} he => diagDecodeProbe_execOk he)
  have s4 := miniSubSpec_appendSubLib (lib := diagLib3Of baseLib)
    (sub := diagProbeCompareExchangeCode (diagLib1Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
    (fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
    (fun _ => diagProbeCompareExchangeMem) (fun _ => diagProbeCompareExchangeTime)
    (fun _ _ _ _ _ {_} he => diagProbeCompareExchange_execOk (miniSubSpec_mono_lib he2_3 s2)
      (codeExtends_trans he3_4 he))
  have s5 := miniSubSpec_appendSubLib (lib := diagLib4Of baseLib)
    (sub := diagSortedMemStepOkCode (diagLib1Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagSortedMemStepPre cfg m0 a)
    (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
    (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime)
    (fun _ _ _ _ _ {_} he => diagSortedMemStepOk_execOk (miniSubSpec_mono_lib he2_4 s2)
      (codeExtends_trans he4_5 he))
  have s6 := miniSubSpec_appendSubLib (lib := diagLib5Of baseLib)
    (sub := diagDecodeRAMStateVecCode) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
    (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
    (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime)
    (fun _ _ _ _ _ {_} he => diagDecodeRAMStateVec_execOk he)
  have s7 := miniSubSpec_appendSubLib (lib := diagLib6Of baseLib) (sub := diagStepRAMALU08Code)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun _ a => DiagALU08Pre cfg a) (fun _ a _ res => DiagALU08Post a res)
    (fun _ => diagStepRAMALU08Mem) (fun _ => diagStepRAMALU08Time)
    (fun _ _ _ _ _ {_} he => diagStepRAMALU08_execOk he)
  have s8 := miniSubSpec_appendSubLib (lib := diagLib7Of baseLib)
    (sub := diagStepRAMPhase5Code (diagLib6Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun _ a => DiagPhase5Pre cfg a) (fun m0 a m1 res => DiagPhase5Post cfg m0 a m1 res)
    (fun _ => diagStepRAMPhase5Mem) (fun _ => diagStepRAMPhase5Time)
    (fun _ _ _ _ _ {_} he => diagStepRAMPhase5_execOk s7 (codeExtends_trans he7_8 he))
  have s9 := miniSubSpec_appendSubLib (lib := diagLib8Of baseLib)
    (sub := diagStepRAMMicroCode (diagLib7Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagStepRAMPre cfg m0 a) (fun m0 a m1 res => DiagStepRAMPost cfg m0 a m1 res)
    (fun _ => diagStepRAMMicroMem) (fun _ => diagStepRAMMicroTime)
    (fun _ _ _ _ _ {_} he => diagStepRAMMicro_execOk s8 (codeExtends_trans he8_9 he))
  have s10 := miniSubSpec_appendSubLib (lib := diagLib9Of baseLib)
    (sub := diagAllocSlotSliceCode coreOffs.offReadBEData)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun _ a => DiagAllocSlotPre cfg a)
    (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
    (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
    (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))
    (fun _ _ _ _ _ {_} he => diagAllocSlotSlice_execOk hCore9.specReadBEData
      (codeExtends_trans he9_10 he))
  have s11 := miniSubSpec_appendSubLib (lib := diagLib10Of baseLib)
    (sub := diagXorCommCheckCode (diagLib9Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun _ a => DiagXorCommPre cfg a) (fun _ a _ res => DiagXorCommPost dataBits a res)
    (fun a => diagXorCommMem (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0))
    (fun a => diagXorCommTime (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0))
    (fun _ _ _ _ _ {_} he => diagXorCommCheck_execOk s10 (codeExtends_trans he10_11 he))
  have s12 := miniSubSpec_appendSubLib (lib := diagLib11Of baseLib)
    (sub := diagCheckRamRowCode coreOffs.offReadBEData baseLib.length
      (diagLib2Of baseLib).length (diagLib5Of baseLib).length (diagLib8Of baseLib).length
      (diagLib9Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagCheckRamRowPre cfg m0 a)
    (fun m0 a _ res => DiagCheckRamRowPost cfg dataBits m0 a res)
    (fun a => diagCheckRamRowMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckRamRowTime (a.getD 2 0) (a.getD 3 0))
    (fun _ _ _ _ _ {_} he => diagCheckRamRow_execOk hCore11.specReadBEData
      (miniSubSpec_mono_lib he1_11 s1) (miniSubSpec_mono_lib he3_11 s3)
      (miniSubSpec_mono_lib he6_11 s6) (miniSubSpec_mono_lib he9_11 s9)
      (miniSubSpec_mono_lib he10_11 s10) (codeExtends_trans he11_12 he))
  have s13 := miniSubSpec_appendSubLib (lib := diagLib12Of baseLib)
    (sub := diagCheckLayersSortedCode baseLib.length (diagLib2Of baseLib).length
      (diagLib3Of baseLib).length (diagLib4Of baseLib).length
      (diagLib9Of baseLib).length)
    (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
    (fun m0 a => DiagCheckLayersSortedPre cfg m0 a)
    (fun m0 a _ res => DiagCheckLayersSortedPost cfg dataBits m0 a res)
    (fun a => diagCheckLayersSortedMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckLayersSortedTime (a.getD 2 0) (a.getD 3 0))
    (fun _ _ _ _ _ {_} he => diagCheckLayersSorted_execOk
      (miniSubSpec_mono_lib (codeExtends_trans he1_11 he11_12) s1)
      (miniSubSpec_mono_lib (codeExtends_trans he3_11 he11_12) s3)
      (miniSubSpec_mono_lib (codeExtends_trans he4_5 (codeExtends_trans he5_6
        (codeExtends_trans he6_11 he11_12))) s4)
      (miniSubSpec_mono_lib (codeExtends_trans he5_6 (codeExtends_trans he6_11 he11_12)) s5)
      (miniSubSpec_mono_lib (codeExtends_trans he10_11 he11_12) s10)
      (codeExtends_trans he12_13 he))
  exact ⟨miniSubSpec_mono_lib he1_13 s1, miniSubSpec_mono_lib he2_13 s2,
    miniSubSpec_mono_lib he3_13 s3, miniSubSpec_mono_lib he4_13 s4,
    miniSubSpec_mono_lib he5_13 s5, miniSubSpec_mono_lib he6_13 s6,
    miniSubSpec_mono_lib he7_13 s7, miniSubSpec_mono_lib he8_13 s8,
    miniSubSpec_mono_lib he9_13 s9, miniSubSpec_mono_lib he10_13 s10,
    miniSubSpec_mono_lib he11_13 s11, miniSubSpec_mono_lib he12_13 s12, s13⟩
theorem diagCheckJobStreamWith_spec {oracleSub lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {entryOff oracleOff maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    {oMem oTime : List ℕ → ℕ}
    (hLen : entryOff + (diagCheckJobStreamWithCode oracleOff).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (diagCheckJobStreamWithCode oracleOff ++ [⟨.ret, 0⟩]) lib entryOff)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hOMem : ∀ m ctx ptr k, CtxOk m ctx → oMem [ctx, ptr, k] ≤ maxOMem)
    (hOTime : ∀ m ctx ptr k, CtxOk m ctx → oTime [ctx, ptr, k] ≤ maxOTime)
    (hOracle : MiniSubSpec oracleSub lib oracleOff cfg dataBits witBits
      (fun m0 args => ∃ (ctx jobPtr kVal : ℕ) (job : Fin kVal → Bool),
        args = [ctx, jobPtr, kVal] ∧ CtxOk m0 ctx ∧
        BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false))
      (fun m0 args _ res => ∃ ctx jobPtr kVal, args = [ctx, jobPtr, kVal] ∧
        ∀ (job : Fin kVal → Bool),
          BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false) →
          res = [if qOracle kVal job then 1 else 0]) oMem oTime) :
    MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib entryOff cfg dataBits witBits
      (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel
    (fun _ _ _ _ _ {_} => diagCheckJobStreamWith_execOk hCtxMono hOMem hOTime hOracle)
theorem diagHWithOracle_spec {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {cOffs : CoreOffsets} {dOffs : DiagOffsets}
    {entryOff oracleOff offCheckJobStream maxOMem maxOTime : ℕ}
    {qOracle : (k : ℕ) → (Fin k → Bool) → Bool} {CtxOk : List ℕ → ℕ → Prop}
    (hLen : entryOff + (diagHWithOracleCode cOffs dOffs offCheckJobStream).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (diagHWithOracleCode cOffs dOffs offCheckJobStream ++ [⟨.ret, 0⟩])
      lib entryOff) (cSpecs : CoreSpecs lib cOffs cfg dataBits witBits)
    (dSpecs : DiagSpecs lib cOffs dOffs cfg dataBits witBits)
    (hCtxMono : ∀ (m0 m1 : List ℕ) ctx, CtxOk m0 ctx → m0.length ≤ m1.length →
      (∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) → CtxOk m1 ctx)
    (hJobStream : MiniSubSpec (diagCheckJobStreamWithCode oracleOff) lib offCheckJobStream cfg
      dataBits witBits (fun m0 a => DiagCheckJobStreamPre cfg CtxOk m0 a)
      (fun m0 a _ res => DiagCheckJobStreamPost qOracle m0 a res)
      (fun a => diagCheckJobStreamMem (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOMem)
      (fun a => diagCheckJobStreamTime (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) maxOTime)) :
    MiniSubSpec (diagHWithOracleCode cOffs dOffs offCheckJobStream) lib entryOff cfg
      dataBits witBits (fun m0 a => DiagHPre cfg CtxOk m0 a)
      (fun _ a _ res => DiagHPost qOracle dataBits a res)
      (fun a => diagHMem (a.getD 0 0) maxOMem) (fun a => diagHTime (a.getD 0 0) maxOTime) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel
    (fun _ _ _ _ _ {_} => diagHWithOracle_execOk cSpecs dSpecs hCtxMono hJobStream)

end DiagLibAssembly

end Superlinear.ComputationBridge.DiagRAMSubroutines


