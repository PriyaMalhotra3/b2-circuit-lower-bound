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

public import Superlinear.ComputationBridge.DiagRAMPart1

/-!
# Diagonalization RAM (`diagH`) and Job-Stream Subroutines (`MiniVM`) — Part 2

Implements `diagAllocSlotSlice`, `diagXorCommCheck`, `diagCheckRamRow`, and `diagCheckLayersSorted`.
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

section DiagCommAndJobs

/-! ### 11. `diagAllocSlotSlice` -/
def diagAllocSlotSliceBody (offReadBEData : ℕ) : List MiniInstr := dgSeqs
  [ dgAlloc (10 : Fin 14) (.var 9),
  dgSet (12 : Fin 14) (.bin .add (.var 2) (.bin .mul (.bin .add (.bin .mul
    (.bin .add (.bin .mul (.var 6) (.bin .mul (.const 4) (.var 4))) (.var 7))
    (.var 5)) (.var 8)) (.var 3))), dgSet (11 : Fin 14) (.const 0),
  whileMini (((MiniExpr.bin .lt (.var 11) (.var 9) : MiniExpr 14)).compile 0) (dgSeqs [
    dgCall offReadBEData (13 : Fin 14) [.var 3, .var 12, .var 1, .var 0],
    dgStore (K := 14) (.bin .add (.var 10) (.var 11)) (.var 13),
    dgSet (12 : Fin 14) (.bin .add (.var 12) (.var 3)),
      dgSet (11 : Fin 14) (.bin .add (.var 11) (.const 1))]),
  seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg]
def diagAllocSlotSliceCode (offReadBEData : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 10 14) (diagAllocSlotSliceBody offReadBEData)
def diagAllocSlotBodyMem (w cnt : ℕ) : ℕ := cnt * (w * 140 + 460) + 240
def diagAllocSlotBodyTime (w cnt : ℕ) : ℕ := (cnt + 1) * (w * 80 + 240) + 80
def diagAllocSlotMem (w cnt : ℕ) : ℕ := 14 + 4 + 14 * 10 + diagAllocSlotBodyMem w cnt
def diagAllocSlotTime (w cnt : ℕ) : ℕ := 2 + 6 * 10 + diagAllocSlotBodyTime w cnt
def diagAllocSlotEnv (n db hdr w L rw j slot sOff cnt ptr idx bitOff rd : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => n | ⟨1, _⟩ => db | ⟨2, _⟩ => hdr | ⟨3, _⟩ => w | ⟨4, _⟩ => L
  | ⟨5, _⟩ => rw | ⟨6, _⟩ => j | ⟨7, _⟩ => slot | ⟨8, _⟩ => sOff | ⟨9, _⟩ => cnt
  | ⟨10, _⟩ => ptr | ⟨11, _⟩ => idx | ⟨12, _⟩ => bitOff | ⟨13, _⟩ => rd
def DiagAllocSlotPre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ n dataBase hdrBits w L rowWords j slot startOff cnt,
    args = [n, dataBase, hdrBits, w, L, rowWords, j, slot, startOff, cnt] ∧
    1 ≤ w ∧ 2 ^ w < 2 ^ cfg.W ∧ dataBase + n ≤ cfg.M ∧ 1 ≤ L ∧ 4 * L < 2 ^ cfg.W ∧ 1 ≤ rowWords ∧
    hdrBits + ((j * (4 * L) + slot) * rowWords + (startOff + cnt)) * w ≤ n
def DiagAllocSlotPost (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args m1 res : List ℕ) : Prop :=
  ∃ n dataBase hdrBits w L rowWords j slot startOff cnt ptr,
    args = [n, dataBase, hdrBits, w, L, rowWords, j, slot, startOff, cnt] ∧
    res = [ptr] ∧ m0.length ≤ ptr ∧ ArrOk cfg m1 ptr ((List.range cnt).map fun idx =>
      readBigEndian w (fun i => if i < n then dataBits (dataBase + i) else false)
        (hdrBits + ((j * (4 * L) + slot) * rowWords + (startOff + idx)) * w))
theorem diagAllocSlotSlice_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offReadBEData : ℕ}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib offReadBEData cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80))) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagAllocSlotSliceCode offReadBEData) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagAllocSlotPre cfg args ∧
          s.mem.length + diagAllocSlotMem (args.getD 3 0) (args.getD 9 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagAllocSlotMem (args.getD 3 0) (args.getD 9 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagAllocSlotPost cfg dataBits s.mem args s'.mem res)
        (fun _ => diagAllocSlotTime (args.getD 3 0) (args.getD 9 0)) := by
  refine dgSub_execOk (PreMem := fun _ a => DiagAllocSlotPre cfg a)
    (PostMem := fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h0 _ _ ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, hm0, harr⟩ =>
      ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, le_trans h0.1 hm0, harr⟩)
    (fun a => diagAllocSlotBodyMem (a.getD 3 0) (a.getD 9 0))
    (fun a => diagAllocSlotBodyTime (a.getD 3 0) (a.getD 9 0)) ?_
  intro Mut args vs cs fp s0 _ _ hfpLen hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, _, ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt,
      hArgs, hw1, hwW, hdbM, _, hLW, hrw1, hBitBd⟩, hs0Max⟩ hcont
  subst ms0; subst hArgs; have hs0Min : cfg.minAddr ≤ s0.mem.length := hf0.1.1.hLen
  have hnW : n < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMW
  let baseBit := hdr + ((j * (4 * L) + sl) * rw + sO) * w
  let slotWord : ℕ → ℕ := fun idx =>
    readBigEndian w (fun i => if i < n then dataBits (db + i) else false) (baseBit + idx * w)
  have hBaseBd : baseBit ≤ n := by
    have := Nat.mul_le_mul_right w (by omega : (j * (4 * L) + sl) * rw + sO ≤
      (j * (4 * L) + sl) * rw + (sO + cnt)); omega
  have hSubBd : j * (4 * L) ≤ n ∧ j * (4 * L) + sl ≤ n ∧ (j * (4 * L) + sl) * rw ≤ n ∧
      (j * (4 * L) + sl) * rw + sO ≤ n ∧ ((j * (4 * L) + sl) * rw + sO) * w ≤ n := by
    have := Nat.le_mul_of_pos_right (j * (4 * L) + sl) hrw1
    have := Nat.le_mul_of_pos_right ((j * (4 * L) + sl) * rw) hw1
    have := Nat.le_mul_of_pos_right ((j * (4 * L) + sl) * rw + sO) hw1
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hcntN : cnt ≤ n := by
    have := Nat.le_mul_of_pos_right ((j * (4 * L) + sl) * rw + (sO + cnt)) hw1; omega
  let E := diagAllocSlotEnv n db hdr w L rw j sl sO cnt
  let Mf := fun m e d s => MF cfg dataBits witBits m fp 14 s0 e vs cs d s
  let Mk := Mk lib cfg dataBits witBits
  have hAlloc : Mk (dgAlloc 10 (.var 9)) (fun s => s = s0 ∧ Mf Mut (fun i : Fin 14 =>
        [n, db, hdr, w, L, rw, j, sl, sO, cnt].getD i.1 0) 0 s)
      (fun s => ∃ ptr, s0.mem.length ≤ ptr ∧ ptr + cnt ≤ s.mem.length ∧
        Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)) (E ptr 0 0 0) (cnt + 30) s) 14 :=
    dgAlloc_ok (K := 14) (Δ := 0) (len := cnt) (maxM := 30) (maxT := 14) (by decide) (by decide)
      (fun s ⟨hs, hmf⟩ => by
        subst hs
        change s.mem.length + diagAllocSlotBodyMem w cnt ≤ cfg.maxMem at hs0Max
        refine ⟨_, hmf, trivial, rfl,
          by dsimp only [diagAllocSlotBodyMem] at hs0Max; nlinarith,
          fun _ ptr hf' _ hp0 hpL => ⟨ptr, hp0, hpL, ?_⟩⟩
        have heq : Function.update (fun i : Fin 14 =>
            [n, db, hdr, w, L, rw, j, sl, sO, cnt].getD i.1 0) 10 ptr = E ptr 0 0 0 := by
          funext x; fin_cases x <;> rfl
        rw [Nat.zero_add, heq] at hf'; exact hf')
  let preSteps : List (Fin 14 × MiniExpr 14) := [(12, .bin .add (.var 2) (.bin .mul
    (.bin .add (.bin .mul (.bin .add (.bin .mul (.var 6) (.bin .mul (.const 4) (.var 4)))
    (.var 7)) (.var 5)) (.var 8)) (.var 3))), (11, .const 0)]
  have hPreLoop : ∀ ptr, Mk (dgSets preSteps)
      (fun s => ptr + cnt ≤ s.mem.length ∧ Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt))
        (E ptr 0 0 0) (cnt + 30) s)
      (fun s => ptr + cnt ≤ s.mem.length ∧ Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt))
        (E ptr 0 baseBit 0) (cnt + 134) s) 54 := fun ptr =>
    miniStateOk_mono (fun _ ⟨hpL, hmf⟩ => ⟨hmf, hpL⟩) (fun _ ⟨hf, hpL⟩ => ⟨hpL, hf⟩) le_rfl
      (dgSets_mut_ok preSteps (env' := E ptr 0 baseBit 0) (Δ' := 104) (maxT := 54)
        (fun _ _ h hfr => le_trans h hfr.1)
        (by dsimp only [preSteps, dgSetsMem, MiniExpr.memCost]; decide)
        (by dsimp only [preSteps, dgSetsTime, MiniExpr.timeCost]; decide)
        (by change s0.mem.length + diagAllocSlotBodyMem w cnt ≤ cfg.maxMem at hs0Max
            dsimp only [diagAllocSlotBodyMem] at hs0Max; nlinarith) (fun _ _ _ => by
          dsimp only [preSteps]
          refine dgSc (env' := E ptr 0 baseBit 0) ⟨oAd, trivial, ⟨oMl, ⟨oAd, ⟨oMl, ⟨oAd, ⟨oMl,
            trivial, ⟨oMl, cW (by decide), trivial, hLW⟩, lt_of_le_of_lt hSubBd.1 hnW⟩, trivial,
            lt_of_le_of_lt hSubBd.2.1 hnW⟩, trivial, lt_of_le_of_lt hSubBd.2.2.1 hnW⟩, trivial,
            lt_of_le_of_lt hSubBd.2.2.2.1 hnW⟩, trivial, lt_of_le_of_lt hSubBd.2.2.2.2 hnW⟩,
            lt_of_le_of_lt hBaseBd hnW⟩ (by funext x; fin_cases x <;> rfl) ?_
          exact dgSc (env' := E ptr 0 baseBit 0) (cW (by decide))
            (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩))
  let updSteps : List (Fin 14 × MiniExpr 14) :=
    [(12, .bin .add (.var 12) (.var 3)), (11, .bin .add (.var 11) (.const 1))]
  let body := dgSeqs [dgCall offReadBEData (13 : Fin 14) [.var 3, .var 12, .var 1, .var 0],
    dgStore (K := 14) (.bin .add (.var 10) (.var 11)) (.var 13), dgSets updSteps]
  have hBodyEq : diagAllocSlotSliceBody offReadBEData = dgSeqs [dgAlloc (10 : Fin 14) (.var 9),
      dgSets preSteps,
      whileMini ((MiniExpr.bin .lt (.var 11) (.var 9) : MiniExpr 14).compile 0) body,
      seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg] := by
    dsimp only [diagAllocSlotSliceBody, body, preSteps, updSteps, dgSets, dgSeqs, List.map]
    simp only [dgSeqMini_assoc]
  have hIter : ∀ ptr, s0.mem.length ≤ ptr → MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var 11) (.var 9) : MiniExpr 14).compile 0) body)
        cfg dataBits witBits
      (fun s => ptr + cnt ≤ s.mem.length ∧ Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt))
        (E ptr 0 baseBit 0) (cnt + 134) s)
      (fun s => ptr + cnt ≤ s.mem.length ∧ (∀ t, t < cnt → ptr + t ≠ cfg.M ∧
          s.mem.getD (ptr + t) 0 = slotWord t ∧ slotWord t < 2 ^ cfg.W) ∧
        ∃ rd, Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)) (E ptr cnt (baseBit + cnt * w) rd)
          (cnt + 134 + cnt * (w * 140 + 450) + 18) s) ((cnt + 1) * (w * 80 + 240)) := by
    intro ptr hptr0; let Mut' : ℕ → Prop := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)
    have hFrSlot : ∀ {F : ℕ → Prop} {s1 s2 : MiniState} {k : ℕ}, ptr + cnt ≤ s1.mem.length →
        MemFrame cfg.M F s1 s2 →
        (∀ t, t < cnt → ¬ F (ptr + t)) → (∀ t, t < cnt → ptr + t ≠ cfg.M ∧
          (t < k → s1.mem.getD (ptr + t) 0 = slotWord t ∧ slotWord t < 2 ^ cfg.W)) →
        ∀ t, t < cnt → ptr + t ≠ cfg.M ∧
          (t < k → s2.mem.getD (ptr + t) 0 = slotWord t ∧ slotWord t < 2 ^ cfg.W) :=
      fun hmL hfr hnf hv t ht => ⟨(hv t ht).1, fun htk => by
        rw [List.getD_eq_getElem?_getD, hfr.2 (ptr + t) (by omega) (hnf t ht) (hv t ht).1,
          ← List.getD_eq_getElem?_getD]; exact (hv t ht).2 htk⟩
    let P : ℕ → (Fin 14 → ℕ) → List ℕ → Prop := fun k env m => ptr + cnt ≤ m.length ∧
      (∃ rd, env = E ptr k (baseBit + k * w) rd) ∧ (∀ t, t < cnt → ptr + t ≠ cfg.M ∧
        (t < k → m.getD (ptr + t) 0 = slotWord t ∧ slotWord t < 2 ^ cfg.W))
    have hcntM : cnt * (w * 140 + 450) + cnt ≤ cnt * (w * 140 + 460) := by
      rw [show cnt * (w * 140 + 450) + cnt = cnt * (w * 140 + 451) by ring]
      exact Nat.mul_le_mul_left cnt (by omega)
    change s0.mem.length + diagAllocSlotBodyMem w cnt ≤ cfg.maxMem at hs0Max
    intro code
    refine (miniStateOk_mono (fun _ ⟨hpL, hmf⟩ => ⟨_, ⟨hpL, ⟨0, rfl⟩, fun _ _ =>
        ⟨by have := cfg.minAddr_ge; omega, fun h => absurd h (Nat.not_lt_zero _)⟩⟩, rfl, rfl,
        by simpa only [Nat.zero_mul, Nat.add_zero] using hmf⟩)
      (fun _ ⟨_, ⟨hpL, ⟨rd, he⟩, hvals⟩, _, _, hmf⟩ => by
        subst he; exact ⟨hpL, fun t ht =>
          ⟨(hvals t ht).1, ((hvals t ht).2 (by omega)).1, ((hvals t ht).2 (by omega)).2⟩,
          rd, by simpa only [Nat.sub_zero] using hmf⟩)
      le_rfl (dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut') (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) P (idx := 11)
        (lim := 9) (body := body) (startVal := 0) (limVal := cnt)
        (baseΔ := cnt + 134) (iterΔ := w * 140 + 450) (stepTime := w * 80 + 220) (maxIter := cnt)
        (maxTotalTime := (cnt + 1) * (w * 80 + 240)) (Nat.zero_le _) le_rfl
        (by dsimp only [diagAllocSlotBodyMem] at hs0Max; simp only [Nat.sub_zero]; omega)
        (by exact Nat.mul_le_mul_left (cnt + 1) (by omega))
        (fun _ _ _ _ ⟨hpL, he, hvals⟩ hfr =>
          ⟨le_trans hpL hfr.1, he, hFrSlot hpL hfr (fun _ _ ⟨_, h⟩ => by omega) hvals⟩)
        ?_))
    intro k env hk _ _
    have hBitLt : baseBit + k * w + w ≤ n := by
      have := Nat.mul_le_mul_right w (by omega : (j * (4 * L) + sl) * rw + sO + (k + 1) ≤
        (j * (4 * L) + sl) * rw + (sO + cnt))
      have hex : baseBit + k * w + w = hdr + ((j * (4 * L) + sl) * rw + sO + (k + 1)) * w := by
        dsimp only [baseBit]; ring
      rw [hex]; exact le_trans (by omega) hBitBd
    have hm1 : k * (w * 140 + 450) + (w * 140 + 450) ≤ cnt * (w * 140 + 450) := by
      rw [show k * (w * 140 + 450) + (w * 140 + 450) = (k + 1) * (w * 140 + 450) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm2 := hcntM
    have hC : Mk (dgCall offReadBEData 13 [.var 3, .var 12, .var 1, .var 0])
        (fun s => P k env s.mem ∧ Mf Mut' env (cnt + 134 + k * (w * 140 + 450) + 18) s)
        (fun s => P k (Function.update env 13 (slotWord k)) s.mem ∧
          Mf Mut' (Function.update env 13 (slotWord k))
            (cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 280)) s) (w * 80 + 150) :=
      dgCallPure_ok hReadBE (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl) (iOut := 13)
        (argEs := [.var 3, .var 12, .var 1, .var 0]) (maxExtra := w * 140 + 226)
        (maxTime := w * 80 + 126) (maxΔ := w * 140 + 280) (maxT := w * 80 + 150)
        (by change 32 + (w * 140 + 226) + 20 ≤ w * 140 + 280
            rw [show 32 + (w * 140 + 226) + 20 = w * 140 + 278 by ring]
            exact Nat.add_le_add_left (by decide) _)
        (by change 16 + (w * 80 + 126) + 7 ≤ w * 80 + 150
            rw [show 16 + (w * 80 + 126) + 7 = w * 80 + 149 by ring]
            exact Nat.add_le_add_left (by decide) _)
        (fun s ⟨⟨hpL, ⟨rd, hEq⟩, hvals⟩, hmf⟩ => by
          subst hEq
          have hargs : evalArgs cfg witBits s.mem (E ptr k (baseBit + k * w) rd)
              [.var 3, .var 12, .var 1, .var 0] = [w, baseBit + k * w, db, n] := rfl
          have hdbBit : db + (baseBit + k * w) + w ≤ cfg.M := by omega
          refine ⟨E ptr k (baseBit + k * w) rd, hmf, ⟨trivial, trivial, trivial, trivial, trivial⟩,
            by rw [hargs]
               exact ⟨w, baseBit + k * w, db, n, rfl, hwW, hdbM,
                 lt_of_le_of_lt hBitLt hnW, lt_of_le_of_lt hdbBit cfg.hMW⟩,
            by rw [hargs]; change 6 + 4 + 14 * 4 + (w * 140 + 160) ≤ w * 140 + 226
               exact le_of_eq (by ring),
            by rw [hargs]; change 2 + 6 * 4 + (20 + (w + 1) * 80) ≤ w * 80 + 126
               exact le_of_eq (by ring),
            by have hml := hmf.2.2; dsimp only [diagAllocSlotBodyMem] at hs0Max
               rw [hargs]
               change s.mem.length + 32 + (6 + 4 + 14 * 4 + (w * 140 + 160)) + 20 ≤ cfg.maxMem
               have hsum : (cnt + 134 + k * (w * 140 + 450) + 18) + 32 +
                   (6 + 4 + 14 * 4 + (w * 140 + 160)) + 20 =
                   (cnt + k * (w * 140 + 450) + (w * 140 + 450)) - 20 := by omega
               clear hargs hdbBit hvals hmf hPreLoop hAlloc hFrSlot
               omega,
            fun _ _ hf' hfr hPost => ?_⟩
          rcases hPost with ⟨_, _, _, _, hEqA, hRes⟩
          rw [hargs] at hEqA; injection hEqA with h1 h2; injection h2 with h2' h3
          injection h3 with h3' h4; injection h4 with h4' _
          subst h1; subst h2'; subst h3'; subst h4'
          simp only [List.cons.injEq, and_true] at hRes; subst hRes
          refine ⟨⟨le_trans hpL hfr.1, ⟨_, by funext x; fin_cases x <;> rfl⟩,
            hFrSlot hpL hfr (fun _ _ ⟨_, h⟩ => by omega) hvals⟩, hf'⟩)
    have hSt : Mk (dgStore (.bin .add (.var 10) (.var 11)) (.var 13))
        (fun s => P k (Function.update env 13 (slotWord k)) s.mem ∧ Mf Mut'
          (Function.update env 13 (slotWord k))
          (cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 280)) s)
        (fun s => ptr + cnt ≤ s.mem.length ∧
          (∃ rd, Function.update env 13 (slotWord k) = E ptr k (baseBit + k * w) rd) ∧
          (∀ t, t < cnt → ptr + t ≠ cfg.M ∧ (t < k + 1 → s.mem.getD (ptr + t) 0 = slotWord t ∧
            slotWord t < 2 ^ cfg.W)) ∧ Mf Mut' (Function.update env 13 (slotWord k))
            (cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 316)) s) 20 :=
      dgStore_ok (K := 14) (addrE := .bin .add (.var 10) (.var 11)) (valE := .var 13)
        (Δ := cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 280)) (maxM := 38)
        (Δ' := 36) (maxT := 20) (hmM := by decide) (hmD := by decide) (htE := by decide)
        (fun s ⟨⟨hpL, ⟨rd, hEq⟩, hvals⟩, hmf⟩ => by
          have hrd : rd = slotWord k := by
            have h13 := congrFun hEq 13; simpa [E, diagAllocSlotEnv] using h13.symm
          have hUpd : Function.update env 13 (slotWord k) =
              E ptr k (baseBit + k * w) (slotWord k) := hrd ▸ hEq
          have hAddr : (MiniExpr.bin .add (.var 10) (.var 11) : MiniExpr 14).eval cfg witBits s.mem
              (Function.update env 13 (slotWord k)) = ptr + k := by rw [hUpd]; rfl
          have hpkLt : ptr + k < s.mem.length := by omega
          have hpkW : ptr + k < 2 ^ cfg.W := lt_trans hpkLt
            (lt_of_le_of_lt (by
              have := hmf.2.2; dsimp only [diagAllocSlotBodyMem] at hs0Max; omega) cfg.hMaxW)
          have hsfA : (MiniExpr.bin .add (.var 10) (.var 11)).safe cfg witBits s.mem
              (Function.update env 13 (slotWord k)) :=
            ⟨oAd, trivial, trivial, by rw [hUpd]; exact hpkW⟩
          have := hmf.2.2; dsimp only [diagAllocSlotBodyMem] at hs0Max
          refine ⟨_, hmf, hsfA, trivial, by omega, ?_,
            by rw [hAddr]; omega, by rw [hAddr]; omega, by rw [hAddr]; exact hpkLt,
            fun _ hf' hsl hpres hval => ?_⟩
          · rw [hAddr]; exact Or.inr ⟨by omega, by omega⟩
          · refine ⟨le_trans hpL hsl, ⟨slotWord k, hUpd⟩, fun t ht => ⟨(hvals t ht).1,
              fun htk1 => ?_⟩, mutFrameInv_mono_delta (le_of_eq (by ring)) hf'⟩
            have hsw : slotWord t < 2 ^ cfg.W := lt_trans (readBigEndian_lt_two_pow _ _ _) hwW
            rcases Nat.lt_succ_iff_lt_or_eq.mp htk1 with htk | rfl
            · have hne : ptr + t ≠ ptr + k := by omega
              rw [hAddr] at hpres
              rw [List.getD_eq_getElem?_getD, hpres (ptr + t) (by omega) hne (hvals t ht).1,
                ← List.getD_eq_getElem?_getD]; exact (hvals t ht).2 htk
            · rw [hAddr] at hval; exact ⟨by rw [List.getD_eq_getElem?_getD, hval]; rfl, hsw⟩)
    have hUpd : Mk (dgSets updSteps) (fun s => ptr + cnt ≤ s.mem.length ∧
          (∃ rd, Function.update env 13 (slotWord k) = E ptr k (baseBit + k * w) rd) ∧
          (∀ t, t < cnt → ptr + t ≠ cfg.M ∧ (t < k + 1 → s.mem.getD (ptr + t) 0 = slotWord t ∧
            slotWord t < 2 ^ cfg.W)) ∧ Mf Mut' (Function.update env 13 (slotWord k))
            (cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 316)) s)
        (fun s => ∃ env', P (k + 1) env' s.mem ∧ env' 9 = cnt ∧ env' 11 = 0 + (k + 1) ∧
          Mf Mut' env' (cnt + 134 + (k + 1) * (w * 140 + 450)) s) 25 := by
      intro c' he' o' ms' b' rm' hc' hr' hl' hp' ⟨hpL, ⟨rd, hEq⟩, hvals, hmf⟩ hct'
      let e' := E ptr (k + 1) (baseBit + (k + 1) * w) rd
      have hkm : (k + 1) * (w * 140 + 450) = k * (w * 140 + 450) + (w * 140 + 450) := by ring
      have hbit : baseBit + k * w + w = baseBit + (k + 1) * w := by ring
      have hΔ' : cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 316) + 116 =
          cnt + 134 + (k + 1) * (w * 140 + 450) := by omega
      exact (miniStateOk_mono (fun _ h => h) (fun s ⟨hf', hv'⟩ =>
          ⟨e', ⟨hv'.1, ⟨rd, rfl⟩, hv'.2⟩, rfl, (Nat.zero_add (k + 1)).symm, hΔ' ▸ hf'⟩) le_rfl
        (dgSets_mut_ok updSteps (env' := e')
          (Extra := fun s => ptr + cnt ≤ s.mem.length ∧ ∀ t, t < cnt →
            ptr + t ≠ cfg.M ∧ (t < k + 1 → s.mem.getD (ptr + t) 0 = slotWord t ∧
              slotWord t < 2 ^ cfg.W)) (Δ' := 116) (maxT := 25)
          (fun _ _ ⟨hL, hv⟩ hfr => ⟨le_trans hL hfr.1,
            hFrSlot hL hfr (fun _ _ ⟨_, h⟩ => by omega) hv⟩)
          (by dsimp only [updSteps, dgSetsMem, MiniExpr.memCost]; decide)
          (by dsimp only [updSteps, dgSetsTime, MiniExpr.timeCost]; decide)
          (by dsimp only [diagAllocSlotBodyMem] at hs0Max
              have hEqS : (cnt + 134 + k * (w * 140 + 450) + 18 + (w * 140 + 316)) + 116 + 14 =
                  (k * (w * 140 + 450) + (w * 140 + 450)) + cnt + 148 := by ring
              linarith only [hEqS, hm1, hm2, hs0Max]) (fun _ _ _ => by
            rw [hEq]; dsimp only [updSteps]
            refine dgSc (env' := E ptr k (baseBit + (k + 1) * w) rd)
              ⟨oAd, trivial, trivial,
                by change (baseBit + k * w) + w < 2 ^ cfg.W; exact lt_of_le_of_lt hBitLt hnW⟩
              (by funext x; fin_cases x <;> first | exact hbit | rfl) ?_
            exact dgSc (env' := e')
              ⟨oAd, trivial, cW (by decide),
                by change k + 1 < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) hnW⟩
              (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩)))
        he' hc' hr' hl' hp' ⟨hmf, hpL, hvals⟩ hct'
    intro code'
    exact mOkT (by omega : (w * 80 + 150) + (20 + 25) ≤ w * 80 + 220)
      (miniStateOk_seq hC (miniStateOk_seq hSt hUpd))
  have hRet : ∀ ptr, s0.mem.length ≤ ptr → MiniStateOk lib
      (seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg) cfg dataBits witBits
      (fun s => ptr + cnt ≤ s.mem.length ∧ (∀ t, t < cnt → ptr + t ≠ cfg.M ∧
          s.mem.getD (ptr + t) 0 = slotWord t ∧ slotWord t < 2 ^ cfg.W) ∧
        ∃ rd, Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)) (E ptr cnt (baseBit + cnt * w) rd)
          (cnt + 134 + cnt * (w * 140 + 450) + 18) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagAllocSlotBodyMem w cnt ∧
        DiagAllocSlotPost cfg dataBits s0.mem [n, db, hdr, w, L, rw, j, sl, sO, cnt] s'.mem res)
      6 := by
    intro ptr hptr0 code
    have hcntM : cnt * (w * 140 + 450) + cnt ≤ cnt * (w * 140 + 460) := by
      rw [show cnt * (w * 140 + 450) + cnt = cnt * (w * 140 + 451) by ring]
      exact Nat.mul_le_mul_left cnt (by omega)
    change s0.mem.length + diagAllocSlotBodyMem w cnt ≤ cfg.maxMem at hs0Max
    exact miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
        by dsimp only [diagAllocSlotBodyMem]; omega, hp⟩) le_rfl
      (dgReturn_ok (K := 14) (e := (.var 10 : MiniExpr 14))
        (Mut := fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)) (OuterMut := Mut)
        (PostMem := DiagAllocSlotPost cfg dataBits) (args := [n, db, hdr, w, L, rw, j, sl, sO, cnt])
        (Δ := cnt + 134 + cnt * (w * 140 + 450) + 18) (maxMemRet := 12) (maxT := 6)
        (fun _ h => Or.inl h) hMutB (by decide) (by decide) (fun s ⟨hpL, hvals, rd, hmf⟩ => by
          have := hmf.2.2; dsimp only [diagAllocSlotBodyMem] at hs0Max
          refine ⟨E ptr cnt (baseBit + cnt * w) rd, hmf, trivial,
            by dsimp only [MiniExpr.memCost]; omega, fun _ hfr =>
            ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, rfl, rfl, hptr0,
              arrOk_frameFalse hfr ?_⟩⟩
          refine ⟨by simpa only [List.length_map, List.length_range] using hpL,
            by simpa only [List.length_map, List.length_range] using
              lt_of_le_of_lt (by omega : ptr + cnt ≤ cfg.maxMem) cfg.hMaxW,
            fun t ht => by
              have ht' : t < cnt := by simpa only [List.length_map, List.length_range] using ht
              rw [List.getElem_map, List.getElem_range]
              have hbi : baseBit + t * w =
                  hdr + ((j * (4 * L) + sl) * rw + (sO + t)) * w := by dsimp only [baseBit]; ring
              have hv := hvals t ht'; dsimp only [slotWord] at hv; rwa [hbi] at hv⟩))
  rw [hBodyEq] at hrel hlen hcont
  have hTail : Mk (dgSeqs [dgSets preSteps,
        whileMini ((MiniExpr.bin .lt (.var 11) (.var 9) : MiniExpr 14).compile 0) body,
        seqMini ((MiniExpr.var 10 : MiniExpr 14).compile 0) freeFrameProg])
      (fun s => ∃ ptr, s0.mem.length ≤ ptr ∧ ptr + cnt ≤ s.mem.length ∧
        Mf (fun a => Mut a ∨ (ptr ≤ a ∧ a < ptr + cnt)) (E ptr 0 0 0) (cnt + 30) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagAllocSlotBodyMem w cnt ∧
        DiagAllocSlotPost cfg dataBits s0.mem [n, db, hdr, w, L, rw, j, sl, sO, cnt] s'.mem res)
      (54 + ((cnt + 1) * (w * 80 + 240) + 6)) :=
    fun {_ he' _ _ _ _ hc' hr' hl' hp'} ⟨ptr, hp0, hpL, hmf⟩ hct' =>
      (miniStateOk_seq (hPreLoop ptr) (miniStateOk_seq (hIter ptr hp0) (hRet ptr hp0)))
        he' hc' hr' hl' hp' ⟨hpL, hmf⟩ hct'
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [diagAllocSlotBodyTime]; omega :
      14 + (54 + ((cnt + 1) * (w * 80 + 240) + 6)) ≤ diagAllocSlotBodyTime w cnt)
    (miniStateOk_seq hAlloc hTail)) hext hc hrel hlen hpc ⟨rfl, hf0⟩ hcont
theorem dgCallAllocSlot_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {offAllocSlot offReadBEData : ℕ}
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAllocSlot cfg
      dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0)))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {Δ maxExtra maxTime maxΔ maxT : ℕ} (hAM : argsMemCost argEs + maxExtra + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + maxTime + 7 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧
      DiagAllocSlotPre cfg args ∧ diagAllocSlotMem (args.getD 3 0) (args.getD 9 0) ≤ maxExtra ∧
      diagAllocSlotTime (args.getD 3 0) (args.getD 9 0) ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + diagAllocSlotMem (args.getD 3 0) (args.getD 9 0) + 20 ≤
        cfg.maxMem ∧ (∀ s' retVal, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagAllocSlotPost cfg dataBits s.mem args s'.mem [retVal] → Q s')) :
    MiniStateOk lib (dgCall offAllocSlot iOut argEs) cfg dataBits witBits P Q maxT :=
  dgCallMem_ok hAlloc (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h01 _ ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, hm, harr⟩ =>
      ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, le_trans h01.1 hm, harr⟩)
    (fun _ _ _ _ _ _ hfpM0 hfr ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, hm, harr⟩ =>
      ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, ptr, ha, hr, hm,
        arrOk_frameDisj hfr (fun _ _ h => by omega) harr⟩)
    (by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩; rw [hr]; rfl)
    hAM hAT hP
/-! ### 12. `diagXorCommCheck` -/
def diagXorCommCheckBody (offAllocSlot : ℕ) : List MiniInstr :=
  let eSlot : MiniExpr 14 :=
    .bin .add (.bin .eq (.var 10) (.const 0)) (.bin .mul (.const 2) (.var 10))
  dgSeqs [ dgSets (K := 14) [(8, .const 1), (13, .bin .mul (.const 2) (.var 5)), (7, .const 0)],
    whileMini (((MiniExpr.bin .lt (.var 7) (.var 4) : MiniExpr 14)).compile 0) (dgSeqs
      [ dgCall offAllocSlot (9 : Fin 14)
        [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, .const 0, .const 0, .var 6],
      dgSet (10 : Fin 14)
        (.const 0), whileMini (((MiniExpr.bin .lt (.var 10)
          (.var 13) : MiniExpr 14)).compile 0) (dgSeqs [
        dgCall offAllocSlot (11 : Fin 14)
          [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, eSlot, .const 0, .var 6],
        dgSet (12 : Fin 14) (.const 0),
        dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11) (.var 12)))
          (.load (.bin .add (.var 9) (.var 12)))),
            dgSet (10 : Fin 14) (.bin .add (.var 10) (.const 1))]),
      dgSet (7 : Fin 14) (.bin .add (.var 7) (.const 1))]),
    seqMini ((MiniExpr.var 8 : MiniExpr 14).compile 0) freeFrameProg]
def diagXorCommCheckCode (offAllocSlot : ℕ) : List MiniInstr :=
  seqMini (allocFrameProg 7 14) (diagXorCommCheckBody offAllocSlot)
def diagXorCommBodyMem (w u L rw : ℕ) : ℕ :=
  u * ((2 * L + 1) * (diagAllocSlotMem w rw + rw * 120 + 220)) + 200
def diagXorCommBodyTime (w u L rw : ℕ) : ℕ :=
  (u + 1) * ((2 * L + 2) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) + 60) + 80
def diagXorCommMem (w u L rw : ℕ) : ℕ := 14 + 4 + 14 * 7 + diagXorCommBodyMem w u L rw
def diagXorCommTime (w u L rw : ℕ) : ℕ := 2 + 6 * 7 + diagXorCommBodyTime w u L rw
def diagXorCommEnv (n db hdr w u L rw j ok p1 k p2 d limK : ℕ) : Fin 14 → ℕ
  | ⟨0, _⟩ => n | ⟨1, _⟩ => db | ⟨2, _⟩ => hdr | ⟨3, _⟩ => w | ⟨4, _⟩ => u
  | ⟨5, _⟩ => L | ⟨6, _⟩ => rw | ⟨7, _⟩ => j | ⟨8, _⟩ => ok | ⟨9, _⟩ => p1
  | ⟨10, _⟩ => k | ⟨11, _⟩ => p2 | ⟨12, _⟩ => d | ⟨13, _⟩ => limK
def DiagXorCommPre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ n dataBase hdrBits w u L rowWords, args = [n, dataBase, hdrBits, w, u, L, rowWords] ∧
    1 ≤ w ∧ 2 ^ w < 2 ^ cfg.W ∧ dataBase + n ≤ cfg.M ∧
    1 ≤ L ∧ 4 * L < 2 ^ cfg.W ∧ 1 ≤ rowWords ∧ hdrBits + 4 * L * u * rowWords * w ≤ n
def DiagXorCommPost (dataBits : ℕ → Bool) (args res : List ℕ) : Prop :=
  ∃ n dataBase hdrBits w u L rowWords, args = [n, dataBase, hdrBits, w, u, L, rowWords] ∧
    let y : Fin n → Bool := fun j => dataBits (dataBase + j.val)
    let slotWord : Fin u → ℕ → ℕ → ℕ := fun j slot off =>
      readFinBE y w (hdrBits + ((j.val * (4 * L) + slot) * rowWords + off) * w)
    let copy1 : Fin u → Fin rowWords → ℕ := fun j d => slotWord j 0 d.val
    let copy2 : Fin u → Fin rowWords → ℕ := fun j d => slotWord j 1 d.val
    let sends : Fin u → Fin (2 * L - 1) → Fin rowWords → ℕ := fun j m d =>
      slotWord j (2 + 2 * m.val) d.val
    res = [if diagXorCommCheck copy1 copy2 sends then 1 else 0]
private theorem diagXC_inner_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {offAllocSlot : ℕ}
    {fp n db hdr w u L rw jv okv p1 : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hfpK : fp + 14 ≤ s0.mem.length) (hLW : 4 * L < 2 ^ cfg.W)
    (hs0Max : s0.mem.length + diagXorCommBodyMem w u L rw ≤ cfg.maxMem)
    (hj : jv < u) (hp1 : s0.mem.length ≤ p1)
    (hAlSl : ∀ {jv' sl Δ Δ' t} {iOut : Fin 14} {slE : MiniExpr 14} {P Q : MiniState → Prop},
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, jv', sl, 0, rw] →
      argsMemCost [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, slE, .const 0, .var 6] +
        diagAllocSlotMem w rw + 20 ≤ Δ' →
      argsTimeCost [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, slE, .const 0,
        .var 6] + diagAllocSlotTime w rw + 7 ≤ t →
      (∀ s, P s → ∃ env, MF cfg dataBits witBits Mut fp 14 s0 env vs cs Δ s ∧
        evalArgs cfg witBits s.mem env [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7,
          slE, .const 0, .var 6] = [n, db, hdr, w, L, rw, jv', sl, 0, rw] ∧
        slE.safe cfg witBits s.mem env ∧
        s.mem.length + argsMemCost [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, slE,
          .const 0, .var 6] + diagAllocSlotMem w rw + 20 ≤ cfg.maxMem ∧
        ∀ s' ptr, MF cfg dataBits witBits Mut fp 14 s0 (Function.update env iOut ptr) vs cs
            (Δ + Δ') s' →
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' → s.mem.length ≤ ptr →
          ArrOk cfg s'.mem ptr ((List.range rw).map (fun off =>
            readBigEndian w (fun i => if i < n then dataBits (db + i) else false)
              (hdr + ((jv' * (4 * L) + sl) * rw + off) * w))) → Q s') →
      Mk lib cfg dataBits witBits (dgCall offAllocSlot iOut [.var 0, .var 1, .var 2, .var 3,
        .var 5, .var 6, .var 7, slE, .const 0, .var 6]) P Q t)
    (hAllocPre : ∀ jv' sl, jv' < u → sl < 4 * L →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, jv', sl, 0, rw])
    (hokv : okv = if ∀ j', j' < jv → ∀ k, k < 2 * L → ∀ d, d < rw →
        readBigEndian w (fun i => if i < n then dataBits (db + i) else false)
          (hdr + ((j' * (4 * L) + (if k = 0 then 1 else 2 * k)) * rw + d) * w) =
        readBigEndian w (fun i => if i < n then dataBits (db + i) else false)
          (hdr + ((j' * (4 * L) + 0) * rw + d) * w) then 1 else 0) :
    let E := diagXorCommEnv n db hdr w u L rw
    let Mf := fun e d s => MF cfg dataBits witBits Mut fp 14 s0 e vs cs d s
    let sw : ℕ → ℕ → ℕ → ℕ := fun j sl off =>
      readBigEndian w (fun i => if i < n then dataBits (db + i) else false)
        (hdr + ((j * (4 * L) + sl) * rw + off) * w)
    let slArr : ℕ → ℕ → List ℕ := fun j sl => (List.range rw).map (sw j sl)
    let pred (jv' : ℕ) := ∀ k, k < 2 * L → ∀ d, d < rw →
      sw jv' (if k = 0 then 1 else 2 * k) d = sw jv' 0 d
    let iterJΔ := (2 * L + 1) * (diagAllocSlotMem w rw + rw * 120 + 220)
    let d1 := 48 + jv * iterJΔ + 18
    let iterKΔ := diagAllocSlotMem w rw + rw * 120 + 200
    let stepKT := diagAllocSlotTime w rw + (rw + 1) * 70 + 140
    let innerBody := dgSeqs [dgCall (K := 14) offAllocSlot 11 [.var 0, .var 1, .var 2, .var 3,
        .var 5, .var 6, .var 7,
        .bin .add (.bin .eq (.var 10) (.const 0)) (.bin .mul (.const 2) (.var 10)),
        .const 0, .var 6], dgSet (12 : Fin 14) (.const 0),
      dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11) (.var 12)))
        (.load (.bin .add (.var 9) (.var 12)))),
      dgSet (10 : Fin 14) (.bin .add (.var 10) (.const 1))]
    Mk lib cfg dataBits witBits
      (whileMini ((MiniExpr.bin .lt (.var 10) (.var 13) : MiniExpr 14).compile 0) innerBody)
      (fun s => ∃ p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧
        Mf (E jv okv p1 0 p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 100)) s)
      (fun s => ∃ okk p2 d, (okk = if ∀ j', j' < jv + 1 → pred j' then 1 else 0) ∧
        Mf (E jv okk p1 (2 * L) p2 d (2 * L))
          (d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18) s)
      ((2 * L + 1) * (stepKT + 11)) := by
  intro E Mf sw slArr pred iterJΔ d1 iterKΔ stepKT innerBody code
  let Mk := Mk lib cfg dataBits witBits
  have hslArrLen : ∀ jv' sl, (slArr jv' sl).length = rw := fun _ _ => by simp [slArr]
  have hjm : jv * iterJΔ + iterJΔ ≤ u * iterJΔ := by
    rw [show jv * iterJΔ + iterJΔ = (jv + 1) * iterJΔ by ring]
    exact Nat.mul_le_mul_right _ hj
  let d2 := d1 + (diagAllocSlotMem w rw + 100)
  let okK (kv : ℕ) := if okv = 1 ∧ ∀ k', k' < kv → ∀ d', d' < rw →
    sw jv (if k' = 0 then 1 else 2 * k') d' = sw jv 0 d' then 1 else 0
  let PK : ℕ → (Fin 14 → ℕ) → List ℕ → Prop := fun kv env m =>
    ∃ okk p2 d, env = E jv okk p1 kv p2 d (2 * L) ∧ ArrOk cfg m p1 (slArr jv 0) ∧ okk = okK kv
  refine (miniStateOk_mono (fun _ (h : ∃ p2 d, ArrOk cfg _ p1 (slArr jv 0) ∧
        Mf (E jv okv p1 0 p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 100)) _) =>
      let ⟨p2, d, ha, hmf⟩ := h
      ⟨_, ⟨okv, p2, d, rfl, ha,
          by dsimp only [okK]; rw [hokv]
             simp only [Nat.not_lt_zero, IsEmpty.forall_iff, imp_true_iff, and_true]
             exact ite_self01⟩,
        rfl, rfl, hmf⟩)
    (fun s ⟨_, ⟨okk, p2, d, he, _, hok⟩, _, _, hmf⟩ => (by
      subst he; refine ⟨okk, p2, d, ?_, by simpa only [Nat.sub_zero] using hmf⟩
      dsimp only [okK] at hok; rw [hok, hokv]
      have hiff : ((if ∀ j', j' < jv → pred j' then 1 else 0) = 1 ∧ pred jv) ↔
          ∀ j', j' < jv + 1 → pred j' := by
        constructor
        · rintro ⟨hP, hN⟩ j' hj'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
          · by_cases h : ∀ j', j' < jv → pred j'
            · exact h j' hlt
            · simp [h] at hP
          · exact hN
        · intro hA
          exact ⟨if_pos (fun j' hj' => hA j' (by omega)), hA jv (by omega)⟩
      exact if_congr hiff rfl rfl :
        ∃ okk p2 d, (okk = if ∀ j', j' < jv + 1 → pred j' then 1 else 0) ∧
          Mf (E jv okk p1 (2 * L) p2 d (2 * L))
            (d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18) s)) le_rfl
    (dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs) PK
      (idx := 10) (lim := 13) (body := innerBody) (startVal := 0) (limVal := 2 * L)
      (baseΔ := d2) (iterΔ := iterKΔ) (stepTime := stepKT) (maxIter := 2 * L)
      (maxTotalTime := (2 * L + 1) * (stepKT + 11)) (Nat.zero_le _) le_rfl
      (by dsimp only [diagXorCommBodyMem] at hs0Max
          have hm1 : diagAllocSlotMem w rw + 148 + (2 * L) * iterKΔ ≤ iterJΔ := by
            have ha := Nat.mul_le_mul_left (2 * L) (by dsimp only [iterKΔ]; omega :
              iterKΔ ≤ diagAllocSlotMem w rw + rw * 120 + 220)
            have hb : iterJΔ = (2 * L) * (diagAllocSlotMem w rw + rw * 120 + 220) +
                (diagAllocSlotMem w rw + rw * 120 + 220) := by dsimp only [iterJΔ]; ring
            omega
          dsimp only [d2, d1, iterJΔ] at *; simp only [Nat.sub_zero]; omega)
      (by exact Nat.mul_le_mul_left (2 * L + 1) (by omega))
      (fun _ _ _ _ ⟨okk, p2, d, hEq, ha, hok⟩ hfr =>
        ⟨okk, p2, d, hEq, arrOk_frame_above hfpK hp1 hfr ha, hok⟩) ?_))
  intro kv env hk _ _; let dk := d2 + kv * iterKΔ + 18
  let sl := (if kv = 0 then 1 else 0) + 2 * kv
  have hslEq : sl = if kv = 0 then 1 else 2 * kv := by dsimp only [sl]; split_ifs <;> omega
  have hslLt : sl < 4 * L := by rw [hslEq]; split_ifs <;> omega
  have hkm : kv * iterKΔ + iterKΔ ≤ (2 * L) * iterKΔ := by
    rw [show kv * iterKΔ + iterKΔ = (kv + 1) * iterKΔ by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hjm2 : d2 + (2 * L) * iterKΔ + 30 ≤ 48 + (jv + 1) * iterJΔ := by
    have h1 : jv * iterJΔ + iterJΔ = (jv + 1) * iterJΔ := by ring
    have ha := Nat.mul_le_mul_left (2 * L) (by dsimp only [iterKΔ]; omega :
      iterKΔ ≤ diagAllocSlotMem w rw + rw * 120 + 220)
    have hb : iterJΔ = (2 * L) * (diagAllocSlotMem w rw + rw * 120 + 220) +
        (diagAllocSlotMem w rw + rw * 120 + 220) := by dsimp only [iterJΔ]; ring
    dsimp only [d2, d1] at *; omega
  have hAlloc2 : Mk (dgCall offAllocSlot 11 [.var 0, .var 1, .var 2, .var 3, .var 5,
        .var 6, .var 7, .bin .add (.bin .eq (.var 10) (.const 0))
          (.bin .mul (.const 2) (.var 10)), .const 0, .var 6])
      (fun s => PK kv env s.mem ∧ Mf env dk s)
      (fun s => ∃ okk p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧
        ArrOk cfg s.mem p2 (slArr jv sl) ∧ s0.mem.length ≤ p2 ∧ okk = okK kv ∧
        Mf (E jv okk p1 kv p2 d (2 * L)) (dk + (diagAllocSlotMem w rw + 112)) s)
      (diagAllocSlotTime w rw + 53) :=
      hAlSl (Δ := dk) (Δ' := diagAllocSlotMem w rw + 112) (t := diagAllocSlotTime w rw + 53)
        (iOut := 11) (hAllocPre jv sl hj hslLt)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (fun s ⟨⟨okk, p2o, do_, hEq, ha1, hok⟩, hmf⟩ => by
        subst hEq
        have hSafeSlot : (MiniExpr.bin .add (.bin .eq (.var 10) (.const 0))
            (.bin .mul (.const 2) (.var 10))).safe cfg witBits s.mem
              (E jv okk p1 kv p2o do_ (2 * L)) :=
          ⟨oAd, ⟨oEq, trivial, cW0, trivial⟩, ⟨oMl, cW2, trivial, by
              change 2 * kv < 2 ^ cfg.W; exact lt_trans (by omega) hLW⟩,
            by change (if kv = 0 then 1 else 0) + 2 * kv < 2 ^ cfg.W
               exact lt_trans hslLt hLW⟩
        have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
        have hle : dk + (diagAllocSlotMem w rw + 112) ≤ d2 + (kv + 1) * iterKΔ := by
          dsimp only [dk]; rw [Nat.succ_mul]; dsimp only [iterKΔ]; omega
        refine ⟨_, hmf, rfl, hSafeSlot,
          by have hks : (kv + 1) * iterKΔ ≤ (2 * L) * iterKΔ := Nat.mul_le_mul_right _ hk
             have hju : (jv + 1) * iterJΔ ≤ u * iterJΔ := Nat.mul_le_mul_right _ hj
             have hzv : u * iterJΔ = u * ((2 * L + 1) *
               (diagAllocSlotMem w rw + rw * 120 + 220)) := rfl
             dsimp only [argsMemCost, MiniExpr.memCost, List.getD]; omega,
          fun _ ptr hf' hfr hmp harr => ?_⟩
        have heq' : Function.update (E jv okk p1 kv p2o do_ (2 * L)) 11 ptr =
            E jv okk p1 kv ptr do_ (2 * L) := by funext x; fin_cases x <;> rfl
        rw [heq'] at hf'
        exact ⟨okk, ptr, do_, arrOk_frame_above hfpK hp1 hfr ha1, harr,
          le_trans hmf.2.1.1 hmp, hok, hf'⟩)
  have hSetD0 : Mk (dgSet 12 (.const 0))
      (fun s => ∃ okk p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧
        ArrOk cfg s.mem p2 (slArr jv sl) ∧ s0.mem.length ≤ p2 ∧ okk = okK kv ∧
        Mf (E jv okk p1 kv p2 d (2 * L)) (dk + (diagAllocSlotMem w rw + 112)) s)
      (fun s => ∃ okk p2, ArrOk cfg s.mem p1 (slArr jv 0) ∧
        ArrOk cfg s.mem p2 (slArr jv sl) ∧ s0.mem.length ≤ p2 ∧ okk = okK kv ∧
        Mf (E jv okk p1 kv p2 0 (2 * L)) (dk + (diagAllocSlotMem w rw + 124)) s) 6 :=
    dgSet_ok (i := (12 : Fin 14)) (e := .const 0) (Δ := dk + (diagAllocSlotMem w rw + 112))
      (Δ' := 12) (maxT := 6) (by decide) (by decide)
      (fun _ ⟨okk, p2, d, ha1, ha2, hp2, hok, hmf⟩ => by
      have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
      have hle2 : dk + (diagAllocSlotMem w rw + 112) + 20 ≤ d2 + (kv + 1) * iterKΔ := by
        dsimp only [dk]; rw [Nat.succ_mul]; dsimp only [iterKΔ]; omega
      have hks : (kv + 1) * iterKΔ ≤ (2 * L) * iterKΔ := Nat.mul_le_mul_right _ hk
      have hju : (jv + 1) * iterJΔ ≤ u * iterJΔ := Nat.mul_le_mul_right _ hj
      have hzv : u * iterJΔ = u * ((2 * L + 1) *
        (diagAllocSlotMem w rw + rw * 120 + 220)) := rfl
      refine ⟨_, hmf, cW (by decide), by dsimp only [MiniExpr.memCost]; omega,
        fun _ hf' hfr => ?_⟩
      have heq : Function.update (E jv okk p1 kv p2 d (2 * L)) 12 0 =
          E jv okk p1 kv p2 0 (2 * L) := by funext x; fin_cases x <;> rfl
      dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
      exact ⟨okk, p2, arrOk_frame_above hfpK hp1 hfr ha1, arrOk_frame_above hfpK hp2 hfr ha2,
        hp2, hok, mutFrameInv_mono_delta (le_of_eq (by ring)) hf'⟩)
  have hLoopD : ∀ okk p2, s0.mem.length ≤ p2 → okk = okK kv →
      Mk (dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11) (.var 12)))
          (.load (.bin .add (.var 9) (.var 12)))))
        (fun s => ArrOk cfg s.mem p1 (slArr jv 0) ∧ ArrOk cfg s.mem p2 (slArr jv sl) ∧
          Mf (E jv okk p1 kv p2 0 (2 * L)) (dk + (diagAllocSlotMem w rw + 124)) s)
        (fun s => ∃ ok', ArrOk cfg s.mem p1 (slArr jv 0) ∧
          (ok' = if okk = 1 ∧ ∀ dt, dt < rw → sw jv sl dt = sw jv 0 dt then 1 else 0) ∧
          Mf (E jv ok' p1 kv p2 rw (2 * L))
            (dk + (diagAllocSlotMem w rw + 124) + rw * 120 + 18) s) ((rw + 1) * 70) := by
    intro okk p2 hp2 hok
    let P : List ℕ → (Fin 14 → ℕ) → Prop := fun m env0 =>
      ArrOk cfg m p1 (slArr jv 0) ∧ ArrOk cfg m p2 (slArr jv sl) ∧ env0 9 = p1 ∧
        env0 11 = p2 ∧ env0 = E jv okk p1 kv p2 0 (2 * L)
    open Classical in
    have hLP : Mk (dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11)
          (.var 12))) (.load (.bin .add (.var 9) (.var 12)))))
        (fun s => ∃ env0, P s.mem env0 ∧ env0 6 = rw ∧ env0 12 = 0 ∧ env0 8 < 2 ∧
          Mf env0 (dk + (diagAllocSlotMem w rw + 124)) s)
        (fun s => ∃ env0 env1, P s.mem env0 ∧ (∀ k, k ≠ 8 → k ≠ 12 → env1 k = env0 k) ∧
          env1 6 = rw ∧ env1 12 = rw ∧
          (env1 8 = if env0 8 = 1 ∧ ∀ t, 0 ≤ t → t < rw → sw jv sl t = sw jv 0 t then 1
            else 0) ∧
          Mf env1 (dk + (diagAllocSlotMem w rw + 124) + (rw - 0) * 120 + 18) s)
        ((rw + 1) * 70) := by
      intro code'
      exact miniStateOk_mono (fun _ h => h)
        (fun _ ⟨e0, e1, hP, hro, h6, h12, h8, hmf⟩ =>
          ⟨e0, e1, hP, hro, h6, h12, by rw [h8]; split_ifs <;> rfl, hmf⟩) le_rfl
        (dgProdLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
         (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
         (okIdx := 8) (idx := 12) (limIdx := 6)
         (predE := .bin .eq (.load (.bin .add (.var 11) (.var 12)))
           (.load (.bin .add (.var 9) (.var 12)))) (by decide) (by decide) (by decide)
         (P := P) (test := fun _ _ dt => sw jv sl dt = sw jv 0 dt) (startVal := 0)
         (limVal := rw) (baseΔ := dk + (diagAllocSlotMem w rw + 124)) (iterΔ := 120)
         (stepTime := 55) (maxIter := rw) (maxTotalTime := (rw + 1) * 70)
         (Nat.zero_le _) le_rfl (by decide) (by decide)
         (Nat.mul_le_mul_left (rw + 1) (by omega))
         (by dsimp only [diagXorCommBodyMem] at hs0Max
             have hle3 : dk + (diagAllocSlotMem w rw + 124) + rw * 120 + 30 ≤
                 d2 + (kv + 1) * iterKΔ := by
               dsimp only [dk]; rw [Nat.succ_mul]; dsimp only [iterKΔ]; omega
             have hks : (kv + 1) * iterKΔ ≤ (2 * L) * iterKΔ := Nat.mul_le_mul_right _ hk
             have hju : (jv + 1) * iterJΔ ≤ u * iterJΔ := Nat.mul_le_mul_right _ hj
             have hzv : u * iterJΔ = u * ((2 * L + 1) *
               (diagAllocSlotMem w rw + rw * 120 + 220)) := rfl
             omega)
         (fun _ _ _ ⟨ha1, ha2, h9, h11, he0⟩ hfr =>
           ⟨arrOk_frame_above hfpK hp1 hfr ha1, arrOk_frame_above hfpK hp2 hfr ha2,
             h9, h11, he0⟩)
         (fun _ _ _ _ _ _ _ _ => Iff.rfl)
         (fun s env _ dt hdt ⟨ha1, ha2, h9, h11, _⟩ _ hidx _ hro => by
           have he9 : env 9 = p1 := (hro 9 (by decide) (by decide)).trans h9
           have he11 : env 11 = p2 := (hro 11 (by decide) (by decide)).trans h11
           have ha1L : p1 + rw ≤ s.mem.length := by simpa [hslArrLen] using ha1.1
           have ha2L : p2 + rw ≤ s.mem.length := by simpa [hslArrLen] using ha2.1
           have hw1' : p1 + rw < 2 ^ cfg.W := by simpa [hslArrLen] using ha1.2.1
           have hw2' : p2 + rw < 2 ^ cfg.W := by simpa [hslArrLen] using ha2.2.1
           have g1 := ha1.2.2 dt (by rw [hslArrLen]; exact hdt)
           have g2 := ha2.2.2 dt (by rw [hslArrLen]; exact hdt)
           refine ⟨⟨oEq,
             ⟨⟨oAd, trivial, trivial, by
                 dsimp only [MiniBinSafe, MiniExpr.eval]; rw [hidx, he11]
                 exact lt_of_le_of_lt (by omega) hw2'⟩,
               by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, he11]; omega,
               by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, he11, Nat.zero_add]
                  exact g2.1⟩,
             ⟨⟨oAd, trivial, trivial, by
                 dsimp only [MiniBinSafe, MiniExpr.eval]; rw [hidx, he9]
                 exact lt_of_le_of_lt (by omega) hw1'⟩,
               by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, he9]; omega,
               by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, he9, Nat.zero_add]
                  exact g1.1⟩,
             trivial⟩, ?_⟩
           simp only [MiniExpr.eval, miniBinEval, hidx, he11, he9, Nat.zero_add,
             g2.2.1, g1.2.1, slArr, List.getElem_map, List.getElem_range]))
    intro code'
    refine miniStateOk_mono (fun _ ⟨ha1, ha2, hmf⟩ => ⟨_, ⟨ha1, ha2, rfl, rfl, rfl⟩, rfl, rfl,
        by change okk < 2; dsimp only [okK] at hok; rw [hok]; split_ifs <;> decide, hmf⟩)
      (fun _ ⟨env0, env1, ⟨ha1, _, _, _, he0⟩, hro, _, hidxEq, h8, hmf⟩ => by
        subst he0
        have heq : env1 = E jv (env1 8) p1 kv p2 rw (2 * L) := by
          funext x
          by_cases h8x : x = 8
          · subst h8x; rfl
          · by_cases h12x : x = 12
            · subst h12x; exact hidxEq
            · rw [hro x h8x h12x]
              fin_cases x <;> first | exact absurd rfl h8x | exact absurd rfl h12x | rfl
        exact ⟨env1 8, ha1, by
          have hiff : (E jv okk p1 kv p2 0 (2 * L) 8 = 1 ∧
                ∀ t, 0 ≤ t → t < rw → sw jv sl t = sw jv 0 t) ↔
              (okk = 1 ∧ ∀ dt, dt < rw → sw jv sl dt = sw jv 0 dt) :=
            ⟨fun ⟨a, b⟩ => ⟨a, fun dt hdt => b dt (Nat.zero_le _) hdt⟩,
             fun ⟨a, b⟩ => ⟨a, fun dt _ hdt => b dt hdt⟩⟩
          rw [h8]; exact ite_congr_dec hiff, heq ▸ hmf⟩) le_rfl hLP
  have hIncK : ∀ okk p2, okk = okK kv → Mk (dgSet (K := 14) 10 (.bin .add (.var 10) (.const 1)))
        (fun s => ∃ ok', ArrOk cfg s.mem p1 (slArr jv 0) ∧
          (ok' = if okk = 1 ∧ ∀ dt, dt < rw → sw jv sl dt = sw jv 0 dt then 1 else 0) ∧
          Mf (E jv ok' p1 kv p2 rw (2 * L))
            (dk + (diagAllocSlotMem w rw + 124) + rw * 120 + 18) s)
        (fun s => ∃ env', PK (kv + 1) env' s.mem ∧ env' 13 = 2 * L ∧
          env' 10 = 0 + (kv + 1) ∧ Mf env' (d2 + (kv + 1) * iterKΔ) s) 11 := by
    intro okk p2 hokk
    have hΔK : diagAllocSlotMem w rw + 142 + rw * 120 + 18 + 22 ≤ iterKΔ := by
      dsimp only [iterKΔ]; omega
    intro code'
    exact dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
      (i := (10 : Fin 14)) (e := .bin .add (.var 10) (.const 1))
      (Δ := dk + (diagAllocSlotMem w rw + 124) + rw * 120 + 18)
      (Δ' := iterKΔ - (diagAllocSlotMem w rw + 142 + rw * 120 + 18)) (maxT := 11)
      (P := fun s => ∃ ok', ArrOk cfg s.mem p1 (slArr jv 0) ∧
        (ok' = if okk = 1 ∧ ∀ dt, dt < rw → sw jv sl dt = sw jv 0 dt then 1 else 0) ∧
        Mf (E jv ok' p1 kv p2 rw (2 * L))
          (dk + (diagAllocSlotMem w rw + 124) + rw * 120 + 18) s)
      (Q := fun s => ∃ env', PK (kv + 1) env' s.mem ∧ env' 13 = 2 * L ∧
        env' 10 = 0 + (kv + 1) ∧ Mf env' (d2 + (kv + 1) * iterKΔ) s)
      (by dsimp only [MiniExpr.memCost]; omega) (by decide) (fun s ⟨ok', ha1, hok', hmf⟩ => by
        have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
        have hkm' : (kv + 1) * iterKΔ = kv * iterKΔ + iterKΔ := by ring
        refine ⟨_, hmf, ⟨oAd, trivial, cW (by decide),
            by change kv + 1 < 2 ^ cfg.W; exact lt_trans (by omega) hLW⟩,
          by have hks : (kv + 1) * iterKΔ ≤ (2 * L) * iterKΔ := Nat.mul_le_mul_right _ hk
             have hju : (jv + 1) * iterJΔ ≤ u * iterJΔ := Nat.mul_le_mul_right _ hj
             have hzv : u * iterJΔ = u * ((2 * L + 1) *
               (diagAllocSlotMem w rw + rw * 120 + 220)) := rfl
             dsimp only [MiniExpr.memCost, dk] at *; omega, fun _ hf' hfr => ?_⟩
        have heq : Function.update (E jv ok' p1 kv p2 rw (2 * L)) 10 (kv + 1) =
            E jv ok' p1 (kv + 1) p2 rw (2 * L) := by funext x; fin_cases x <;> rfl
        rw [show (MiniExpr.bin .add (.var 10) (.const 1)).eval cfg witBits s.mem
          (E jv ok' p1 kv p2 rw (2 * L)) = kv + 1 from rfl, heq] at hf'
        have hIte : ∀ {P : Prop} [Decidable P], (if P then 1 else 0) = 1 ↔ P := fun {P} => by
          by_cases h : P <;> simp [h]
        have hokFinal : ok' = okK (kv + 1) := by
          dsimp only [okK] at hokk ⊢; rw [hok', hokk]; simp only [hIte]
          split_ifs with h1 h2 h2
          · rfl
          · exact False.elim (h2 ⟨h1.1.1, fun k' hk' => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
              · exact h1.1.2 k' hlt
              · simpa [hslEq] using h1.2⟩)
          · exact False.elim (h1 ⟨⟨h2.1, fun k' hk' => h2.2 k' (by omega)⟩,
              by simpa [hslEq] using h2.2 kv (by omega)⟩)
          · rfl
        exact ⟨_, ⟨ok', p2, rw, rfl, arrOk_frame_above hfpK hp1 hfr ha1, hokFinal⟩, rfl,
          (Nat.zero_add _).symm, mutFrameInv_mono_delta (by dsimp only [dk]; omega) hf'⟩)
  intro code'
  exact mOkT (show (diagAllocSlotTime w rw + 53) + (6 + ((rw + 1) * 70 + 11)) ≤ stepKT by
      dsimp only [stepKT]; omega)
    (miniStateOk_seq hAlloc2 (miniStateOk_seq hSetD0
      (fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨okk, p2, ha1, ha2, hp2, hokk, hmf⟩ hct' =>
        (miniStateOk_seq (hLoopD okk p2 hp2 hokk) (hIncK okk p2 hokk))
          he' hc' hr' hl' hp' ⟨ha1, ha2, hmf⟩ hct')))
theorem diagXorCommCheck_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {offAllocSlot : ℕ} {offReadBEData : ℕ}
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAllocSlot cfg
      dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagXorCommCheckCode offAllocSlot) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagXorCommPre cfg args ∧ s.mem.length +
            diagXorCommMem (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0) +
            4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length ≤ s.mem.length +
            diagXorCommMem (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagXorCommPost dataBits args res) (fun _ =>
          diagXorCommTime (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 6 0)) := by
  refine dgSub_execOk (PreMem := fun _ a => DiagXorCommPre cfg a)
    (PostMem := fun _ a _ res => DiagXorCommPost dataBits a res)
    (fun _ a ⟨_, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
    (fun a => diagXorCommBodyMem (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0))
    (fun a => diagXorCommBodyTime (a.getD 3 0) (a.getD 4 0) (a.getD 5 0) (a.getD 6 0)) ?_
  intro Mut args vs cs fp s0 _ _ hfpK hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, _, ⟨n, db, hdr, w, u, L, rw, hArgs, hw1, hwW, hdbM, hL1, hLW, hrw1, hBit⟩,
      hs0Max⟩ hcont
  subst ms0; subst hArgs
  change s0.mem.length + diagXorCommBodyMem w u L rw ≤ cfg.maxMem at hs0Max
  let E := diagXorCommEnv n db hdr w u L rw
  let Mf := fun e d s => MF cfg dataBits witBits Mut fp 14 s0 e vs cs d s
  let Mk := Mk lib cfg dataBits witBits
  let sw : ℕ → ℕ → ℕ → ℕ := fun j sl off =>
    readBigEndian w (fun i => if i < n then dataBits (db + i) else false)
      (hdr + ((j * (4 * L) + sl) * rw + off) * w)
  let slArr : ℕ → ℕ → List ℕ := fun j sl => (List.range rw).map (sw j sl)
  let pred (jv : ℕ) := ∀ k, k < 2 * L → ∀ d, d < rw →
    sw jv (if k = 0 then 1 else 2 * k) d = sw jv 0 d
  have hslArrLen : ∀ jv sl, (slArr jv sl).length = rw := fun _ _ => by simp [slArr]
  have hAllocPre : ∀ jv sl, jv < u → sl < 4 * L →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, jv, sl, 0, rw] := fun jv sl hj hsl => by
    refine ⟨n, db, hdr, w, L, rw, jv, sl, 0, rw, rfl, hw1, hwW, hdbM, hL1, hLW, hrw1, ?_⟩
    have h1 : (jv * (4 * L) + sl) * rw + (0 + rw) ≤ (jv + 1) * (4 * L) * rw := by
      have : jv * (4 * L) + sl + 1 ≤ (jv + 1) * (4 * L) := by nlinarith
      nlinarith
    have h2 : (jv + 1) * (4 * L) * rw * w ≤ 4 * L * u * rw * w := by
      have h0 : (jv + 1) * (4 * L) ≤ 4 * L * u := by
        rw [Nat.mul_comm (jv + 1)]; exact Nat.mul_le_mul_left _ hj
      exact Nat.mul_le_mul_right w (Nat.mul_le_mul_right rw h0)
    have h1w := Nat.mul_le_mul_right w h1; omega
  have hAlSl : ∀ {jv sl Δ Δ' t} {iOut : Fin 14} {slE : MiniExpr 14} {P Q : MiniState → Prop},
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, jv, sl, 0, rw] →
      argsMemCost [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, slE, .const 0, .var 6] +
        diagAllocSlotMem w rw + 20 ≤ Δ' →
      argsTimeCost [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7, slE, .const 0,
        .var 6] + diagAllocSlotTime w rw + 7 ≤ t →
      (∀ s, P s → ∃ env, Mf env Δ s ∧ evalArgs cfg witBits s.mem env [.var 0, .var 1, .var 2,
          .var 3, .var 5, .var 6, .var 7, slE, .const 0, .var 6] = [n, db, hdr, w, L, rw, jv, sl,
            0, rw] ∧
        slE.safe cfg witBits s.mem env ∧ s.mem.length + argsMemCost [.var 0, .var 1, .var 2,
          .var 3, .var 5, .var 6, .var 7, slE, .const 0,
            .var 6] + diagAllocSlotMem w rw + 20 ≤ cfg.maxMem ∧
        ∀ s' ptr, Mf (Function.update env iOut ptr) (Δ + Δ') s' →
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s' → s.mem.length ≤ ptr →
          ArrOk cfg s'.mem ptr (slArr jv sl) → Q s') →
      Mk (dgCall offAllocSlot iOut [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7,
        slE, .const 0, .var 6]) P Q t :=
    fun hPre hM hT hP => dgCallAllocSlot_ok hAlloc hM hT (fun s hp => by
      obtain ⟨env, hmf, ha, hSf, hMx, hq⟩ := hP s hp
      refine ⟨_, hmf, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hSf, cW0,
        trivial, trivial⟩, by rw [ha]; exact hPre,
        by rw [ha]; exact le_rfl, by rw [ha]; exact le_rfl,
        by rw [ha]; exact hMx, fun s' ptr hf' hfr ⟨_, _, _, _, _, _, _, _, _, _, ptr', hE, hR, hmp,
          harr⟩ => by rw [ha] at hE; cases hE; cases hR
                      exact hq s' ptr hf' hfr hmp (by simpa only [Nat.zero_add] using harr)⟩)
  have hInit : Mk (dgSets [(8, .const 1), (13, .bin .mul (.const 2) (.var 5)), (7, .const 0)])
      (fun s => s = s0 ∧ Mf (fun i : Fin 14 => [n, db, hdr, w, u, L, rw].getD i.1 0) 0 s)
      (fun s => Mf (E 0 1 0 0 0 0 (2 * L)) 48 s) 24 :=
    miniStateOk_mono (fun _ h => h.2) (fun _ h => h) le_rfl
      (dgSetsPure_ok [(8, .const 1), (13, .bin .mul (.const 2) (.var 5)), (7, .const 0)]
        (by decide) (by decide) (by
          change s0.mem.length + diagXorCommBodyMem w u L rw ≤ cfg.maxMem at hs0Max
          dsimp only [diagXorCommBodyMem, dgSetsMem, MiniExpr.memCost] at hs0Max ⊢; omega)
        (fun _ _ => by
          refine dgSc (env' := E 0 1 0 0 0 0 0) (cW (by decide))
            (by funext x; fin_cases x <;> rfl) ?_
          refine dgSc (env' := E 0 1 0 0 0 0 (2 * L)) ⟨oMl, cW (by decide), trivial,
            lt_of_le_of_lt (by omega : 2 * L ≤ 4 * L) hLW⟩ (by funext x; fin_cases x <;> rfl) ?_
          refine dgSc (env' := E 0 1 0 0 0 0 (2 * L)) (cW (by decide))
            (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩))
  let iterJΔ := (2 * L + 1) * (diagAllocSlotMem w rw + rw * 120 + 220)
  let stepJT := (2 * L + 2) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) + 40
  let PJ : ℕ → (Fin 14 → ℕ) → List ℕ → Prop := fun jv env _ =>
    ∃ okv p1 k p2 d, env = E jv okv p1 k p2 d (2 * L) ∧
      (okv = if ∀ j', j' < jv → pred j' then 1 else 0)
  have hOuter : MiniStateOk lib
      (whileMini ((MiniExpr.bin .lt (.var 7) (.var 4) : MiniExpr 14).compile 0) (dgSeqs [
        dgCall offAllocSlot (9 : Fin 14) [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7,
          .const 0, .const 0, .var 6], dgSet (10 : Fin 14) (.const 0),
        whileMini ((MiniExpr.bin .lt (.var 10) (.var 13) : MiniExpr 14).compile 0) (dgSeqs [
          dgCall offAllocSlot (11 : Fin 14) [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6, .var 7,
            .bin .add (.bin .eq (.var 10) (.const 0)) (.bin .mul (.const 2) (.var 10)),
            .const 0, .var 6], dgSet (12 : Fin 14) (.const 0),
          dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11) (.var 12)))
            (.load (.bin .add (.var 9) (.var 12)))),
          dgSet (10 : Fin 14) (.bin .add (.var 10) (.const 1))]),
        dgSet (7 : Fin 14) (.bin .add (.var 7) (.const 1))])) cfg dataBits witBits
      (fun s => Mf (E 0 1 0 0 0 0 (2 * L)) 48 s)
      (fun s => ∃ env, (env 8 = if ∀ j', j' < u → pred j' then 1 else 0) ∧
        Mf env (48 + u * iterJΔ + 18) s) ((u + 1) * (stepJT + 20)) := by
    refine miniStateOk_mono (fun _ hmf => ⟨_, ⟨1, 0, 0, 0, 0, rfl, by simp⟩, rfl, rfl, hmf⟩)
      (fun _ ⟨_, ⟨okv, _, _, _, _, rfl, h8⟩, _, _, hmf⟩ => ⟨_, h8, hmf⟩) le_rfl
      (dgCountedLoop_ok PJ (idx := 7) (lim := 4) (startVal := 0) (limVal := u) (baseΔ := 48)
        (iterΔ := iterJΔ) (stepTime := stepJT) (maxIter := u) (Nat.zero_le _) le_rfl
        (by dsimp only [diagXorCommBodyMem, iterJΔ] at hs0Max ⊢; simp only [Nat.sub_zero]; omega)
        (by apply Nat.mul_le_mul_left; omega) (fun _ _ _ _ hp _ => hp) ?_)
    intro jv env hj _ _; let d1 := 48 + jv * iterJΔ + 18
    have hjm : jv * iterJΔ + iterJΔ ≤ u * iterJΔ := by
      rw [show jv * iterJΔ + iterJΔ = (jv + 1) * iterJΔ by ring]
      exact Nat.mul_le_mul_right _ hj
    have hAlloc1 : Mk (dgCall offAllocSlot 9 [.var 0, .var 1, .var 2, .var 3, .var 5, .var 6,
          .var 7, .const 0, .const 0, .var 6]) (fun s => PJ jv env s.mem ∧ Mf env d1 s)
        (fun s => ∃ okv p1 k p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧ s0.mem.length ≤ p1 ∧
          (okv = if ∀ j', j' < jv → pred j' then 1 else 0) ∧
          Mf (E jv okv p1 k p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 88)) s)
        (diagAllocSlotTime w rw + 41) := hAlSl (Δ := d1) (Δ' := diagAllocSlotMem w rw + 88)
        (t := diagAllocSlotTime w rw + 41) (hAllocPre jv 0 hj (by omega))
        (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
        (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
        (fun s ⟨⟨okv, p1o, ko, p2o, do_, hEq, h8⟩, hmf⟩ => by
          subst hEq; have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
          have hle : diagAllocSlotMem w rw + 106 ≤ iterJΔ := by
            have h1 := Nat.mul_le_mul_right (diagAllocSlotMem w rw + rw * 120 + 220)
              (by omega : 1 ≤ 2 * L + 1)
            dsimp only [iterJΔ]; rw [Nat.one_mul] at h1; omega
          refine ⟨_, hmf, rfl, cW0,
            by dsimp only [argsMemCost, MiniExpr.memCost, List.getD, d1, iterJΔ] at *; omega,
            fun _ ptr hf' _ hmp harr => ?_⟩
          have heq' : Function.update (E jv okv p1o ko p2o do_ (2 * L)) 9 ptr =
              E jv okv ptr ko p2o do_ (2 * L) := by funext x; fin_cases x <;> rfl
          rw [heq'] at hf'; exact ⟨okv, ptr, ko, p2o, do_, harr, le_trans hmf.2.1.1 hmp, h8, hf'⟩)
    have hSetK0 : Mk (dgSet 10 (.const 0))
        (fun s => ∃ okv p1 k p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧ s0.mem.length ≤ p1 ∧
          (okv = if ∀ j', j' < jv → pred j' then 1 else 0) ∧
          Mf (E jv okv p1 k p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 88)) s)
        (fun s => ∃ okv p1 p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧ s0.mem.length ≤ p1 ∧
          (okv = if ∀ j', j' < jv → pred j' then 1 else 0) ∧
          Mf (E jv okv p1 0 p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 100)) s) 6 :=
      dgSet_ok (K := 14) (Δ := d1 + (diagAllocSlotMem w rw + 88)) (Δ' := 12) (maxT := 6)
        (by decide) (by decide) (fun _ ⟨okv, p1, k, p2, d, ha, hp1, h8, hmf⟩ => by
        have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
        have hle : diagAllocSlotMem w rw + 114 ≤ iterJΔ := by
          have h1 := Nat.mul_le_mul_right (diagAllocSlotMem w rw + rw * 120 + 220)
            (by omega : 1 ≤ 2 * L + 1)
          dsimp only [iterJΔ]; rw [Nat.one_mul] at h1; omega
        refine ⟨_, hmf, cW (by decide), by dsimp only [d1, iterJΔ, MiniExpr.memCost] at *; omega,
          fun _ hf' hfr => ?_⟩
        have heq : Function.update (E jv okv p1 k p2 d (2 * L)) 10 0 =
            E jv okv p1 0 p2 d (2 * L) := by funext x; fin_cases x <;> rfl
        dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
        exact ⟨okv, p1, p2, d, arrOk_frame_above hfpK hp1 hfr ha, hp1, h8,
          mutFrameInv_mono_delta (by omega) hf'⟩)
    let iterKΔ := diagAllocSlotMem w rw + rw * 120 + 200
    let stepKT := diagAllocSlotTime w rw + (rw + 1) * 70 + 140
    let innerBody := dgSeqs [dgCall (K := 14) offAllocSlot 11 [.var 0, .var 1, .var 2, .var 3,
        .var 5, .var 6, .var 7,
        .bin .add (.bin .eq (.var 10) (.const 0)) (.bin .mul (.const 2) (.var 10)),
        .const 0, .var 6], dgSet (12 : Fin 14) (.const 0),
      dgProdLoopCode (K := 14) 8 12 6 (.bin .eq (.load (.bin .add (.var 11) (.var 12)))
        (.load (.bin .add (.var 9) (.var 12)))),
      dgSet (10 : Fin 14) (.bin .add (.var 10) (.const 1))]
    have hInner : ∀ okv p1, s0.mem.length ≤ p1 → (okv = if ∀ j', j' < jv → pred j' then 1 else 0) →
        Mk (whileMini ((MiniExpr.bin .lt (.var 10) (.var 13) : MiniExpr 14).compile 0) innerBody)
          (fun s => ∃ p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧
            Mf (E jv okv p1 0 p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 100)) s)
          (fun s => ∃ okk p2 d, (okk = if ∀ j', j' < jv + 1 → pred j' then 1 else 0) ∧
            Mf (E jv okk p1 (2 * L) p2 d (2 * L))
              (d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18) s)
          ((2 * L + 1) * (stepKT + 11)) := fun _ _ hp1 hokv =>
      diagXC_inner_ok hfpK hLW hs0Max hj hp1 hAlSl hAllocPre hokv
    have hIncJ : Mk (dgSet (K := 14) 7 (.bin .add (.var 7) (.const 1)))
        (fun s => ∃ okk p1 p2 d, (okk = if ∀ j', j' < jv + 1 → pred j' then 1 else 0) ∧
          Mf (E jv okk p1 (2 * L) p2 d (2 * L))
            (d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18) s)
        (fun s => ∃ env', PJ (jv + 1) env' s.mem ∧ env' 4 = u ∧ env' 7 = 0 + (jv + 1) ∧
          Mf env' (48 + (jv + 1) * iterJΔ) s) 11 := by
      have hΔJ : diagAllocSlotMem w rw + 118 + (2 * L) * iterKΔ + 18 + 22 ≤ iterJΔ := by
        have ha := Nat.mul_le_mul_left (2 * L) (by dsimp only [iterKΔ]; omega :
          iterKΔ ≤ diagAllocSlotMem w rw + rw * 120 + 220)
        have hb : iterJΔ = (2 * L) * (diagAllocSlotMem w rw + rw * 120 + 220) +
            (diagAllocSlotMem w rw + rw * 120 + 220) := by dsimp only [iterJΔ]; ring
        omega
      intro code'
      exact dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs) (cs := cs)
        (i := (7 : Fin 14)) (e := .bin .add (.var 7) (.const 1))
        (Δ := d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18)
        (Δ' := iterJΔ - (diagAllocSlotMem w rw + 118 + (2 * L) * iterKΔ + 18)) (maxT := 11)
        (P := fun s => ∃ okk p1 p2 d, (okk = if ∀ j', j' < jv + 1 → pred j' then 1 else 0) ∧
          Mf (E jv okk p1 (2 * L) p2 d (2 * L))
            (d1 + (diagAllocSlotMem w rw + 100) + (2 * L) * iterKΔ + 18) s)
        (Q := fun s => ∃ env', PJ (jv + 1) env' s.mem ∧ env' 4 = u ∧ env' 7 = 0 + (jv + 1) ∧
          Mf env' (48 + (jv + 1) * iterJΔ) s)
        (by dsimp only [MiniExpr.memCost]; omega) (by decide)
        (fun s ⟨okk, p1, p2, d, hokk, hmf⟩ => by
          have huN : u ≤ n := by
            have := Nat.le_mul_of_pos_left u (by omega : 0 < 4 * L)
            have := Nat.le_mul_of_pos_right (4 * L * u) hrw1
            have := Nat.le_mul_of_pos_right (4 * L * u * rw) hw1; omega
          have hj1 : jv + 1 < 2 ^ cfg.W := lt_of_le_of_lt hj
            (lt_of_le_of_lt huN (lt_of_le_of_lt (by omega) cfg.hMW))
          have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
          have hjm' : (jv + 1) * iterJΔ = jv * iterJΔ + iterJΔ := by ring
          refine ⟨_, hmf, ⟨oAd, trivial, cW (by decide), hj1⟩,
            by have hju : (jv + 1) * iterJΔ ≤ u * iterJΔ := Nat.mul_le_mul_right _ hj
               have hzv : u * iterJΔ = u * ((2 * L + 1) *
                 (diagAllocSlotMem w rw + rw * 120 + 220)) := rfl
               dsimp only [MiniExpr.memCost, d1] at *; omega, fun _ hf' _ => ?_⟩
          have heq : Function.update (E jv okk p1 (2 * L) p2 d (2 * L)) 7 (jv + 1) =
              E (jv + 1) okk p1 (2 * L) p2 d (2 * L) := by funext x; fin_cases x <;> rfl
          rw [show (MiniExpr.bin .add (.var 7) (.const 1)).eval cfg witBits s.mem
            (E jv okk p1 (2 * L) p2 d (2 * L)) = jv + 1 from rfl, heq] at hf'
          exact ⟨_, ⟨okk, p1, 2 * L, p2, d, rfl, hokk⟩, rfl, (Nat.zero_add _).symm,
            mutFrameInv_mono_delta (by dsimp only [d1]; omega) hf'⟩)
    have hInnerTail : Mk (seqMini
          (whileMini ((MiniExpr.bin .lt (.var 10) (.var 13) : MiniExpr 14).compile 0) innerBody)
          (dgSet (K := 14) 7 (.bin .add (.var 7) (.const 1))))
        (fun s => ∃ okv p1 p2 d, ArrOk cfg s.mem p1 (slArr jv 0) ∧ s0.mem.length ≤ p1 ∧
          (okv = if ∀ j', j' < jv → pred j' then 1 else 0) ∧
          Mf (E jv okv p1 0 p2 d (2 * L)) (d1 + (diagAllocSlotMem w rw + 100)) s)
        (fun s => ∃ env', PJ (jv + 1) env' s.mem ∧ env' 4 = u ∧ env' 7 = 0 + (jv + 1) ∧
          Mf env' (48 + (jv + 1) * iterJΔ) s)
        ((2 * L + 1) * (stepKT + 11) + 11) :=
      fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨okv, p1, p2, d, ha, hp1, hokv, hmf⟩ hct' =>
        (miniStateOk_seq (hInner okv p1 hp1 hokv)
          (miniStateOk_mono (fun _ ⟨okk, p2, d, h1, h2⟩ => ⟨okk, p1, p2, d, h1, h2⟩)
            (fun _ h => h) le_rfl hIncJ))
          he' hc' hr' hl' hp' ⟨p2, d, ha, hmf⟩ hct'
    have hStepT : (diagAllocSlotTime w rw + 41) +
        (6 + ((2 * L + 1) * (stepKT + 11) + 11)) ≤ stepJT := by
      dsimp only [stepJT, stepKT]
      have h3 : (2 * L + 2) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) =
          (2 * L + 1) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) +
          (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) := by ring
      have h4 : (2 * L + 1) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 140 + 11) ≤
          (2 * L + 1) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith only [h3, h4]
    intro code'
    exact mOkT hStepT (miniStateOk_seq hAlloc1 (miniStateOk_seq hSetK0 hInnerTail))
  have hRet : Mk (seqMini ((MiniExpr.var 8 : MiniExpr 14).compile 0) freeFrameProg)
      (fun s => ∃ env, (env 8 = if ∀ j', j' < u → pred j' then 1 else 0) ∧
        Mf env (48 + u * iterJΔ + 18) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagXorCommBodyMem w u L rw ∧
        DiagXorCommPost dataBits [n, db, hdr, w, u, L, rw] res) 6 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
        by dsimp only [diagXorCommBodyMem, iterJΔ] at *; omega, hp⟩) le_rfl
      (dgReturn_ok (K := 14) (e := (.var 8 : MiniExpr 14))
        (PostMem := fun _ a _ res => DiagXorCommPost dataBits a res)
        (args := [n, db, hdr, w, u, L, rw]) (Δ := 48 + u * iterJΔ + 18) (maxMemRet := 12)
        (maxT := 6) (fun _ h => h) hMutB (by decide) (by decide) (fun _ ⟨env, h8, hmf⟩ => by
          have := hmf.2.2; dsimp only [diagXorCommBodyMem] at hs0Max
          refine ⟨env, hmf, trivial, by dsimp only [iterJΔ, MiniExpr.memCost] at *; omega,
            fun _ _ => ⟨n, db, hdr, w, u, L, rw, rfl, ?_⟩⟩
          have heqSw : ∀ j sl d, readFinBE (fun j_1 : Fin n => dataBits (db + j_1.val)) w
              (hdr + ((j * (4 * L) + sl) * rw + d) * w) = sw j sl d :=
            fun j sl d => readFinBE_eq_readBE_slice dataBits db w _
          have hiff := diagXorCommCheck_flat_iff (u := u) (rowWords := rw) hL1 sw
          have hGoal : [env 8] = [if diagXorCommCheck
              (fun (j : Fin u) (d : Fin rw) =>
                readFinBE (fun j_1 : Fin n => dataBits (db + j_1.val)) w
                  (hdr + ((j.val * (4 * L) + 0) * rw + d.val) * w))
              (fun (j : Fin u) (d : Fin rw) =>
                readFinBE (fun j_1 : Fin n => dataBits (db + j_1.val)) w
                  (hdr + ((j.val * (4 * L) + 1) * rw + d.val) * w))
              (fun (j : Fin u) (m : Fin (2 * L - 1)) (d : Fin rw) =>
                readFinBE (fun j_1 : Fin n => dataBits (db + j_1.val)) w
                  (hdr + ((j.val * (4 * L) + (2 + 2 * m.val)) * rw + d.val) * w)) then 1 else 0] :=
            by
            simp_rw [heqSw]; rw [h8]
            cases hcb : diagXorCommCheck (fun (j : Fin u) (d : Fin rw) => sw j.val 0 d.val)
                (fun (j : Fin u) (d : Fin rw) => sw j.val 1 d.val)
                (fun (j : Fin u) (m : Fin (2 * L - 1)) (d : Fin rw) =>
                  sw j.val (2 + 2 * m.val) d.val)
            · have hnp : ¬ ∀ j', j' < u → pred j' := fun hp => by
                have := hiff.mpr hp; rw [hcb] at this; cases this
              simp [hnp]
            · rw [if_pos (hiff.mp hcb)]; rfl
          dsimp +zetaHave only [MiniExpr.eval]; exact hGoal))
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [diagXorCommBodyTime, stepJT]
        have h : (u + 1) * ((2 * L + 2) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) + 40 +
            20) = (u + 1) * ((2 * L + 2) * (diagAllocSlotTime w rw + (rw + 1) * 70 + 180) + 60) :=
          by ring
        omega : 24 + ((u + 1) * (stepJT + 20) + 6) ≤ diagXorCommBodyTime w u L rw)
    (miniStateOk_seq hInit (miniStateOk_seq hOuter hRet)))
    hext hc hrel hlen hpc ⟨rfl, hf0⟩ hcont
/-! ### 13. Shared parameter/subroutine call helpers for row & layer checkers -/
def DiagPrmOk (cfg : MiniCfg) (m : List ℕ) (prmPtr n dataBase hdrBits w R A u i L numLayers
    rowWords U simEnd : ℕ) : Prop :=
  ArrOk cfg m prmPtr [n, dataBase, hdrBits, w, R, A, u, i, L, numLayers, rowWords, U, simEnd] ∧
  1 ≤ w ∧ 2 * w + 5 < cfg.W ∧ dataBase + n ≤ cfg.M ∧ 1 ≤ L ∧ L + 2 < cfg.W ∧ 4 * L < 2 ^ cfg.W ∧
  numLayers = Compression.bitonicLayerCount L ∧ rowWords = 31 + 5 * numLayers ∧
  U = R * u ∧ simEnd = U - U / 16 ∧ A ≤ u / 16 ∧ 16 ≤ u ∧ 1 ≤ R ∧ i < R ∧ R * u < 2 ^ w ∧
  hdrBits = (4 + A) * w ∧ hdrBits + 4 * L * u * rowWords * w ≤ n
private theorem diagPrm_unique {cfg : MiniCfg} {m : List ℕ} {p n db hdr w R A u i L nl rw U sE
    n' db' hdr' w' R' A' u' i' L' nl' rw' U' sE' : ℕ}
    (h1 : DiagPrmOk cfg m p n db hdr w R A u i L nl rw U sE)
    (h2 : DiagPrmOk cfg m p n' db' hdr' w' R' A' u' i' L' nl' rw' U' sE') :
    n = n' ∧ db = db' ∧ hdr = hdr' ∧ w = w' ∧ R = R' ∧ A = A' ∧ u = u' ∧ i = i' ∧ L = L' ∧
      nl = nl' ∧ rw = rw' ∧ U = U' ∧ sE = sE' := by
  have h13 : [n, db, hdr, w, R, A, u, i, L, nl, rw, U, sE].length = 13 := rfl
  have g : ∀ t (ht : t < 13),
      [n, db, hdr, w, R, A, u, i, L, nl, rw, U, sE][t]'(by rw [h13]; exact ht) =
      [n', db', hdr', w', R', A', u', i', L', nl', rw', U', sE'][t]'(by simpa using ht) :=
    fun t ht => (h1.1.2.2 t (by rw [h13]; exact ht)).2.1.symm.trans
      (h2.1.2.2 t (by simpa using ht)).2.1
  exact ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide), g 11 (by decide), g 12 (by decide)⟩
theorem dgArrZeroLoop_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {okIdx ptrIdx idx limIdx : Fin K} (h1 : okIdx ≠ idx) (h2 : okIdx ≠ limIdx)
    (h3 : idx ≠ limIdx) (h4 : okIdx ≠ ptrIdx) (h5 : idx ≠ ptrIdx)
    {limVal baseΔ maxIter : ℕ} (hLim : limVal ≤ maxIter)
    (hMem : s0.mem.length + baseΔ + limVal * 100 + 30 ≤ cfg.maxMem)
    {P : List ℕ → (Fin K → ℕ) → Prop} (hPFrame : ∀ s s' env0, P s.mem env0 →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' → P s'.mem env0)
    (hBd : ∀ env m, P m env → env limIdx = limVal ∧ env ptrIdx + limVal ≤ m.length ∧
      env ptrIdx + limVal < 2 ^ cfg.W ∧ (∀ t, t < limVal → env ptrIdx + t ≠ cfg.M ∧
        ¬ (fp ≤ env ptrIdx + t ∧ env ptrIdx + t < fp + K))) :
    MiniStateOk lib (dgProdLoopCode okIdx idx limIdx
        (.bin .eq (.load (.bin .add (.var ptrIdx) (.var idx))) (.const 0))) cfg dataBits witBits
      (fun s => ∃ env0, P s.mem env0 ∧ env0 limIdx = limVal ∧ env0 idx = 0 ∧ env0 okIdx < 2 ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env0 vs cs baseΔ s)
      (fun s => ∃ env0 env1, P s.mem env0 ∧ (∀ r, r ≠ okIdx → r ≠ idx → env1 r = env0 r) ∧
        env1 limIdx = limVal ∧ env1 idx = limVal ∧
        env1 okIdx = (if env0 okIdx = 1 ∧ ∀ t, t < limVal → s.mem.getD (env0 ptrIdx + t) 0 = 0
          then 1 else 0) ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env1 vs cs
          (baseΔ + limVal * 100 + 18) s)
      ((maxIter + 1) * 50) := by
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun s ⟨env0, env1, hp, hro, hl, hi, hok, hmf⟩ =>
    ⟨env0, env1, hp, hro, hl, hi, by simpa using hok, hmf⟩) le_rfl
    (dgProdLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := K) (s0 := s0) (vs := vs) (cs := cs) (okIdx := okIdx)
    (idx := idx) (limIdx := limIdx) (predE := .bin .eq (.load (.bin .add (.var ptrIdx) (.var idx)))
      (.const 0)) h1 h2 h3 (P := P) (test := fun m env0 t => m.getD (env0 ptrIdx + t) 0 = 0)
    (startVal := 0) (limVal := limVal) (baseΔ := baseΔ) (iterΔ := 100) (stepTime := 39)
    (maxIter := maxIter) (maxTotalTime := (maxIter + 1) * 50) (Nat.zero_le _) hLim
    (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.timeCost]; omega)
    (by nlinarith) (by omega) hPFrame
    (fun s s' env0 t _ ht hp hfr => by
      have hB := hBd env0 s.mem hp
      rw [memFrame_getD hfr (by omega) (hB.2.2.2 t ht).2 (hB.2.2.2 t ht).1])
    (fun s env env0 t ht hp _ hidx _ hro => by
      have hB := hBd env0 s.mem hp
      have hpe : env ptrIdx = env0 ptrIdx := hro ptrIdx h4.symm h5.symm
      have hlen : env0 ptrIdx + t < s.mem.length := by omega
      have hltW : env0 ptrIdx + t < 2 ^ cfg.W := by have := hB.2.2.1; omega
      rw [Nat.zero_add] at hidx
      refine ⟨⟨oEq, ⟨⟨oAd, trivial, trivial, by
            dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, hpe]; exact hltW⟩,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, hpe]; exact hlen,
          by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, hpe]; exact (hB.2.2.2 t ht).1⟩,
        cW (by decide), trivial⟩, ?_⟩
      simp only [MiniExpr.eval, miniBinEval, hidx, hpe, Nat.zero_add]))
theorem dgCallMaskSlot_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ} {offMask : ℕ}
    (hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
      (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
      (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0)))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop}
    {Δ maxExtra maxTime maxΔ maxT : ℕ} (hAM : argsMemCost argEs + maxExtra + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + maxTime + 7 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧ DiagMaskPre cfg args ∧
      diagMaskMem (args.getD 0 0) ≤ maxExtra ∧ diagMaskTime (args.getD 0 0) ≤ maxTime ∧
      s.mem.length + argsMemCost argEs + diagMaskMem (args.getD 0 0) + 20 ≤ cfg.maxMem ∧
      (∀ s' retVal, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagMaskSlotPost args [retVal] → Q s')) :
    MiniStateOk lib (dgCall offMask iOut argEs) cfg dataBits witBits P Q maxT :=
  dgCallPure_ok hMask (by rintro _ _ ⟨_, _, _, rfl⟩; rfl) hAM hAT hP
theorem miniSubSpec_post_of_pre {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop} {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hRes : ∀ m0 args m1 res, PreMem m0 args → PostMem m0 args m1 res → res.length = 1) :
    MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem
      (fun m0 a m1 res => (PreMem m0 a → PostMem m0 a m1 res) ∧ res.length = 1)
      MemExtra TimeCost :=
  ⟨hSub.1, hSub.2.1, fun hc hext hpc hok hpre hm hcont =>
    hSub.2.2 hc hext hpc hok hpre hm fun ms' res hpc' hok' hfr hml hp =>
      hcont ms' res hpc' hok' hfr hml ⟨fun _ => hp, hRes _ _ _ _ hpre hp⟩⟩
theorem decodeProbeTuple_congr {f g : ℕ → ℕ} {o1 o2 : ℕ}
    (hfg : ∀ o, o < 5 → f (o1 + o) = g (o2 + o)) :
    decodeProbeTuple f o1 = decodeProbeTuple g o2 := by
  dsimp only [decodeProbeTuple]
  have e0 := hfg 0 (by decide); have e1 := hfg 1 (by decide); have e2 := hfg 2 (by decide)
  have e3 := hfg 3 (by decide); have e4 := hfg 4 (by decide)
  rw [Nat.add_zero, Nat.add_zero] at e0; rw [e0, e1, e2, e3, e4]
theorem decodeRAMStateVec_congr {f g : ℕ → ℕ} (hfg : ∀ o, o < 25 → f o = g o) :
    decodeRAMStateVec f = decodeRAMStateVec g := decRAM_congr hfg
theorem dgCallDecodeProbe_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ} {offDecP : ℕ}
    (hDecP : MiniSubSpec diagDecodeProbeCode lib offDecP cfg dataBits witBits
      (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
      (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop} {Δ maxΔ maxT : ℕ}
    (hAM : argsMemCost argEs + diagDecodeProbeMem + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + diagDecodeProbeTime + 7 ≤ maxT)
    (hP : ∀ s, P s → ∃ env, let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧ DiagDecodeProbePre cfg s.mem args ∧
      s.mem.length + argsMemCost argEs + diagDecodeProbeMem + 20 ≤ cfg.maxMem ∧ (∀ s' retVal,
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagDecodeProbePost s.mem args [retVal] → Q s')) :
    MiniStateOk lib (dgCall offDecP iOut argEs) cfg dataBits witBits P Q maxT := by
  have hSub' := miniSubSpec_post_of_pre hDecP (by rintro _ _ _ _ _ ⟨_, _, rfl⟩; rfl)
  intro code; exact dgCallMem_ok hSub'
    (fun _ _ _ hfr ⟨p, ha, hl, hne⟩ => ⟨p, ha, le_trans hl hfr.1, hne⟩)
    (fun m0 m1 _ _ _ h01 _ ⟨hp1, hlen⟩ => ⟨fun ⟨p, ha, hl0, hne0⟩ => by
      obtain ⟨p', ha', hres⟩ := hp1 ⟨p, ha, le_trans hl0 h01.1, hne0⟩
      rw [ha] at ha'; injection ha' with e; subst e
      rw [decodeProbeTuple_congr (f := fun o => m1.mem.getD (p + o) 0)
        (g := fun o => m0.mem.getD (p + o) 0) (o1 := 0) (o2 := 0) fun o ho => by
          rw [Nat.zero_add]; exact memFrame_getD h01 (by omega) (fun h => h) (hne0 o ho)] at hres
      exact ⟨p, ha, hres⟩, hlen⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2) hAM hAT (fun s hp => by
      obtain ⟨env, hmf, has, hpre, hmm, hq⟩ := hP s hp
      exact ⟨env, hmf, has, hpre, le_rfl, le_rfl, hmm, fun s' rv hf' hfr ⟨hp1, _⟩ =>
        hq s' rv hf' hfr (hp1 hpre)⟩)
theorem dgCallDecodeRAM_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ} {offDecR : ℕ}
    (hDecR : MiniSubSpec diagDecodeRAMStateVecCode lib offDecR cfg dataBits witBits
      (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
      (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
      (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop} {Δ maxΔ maxT : ℕ}
    (hAM : argsMemCost argEs + diagDecodeRAMStateMem + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + diagDecodeRAMStateTime + 7 ≤ maxT)
    (hP : ∀ s, P s → ∃ env, let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧ DiagDecodeRAMStatePre cfg s.mem args ∧
      s.mem.length + argsMemCost argEs + diagDecodeRAMStateMem + 20 ≤ cfg.maxMem ∧ (∀ s' retVal,
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagDecodeRAMStatePost s.mem args [retVal] → Q s')) :
    MiniStateOk lib (dgCall offDecR iOut argEs) cfg dataBits witBits P Q maxT := by
  have hSub' := miniSubSpec_post_of_pre hDecR (by rintro _ _ _ _ _ ⟨_, _, rfl⟩; rfl)
  intro code; exact dgCallMem_ok hSub'
    (fun _ _ _ hfr ⟨v, ha, hl, hne⟩ => ⟨v, ha, le_trans hl hfr.1, hne⟩)
    (fun m0 m1 _ _ _ h01 _ ⟨hp1, hlen⟩ => ⟨fun ⟨v, ha, hl0, hne0⟩ => by
      obtain ⟨v', ha', hres⟩ := hp1 ⟨v, ha, le_trans hl0 h01.1, hne0⟩
      rw [ha] at ha'; injection ha' with e; subst e
      rw [decodeRAMStateVec_congr fun o ho => memFrame_getD h01 (by omega) (fun h => h)
        (hne0 o ho)] at hres; exact ⟨v, ha, hres⟩, hlen⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2) hAM hAT (fun s hp => by
      obtain ⟨env, hmf, has, hpre, hmm, hq⟩ := hP s hp
      exact ⟨env, hmf, has, hpre, le_rfl, le_rfl, hmm, fun s' rv hf' hfr ⟨hp1, _⟩ =>
        hq s' rv hf' hfr (hp1 hpre)⟩)
def diagUnpackPrmSteps : List (Fin 24 × MiniExpr 24) :=
  [(2, .load (.var 0)), (3, .load (.bin .add (.var 0) (.const 1))),
   (4, .load (.bin .add (.var 0) (.const 2))), (5, .load (.bin .add (.var 0) (.const 3))),
   (6, .load (.bin .add (.var 0) (.const 4))), (7, .load (.bin .add (.var 0) (.const 5))),
   (8, .load (.bin .add (.var 0) (.const 6))), (9, .load (.bin .add (.var 0) (.const 7))),
   (10, .load (.bin .add (.var 0) (.const 8))), (11, .load (.bin .add (.var 0) (.const 9))),
   (12, .load (.bin .add (.var 0) (.const 10))), (13, .load (.bin .add (.var 0) (.const 12)))]
def diagUnpackPrmCode : List MiniInstr := dgSets diagUnpackPrmSteps
def diagUnpackEnv (prmPtr j n db hdr w R A u i L nl rw simEnd
    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℕ) : Fin 24 → ℕ
  | ⟨0, _⟩ => prmPtr | ⟨1, _⟩ => j | ⟨2, _⟩ => n | ⟨3, _⟩ => db
  | ⟨4, _⟩ => hdr | ⟨5, _⟩ => w | ⟨6, _⟩ => R | ⟨7, _⟩ => A
  | ⟨8, _⟩ => u | ⟨9, _⟩ => i | ⟨10, _⟩ => L | ⟨11, _⟩ => nl
  | ⟨12, _⟩ => rw | ⟨13, _⟩ => simEnd | ⟨14, _⟩ => x14 | ⟨15, _⟩ => x15
  | ⟨16, _⟩ => x16 | ⟨17, _⟩ => x17 | ⟨18, _⟩ => x18 | ⟨19, _⟩ => x19
  | ⟨20, _⟩ => x20 | ⟨21, _⟩ => x21 | ⟨22, _⟩ => x22 | ⟨23, _⟩ => x23
  | ⟨_ + 24, h⟩ => absurd h (by omega)
theorem diagUnpackPrm_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {prmPtr j n db hdr w R A u i L nl rw U simEnd maxM : ℕ} {args0 : List ℕ}
    (ha0 : args0.getD 0 0 = prmPtr) (ha1 : args0.getD 1 0 = j) (hargsLen : args0.length ≤ 14)
    (hPrmBd : prmPtr + 13 ≤ fp) (hMax : s0.mem.length + maxM ≤ cfg.maxMem)
    (hMem : 300 ≤ maxM) (hPrm : DiagPrmOk cfg s0.mem prmPtr n db hdr w R A u i L nl rw U simEnd) :
    MiniStateOk lib diagUnpackPrmCode cfg dataBits witBits
    (fun s => s = s0 ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 24 s0
        (fun idx : Fin 24 => args0.getD idx.1 0) vs cs 0 s)
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧ MutFrameInv
        cfg Mut (fun _ => False) dataBits witBits fp 24 s0 (diagUnpackEnv prmPtr j n db hdr w R A
          u i L nl rw simEnd 0 0 0 0 0 0 0 0 0 0) vs cs 284 s) 150 := by
  intro c he off ms b rem hc hrel hlen hpc ⟨hs, hmf⟩ hcont; subst hs; have ha := hPrm.1
  have h13 : [n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd].length = 13 := rfl
  have hprmW : prmPtr + 13 < 2 ^ cfg.W := by have := ha.2.1; rwa [h13] at this
  have hg : ∀ t (ht : t < 13), ms.mem.getD (prmPtr + t) 0 =
      [n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd][t] := fun t ht =>
    (ha.2.2 t (by rw [h13]; exact ht)).2.1
  have hneM : ∀ t (ht : t < 13), prmPtr + t ≠ cfg.M := fun t ht =>
    (ha.2.2 t (by rw [h13]; exact ht)).1
  have hlenP : prmPtr + 13 ≤ ms.mem.length := by have := ha.1; rwa [h13] at this
  have hExcl : ∀ t, t < 13 → ¬ (fp ≤ prmPtr + t ∧ prmPtr + t < fp + 24) := fun _ _ h => by omega
  let env0 : Fin 24 → ℕ := fun idx => args0.getD idx.1 0
  have he0_0 : env0 0 = prmPtr := ha0; have he0_1 : env0 1 = j := ha1
  have hLd : ∀ (t : ℕ) (ht : t < 13) (e : Fin 24 → ℕ), e 0 = prmPtr →
      MiniExpr.indep cfg witBits (fun a => fp ≤ a ∧ a < fp + 24) ms.mem e
        (.load (.bin .add (.var 0) (.const t))) := fun t ht e he0 =>
    ⟨⟨oAd, trivial, cW (by omega), by
        dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact lt_of_le_of_lt (by omega) hprmW⟩,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact lt_of_le_of_lt (by omega) hlenP,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hExcl t ht,
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [he0]; exact hneM t ht⟩
  have hSafe : dgSetsSafe cfg witBits fp ms.mem env0 diagUnpackPrmSteps :=
    ⟨⟨trivial, by dsimp only [MiniExpr.eval]; rw [he0_0]; exact lt_of_le_of_lt (by omega) hlenP,
      by dsimp only [MiniExpr.eval]; rw [he0_0]; exact hExcl 0 (by decide),
      by dsimp only [MiniExpr.eval]; rw [he0_0]; exact hneM 0 (by decide)⟩,
      ⟨hLd 1 (by decide) _ he0_0, hLd 2 (by decide) _ he0_0, hLd 3 (by decide) _ he0_0,
       hLd 4 (by decide) _ he0_0, hLd 5 (by decide) _ he0_0, hLd 6 (by decide) _ he0_0,
       hLd 7 (by decide) _ he0_0, hLd 8 (by decide) _ he0_0, hLd 9 (by decide) _ he0_0,
       hLd 10 (by decide) _ he0_0, hLd 12 (by decide) _ he0_0, trivial⟩⟩
  have hDm : dgSetsMem diagUnpackPrmSteps = 284 := by decide
  have hDt : dgSetsTime diagUnpackPrmSteps ≤ 150 := by decide
  have hEval : dgSetsEval cfg witBits ms.mem env0 diagUnpackPrmSteps =
      diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd 0 0 0 0 0 0 0 0 0 0 := by
    have h0 : ms.mem.getD prmPtr 0 = n := by have h := hg 0 (by decide); rwa [Nat.add_zero] at h
    have hhi : ∀ k, 14 ≤ k → args0.getD k 0 = 0 := fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    funext x
    fin_cases x <;> dsimp only [dgSetsEval, MiniExpr.eval, miniBinEval, Function.update,
      diagUnpackPrmSteps, diagUnpackEnv]
    · exact he0_0
    · exact he0_1
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact h0
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 1 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 2 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 3 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 4 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 5 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 6 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 7 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 8 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 9 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 10 (by decide)
    · simp only [Fin.reduceEq, ↓reduceDIte, he0_0]; exact hg 12 (by decide)
    · exact hhi 14 (by decide)
    · exact hhi 15 (by decide)
    · exact hhi 16 (by decide)
    · exact hhi 17 (by decide)
    · exact hhi 18 (by decide)
    · exact hhi 19 (by decide)
    · exact hhi 20 (by decide)
    · exact hhi 21 (by decide)
    · exact hhi 22 (by decide)
    · exact hhi 23 (by decide)
  exact miniStateOk_mono (fun _ h => h) (fun s ⟨hf', hp', _⟩ => ⟨hp', by rwa [hEval] at hf'⟩)
    hDt (dgSets_ok (Extra := fun s =>
      DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd) diagUnpackPrmSteps
      (fun s s' hp hfr => ⟨arrOk_below_fp hfr hPrmBd hp.1, hp.2⟩) hSafe (by omega))
    he hc hrel hlen hpc ⟨hmf, hPrm, le_rfl, fun _ _ _ _ => rfl⟩ hcont
def diagRamRowBool (dataBits : ℕ → Bool) (n db hdr w R A u i L rw simEnd j : ℕ) : Bool :=
  let y : Fin n → Bool := fun x => dataBits (db + x.val)
  let sw : ℕ → ℕ → ℕ := fun sl off => readFinBE y w (hdr + ((j * (4 * L) + sl) * rw + off) * w)
  let v : ℕ → ℕ := sw 0
  let rcvVec : ℕ → ℕ → ℕ := fun mask off =>
    match diagMaskSlot L mask with
    | none => 0 | some m => if off < rw then sw (3 + 2 * m.val) off else 0
  let r := i + R * j; let machZero := (List.finRange 25).all fun f => decide (v f.val = 0)
  match decodeProbeTuple v 25 with
  | none => false
  | some p0 =>
    if p0.rowNum ≠ r then false
    else if r < R * A then
      machZero && decide (p0 = ⟨MemRegion.descr, r, r, true, readFinBE y w ((4 + r / R) * w)⟩)
    else if simEnd ≤ r then
      let outIdx := r - simEnd
      machZero && decide (p0.reg = MemRegion.out ∧ p0.addr = outIdx ∧
        p0.isWrite = false ∧ p0.val < 2)
    else
      match decodeRAMStateVec v with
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
              | some _ =>
                match decodeRAMStateVec (rcvVec (r ^^^ (r + 1))) with
                | none => false | some stNext => decide (stNext = st')
            else decide (st'.halted = some true)
          initOk && probeOk && nextOk
theorem decodeRAMStateVec_eq_stepRAM_iff {cfg : MiniCfg} {mem : List ℕ} {vec : ℕ → ℕ}
    {resPtr : ℕ} {stNext st' : RAMState} {p' : ProbeTuple}
    (hd : decodeRAMStateVec vec = some stNext) (hs : StepRAMResOk cfg mem resPtr true st' p') :
    stNext = st' ↔ ∀ t, t < 24 → vec t = mem.getD (resPtr + 1 + t) 0 := by
  have d := (decodeRAMStateVec_iff_vec vec).2 stNext hd; have hok := hs.2.2.2 rfl; constructor
  · rintro rfl t ht
    rcases (by omega : t < 16 ∨ t = 16 ∨ t = 17 ∨ (18 ≤ t ∧ t < 23) ∨ t = 23) with
      ht16 | rfl | rfl | ⟨ht18, ht23⟩ | rfl
    · rw [← d.1 ⟨t, ht16⟩, hok.1 ⟨t, ht16⟩]
    · rw [← d.2.1, hok.2.1]
    · rw [← d.2.2.1, hok.2.2.1]
    · have hb := d.2.2.2.1 ⟨t - 18, by omega⟩; have hb' := hok.2.2.2.1 ⟨t - 18, by omega⟩
      rw [show 18 + (t - 18) = t by omega] at hb
      rw [show resPtr + 19 + (t - 18) = resPtr + 1 + t by omega] at hb'; rw [← hb, ← hb']
    · rw [← d.2.2.2.2.1, hok.2.2.2.2.1]
  · intro heq
    refine ramState_eq_iff_words24 d.2.2.2.2.2 hok.2.2.2.2.2.1
      (decodeRAMStateVec_halted_none hd) hok.2.2.2.2.2.2.1
      (fun r => by rw [d.1 r, heq r.val (by omega), hok.1 r])
      (by rw [d.2.1, heq 16 (by decide), hok.2.1]) (by rw [d.2.2.1, heq 17 (by decide), hok.2.2.1])
      (fun b => by rw [d.2.2.2.1 b, heq (18 + b.val) (by omega),
        show resPtr + 1 + (18 + b.val) = resPtr + 19 + b.val by omega, hok.2.2.2.1 b])
      (by have hp : (if stNext.padded then 1 else 0) = if st'.padded then 1 else 0 := by
            rw [d.2.2.2.2.1, heq 23 (by decide), show resPtr + 1 + 23 = resPtr + 24 by omega,
              ← hok.2.2.2.2.1]
          cases b1 : stNext.padded <;> cases b2 : st'.padded <;> simp [b1, b2] at hp ⊢)
/-! ### 14. `diagCheckRamRow` -/
private theorem diagRR_arrLtW {cfg : MiniCfg} {m : List ℕ} {p : ℕ} {arr : List ℕ} {n k : ℕ}
    (ha : ArrOk cfg m p arr) (hlen : arr.length = n) (hk : k ≤ n) : p + k < 2 ^ cfg.W := by
  have h := ha.2.1; rw [hlen] at h; exact lt_of_le_of_lt (by omega) h
private theorem diagRR_arrLen {cfg : MiniCfg} {m : List ℕ} {p : ℕ} {arr : List ℕ} {n k : ℕ}
    (ha : ArrOk cfg m p arr) (hlen : arr.length = n) (hk : k ≤ n) : p + k ≤ m.length := by
  have h := ha.1; rw [hlen] at h; omega
def diagRRChkZero (lim : ℕ) : List MiniInstr := dgSeqs [
  dgSets (K := 24) [(18, .const 0), (19, .const lim)],
  dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 16) (.var 18))) (.const 0))]
def diagRRLd (b : Fin 24) (o : ℕ) : MiniExpr 24 := .load (.bin .add (.var b) (.const o))
def diagRREqLd (o : ℕ) (e : MiniExpr 24) : MiniExpr 24 := .bin .eq (diagRRLd 16 o) e
def diagRRDescr (offReadBEData : ℕ) : List MiniInstr := dgSeqs [
  diagRRChkZero 25, dgCall offReadBEData (23 : Fin 24) [.var 5,
    .bin .mul (.bin .add (.const 4) (.bin .div (.var 14) (.var 6))) (.var 5), .var 3, .var 2],
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.bin .mul (diagRREqLd 25 (.const 0)) (.bin .mul
    (diagRREqLd 26 (.var 14)) (.bin .mul (diagRREqLd 27 (.var 14))
      (.bin .mul (diagRREqLd 28 (.const 1)) (diagRREqLd 29 (.var 23)))))))]
def diagRROut : List MiniInstr := dgSeqs [
  diagRRChkZero 25, dgSet (19 : Fin 24) (.bin .sub (.var 14) (.var 13)),
  dgSet (17 : Fin 24) (.bin .mul (.var 17) (.bin .mul (diagRREqLd 25 (.const 2)) (.bin .mul
    (diagRREqLd 26 (.var 19)) (.bin .mul (diagRREqLd 28 (.const 0))
      (.bin .lt (diagRRLd 16 29) (.const 2))))))]
def diagRRNextSim (offMask offDecR offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgCall offMask (22 : Fin 24) [.var 10, .bin .bxor (.var 14) (.bin .add (.var 14) (.const 1))],
  seqMini ((MiniExpr.bin .lt (.var 22)
      (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).compile 0)
    (ifJzMini (dgSet (17 : Fin 24) (.const 0)) (dgSeqs [
      dgCall offAlloc (21 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
        .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25],
      dgCall offDecR (19 : Fin 24) [.var 21], dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19)),
      dgSets (K := 24) [(18, .const 0), (19, .const 24)],
      dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 21) (.var 18)))
        (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18)))))]))]
def diagRRSim (offMask offDecR offStepRAM offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgCall offDecR (19 : Fin 24) [.var 16], dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19)),
  dgGuardNz (K := 24) (.var 17) (dgSeqs
    [ dgGuardNz (K := 24) (.bin .eq (.var 14) (.var 15)) (diagRRChkZero 24),
    dgCall offStepRAM (20 : Fin 24)
      [.var 5, .var 6, .var 7, .var 8, .var 14, .var 16, diagRRLd 16 29],
    dgSet (17 : Fin 24) (.bin .mul (.var 17) (.bin .mul (.load (.var 20)) (.bin .mul
      (diagRREqLd 25 (diagRRLd 20 25)) (.bin .mul (diagRREqLd 26 (diagRRLd 20 26))
        (.bin .mul (diagRREqLd 27 (diagRRLd 20 27)) (.bin .mul
          (diagRREqLd 28 (diagRRLd 20 28)) (diagRREqLd 29 (diagRRLd 20 29)))))))),
    seqMini ((MiniExpr.bin .lt (.bin .add (.var 14) (.const 1)) (.var 13) : MiniExpr 24).compile 0)
      (ifJzMini (dgSet (17 : Fin 24) (.bin .mul (.var 17) (.bin .eq (diagRRLd 20 24) (.const 1))))
        (diagRRNextSim offMask offDecR offAlloc))])]
def diagRRGeRA (offMask offDecR offStepRAM offAlloc : ℕ) : List MiniInstr :=
  seqMini (((MiniExpr.bin .lt (.var 14) (.var 13) : MiniExpr 24)).compile 0)
    (ifJzMini diagRROut (diagRRSim offMask offDecR offStepRAM offAlloc))
def diagCheckRamRowBody (offReadBEData offMask offDecP offDecR offStepRAM offAlloc : ℕ) :
    List MiniInstr := dgSeqs [ diagUnpackPrmCode,
  dgSets (K := 24) [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
    (15, .bin .mul (.var 6) (.var 7)), (17, .const 1)],
  dgCall offAlloc (16 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
    .const 0, .const 0, .const 30], dgCall offDecP (19 : Fin 24) [.bin .add (.var 16) (.const 25)],
  dgSet (17 : Fin 24) (.bin .mul (.var 19) (diagRREqLd 27 (.var 14))),
  seqMini (((MiniExpr.bin .lt (.var 14) (.var 15) : MiniExpr 24)).compile 0)
    (ifJzMini (diagRRGeRA offMask offDecR offStepRAM offAlloc) (diagRRDescr offReadBEData)),
  seqMini ((MiniExpr.var 17 : MiniExpr 24).compile 0) freeFrameProg]
def diagRRSw (dataBits : ℕ → Bool) (n db hdr w L rw j sl off : ℕ) : ℕ :=
  readBigEndian w (fun t => if t < n then dataBits (db + t) else false)
    (hdr + ((j * (4 * L) + sl) * rw + off) * w)
private def diagRRVArr (dataBits : ℕ → Bool) (n db hdr w L rw j : ℕ) : List ℕ :=
  (List.range 30).map (diagRRSw dataBits n db hdr w L rw j 0)
private def diagRRVInv (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp : ℕ)
    (s0 : MiniState) (vs cs : List ℕ)
    (prmPtr j n db hdr w R A u i L nl rw simEnd Δ ok x18 x19 x20 x21 x22 x23 : ℕ)
    (s : MiniState) : Prop :=
  ∃ vPtr, ArrOk cfg s.mem vPtr (diagRRVArr dataBits n db hdr w L rw j) ∧ s0.mem.length ≤ vPtr ∧
    MF cfg dataBits witBits Mut fp 24 s0
      (diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
        (i + R * j) (R * A) vPtr ok x18 x19 x20 x21 x22 x23) vs cs Δ s
private def diagRRVRInv (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp : ℕ)
    (s0 : MiniState) (vs cs : List ℕ) (prmPtr j n db hdr w R A u i L nl rw simEnd : ℕ)
    (sok : Bool) (sst : RAMState) (spr : ProbeTuple) (Δ ok x18 x19 x22 : ℕ) (s : MiniState) :
    Prop := ∃ vPtr resPtr, ArrOk cfg s.mem vPtr (diagRRVArr dataBits n db hdr w L rw j) ∧
    s0.mem.length ≤ vPtr ∧ s0.mem.length ≤ resPtr ∧ StepRAMResOk cfg s.mem resPtr sok sst spr ∧
    MF cfg dataBits witBits Mut fp 24 s0
      (diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
        (i + R * j) (R * A) vPtr ok x18 x19 resPtr 0 x22 0) vs cs Δ s
private def diagRRVRRInv (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool) (fp : ℕ)
    (s0 : MiniState) (vs cs : List ℕ) (prmPtr j n db hdr w R A u i L nl rw simEnd : ℕ)
    (sok : Bool) (sst : RAMState) (spr : ProbeTuple) (rcvArr : List ℕ)
    (Δ ok x18 x19 mSlot : ℕ) (s : MiniState) : Prop :=
  ∃ vPtr resPtr rcvPtr, ArrOk cfg s.mem vPtr (diagRRVArr dataBits n db hdr w L rw j) ∧
    ArrOk cfg s.mem rcvPtr rcvArr ∧ s0.mem.length ≤ vPtr ∧ s0.mem.length ≤ resPtr ∧
    s0.mem.length ≤ rcvPtr ∧ StepRAMResOk cfg s.mem resPtr sok sst spr ∧
    MF cfg dataBits witBits Mut fp 24 s0
      (diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
        (i + R * j) (R * A) vPtr ok x18 x19 resPtr rcvPtr mSlot 0) vs cs Δ s
private def diagRRBranchPost (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp : ℕ) (s0 : MiniState) (vs cs : List ℕ) (prmPtr j n db hdr w R A u i L nl rw simEnd Δ : ℕ)
    (s : MiniState) : Prop := ∃ vPtr x18 x19 x20 x21 x22 x23,
    MF cfg dataBits witBits Mut fp 24 s0
      (diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd (i + R * j) (R * A) vPtr
        (if diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j then 1 else 0)
        x18 x19 x20 x21 x22 x23) vs cs Δ s
private theorem diagRR_bpSafe {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp prmPtr j n db hdr w R A u i L nl rw simEnd Δ : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hfpMin : cfg.minAddr ≤ fp) (hMem : s0.mem.length + Δ + 4 ≤ cfg.maxMem) {s : MiniState}
    (h : diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl
      rw simEnd Δ s) : cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem := by
  rcases h with ⟨_, _, _, _, _, _, _, hmf⟩
  exact ⟨by have := hmf.1.2.2.1; omega, by have := hmf.2.2; omega⟩
private theorem diagRR_bpPc {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp prmPtr j n db hdr w R A u i L nl rw simEnd Δ : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (p : ℕ) {s : MiniState}
    (h : diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl
      rw simEnd Δ s) :
    diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
      simEnd Δ { s with pc := p } := by
  rcases h with ⟨vp, x18, x19, x20, x21, x22, x23, hmf⟩
  exact ⟨vp, x18, x19, x20, x21, x22, x23, mutFrameInv_with_pc p hmf⟩
private theorem diagRR_mul01 {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ} {env : Fin 24 → ℕ}
    {a b : MiniExpr 24} (ha : a.safe cfg witBits m env) (hb : b.safe cfg witBits m env)
    (ha1 : a.eval cfg witBits m env ≤ 1) (hb1 : b.eval cfg witBits m env ≤ 1) :
    (MiniExpr.bin .mul a b).safe cfg witBits m env ∧
      (MiniExpr.bin .mul a b).eval cfg witBits m env ≤ 1 :=
  ⟨⟨oMl, ha, hb, cW_le1 (Nat.mul_le_mul ha1 hb1)⟩,
    by dsimp only [MiniExpr.eval, miniBinEval]; exact Nat.mul_le_mul ha1 hb1⟩
private theorem diagRR_ld16 {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ} {env : Fin 24 → ℕ}
    {vp : ℕ} {arr : List ℕ} (haV : ArrOk cfg m vp arr) (hlen : arr.length = 30)
    (h16 : env 16 = vp) {o : ℕ} (ho : o < 30) : (diagRRLd 16 o).safe cfg witBits m env := by
  have hlenV := diagRR_arrLen haV hlen (le_refl 30)
  have hwV := diagRR_arrLtW haV hlen (by omega : o ≤ 30)
  exact ⟨⟨oAd, trivial, cW (by omega),
      by dsimp only [MiniExpr.eval, miniBinEval]; rw [h16]; exact hwV⟩,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [h16]; omega,
    by dsimp only [MiniExpr.eval, miniBinEval]; rw [h16]
       exact (haV.2.2 o (by rw [hlen]; exact ho)).1⟩
private theorem diagRR_eqLd16 {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ} {env : Fin 24 → ℕ}
    {vp : ℕ} {arr : List ℕ} (haV : ArrOk cfg m vp arr) (hlen : arr.length = 30)
    (h16 : env 16 = vp) {o : ℕ} (ho : o < 30) {e : MiniExpr 24} (he : e.safe cfg witBits m env) :
    (diagRREqLd o e).safe cfg witBits m env ∧ (diagRREqLd o e).eval cfg witBits m env ≤ 1 :=
  ⟨⟨oEq, diagRR_ld16 haV hlen h16 ho, he, trivial⟩,
    by dsimp only [diagRREqLd, MiniExpr.eval, miniBinEval]; split_ifs <;> decide⟩
private theorem diagRR_mulEq16 {cfg : MiniCfg} {witBits : ℕ → Bool} {m : List ℕ} {env : Fin 24 → ℕ}
    {vp : ℕ} {arr : List ℕ} (haV : ArrOk cfg m vp arr) (hlen : arr.length = 30)
    (h16 : env 16 = vp) (o : ℕ) (ho : o < 30) (e : MiniExpr 24) (he : e.safe cfg witBits m env)
    (b : MiniExpr 24) (hb : b.safe cfg witBits m env) (hb1 : b.eval cfg witBits m env ≤ 1) :
    (MiniExpr.bin .mul (diagRREqLd o e) b).safe cfg witBits m env ∧
      (MiniExpr.bin .mul (diagRREqLd o e) b).eval cfg witBits m env ≤ 1 :=
  have heq := diagRR_eqLd16 haV hlen h16 ho he; diagRR_mul01 heq.1 hb heq.2 hb1
private theorem diagRR_iteMul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℕ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
private theorem diagRR_okIte {P : Prop} [Decidable P] :
    (if P then (1 : ℕ) else 0) = if (if P then (1 : ℕ) else 0) = 1 then 1 else 0 := by
  by_cases h : P <;> simp [h]
private theorem diagRR_vVal {cfg : MiniCfg} {dataBits : ℕ → Bool} {n db hdr w L rw j vp : ℕ}
    {m : List ℕ} (haV : ArrOk cfg m vp (diagRRVArr dataBits n db hdr w L rw j))
    {t : ℕ} (ht : t < 30) : m.getD (vp + t) 0 = diagRRSw dataBits n db hdr w L rw j 0 t := by
  rw [(haV.2.2 t (by simp [diagRRVArr, ht])).2.1]; simp [diagRRVArr]
private theorem diagRR_all25_iff (v : ℕ → ℕ) :
    ((List.finRange 25).all fun f => decide (v f.val = 0)) = true ↔ ∀ t, t < 25 → v t = 0 := by
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h f => h f.val f.isLt⟩
private theorem diagRR_sets1819_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {Extra : MiniState → Prop} (hFr : ∀ s s',
      Extra s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → Extra s')
    {env env' : Fin 24 → ℕ} {lim Δ : ℕ} (hlimW : lim < 2 ^ cfg.W)
    (heq : Function.update (Function.update env 18 0) 19 lim = env')
    (hMax : s0.mem.length + Δ + 32 + 14 ≤ cfg.maxMem) :
    Mk lib cfg dataBits witBits (dgSets (K := 24) [(18, .const 0), (19, .const lim)])
      (fun s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s ∧ Extra s)
      (fun s => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs (Δ + 32) s ∧ Extra s) 14 :=
  dgSets_mut_ok [(18, .const 0), (19, .const lim)] (Extra := Extra) (Δ' := 32) (maxT := 14)
    hFr (by dsimp only [dgSetsMem, MiniExpr.memCost]; decide)
    (by dsimp only [dgSetsTime, MiniExpr.timeCost]; decide) hMax (fun _ _ _ => by
      refine dgS0 (env' := Function.update env 18 0) rfl ?_
      exact dgSc hlimW heq ⟨trivial, rfl⟩)
private theorem diagRR_ifLt_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {prmPtr j n db hdr w R A u i L nl rw simEnd ΔEnd : ℕ}
    (hfpMin : cfg.minAddr ≤ fp) (hs0Max : s0.mem.length + ΔEnd + 4 ≤ cfg.maxMem)
    {condE : MiniExpr 24} {thB elB : List MiniInstr} {P PreE PreT : MiniState → Prop}
    {lh rh BThen BElse maxT : ℕ} (hTime : condE.timeCost + max BThen BElse + 2 ≤ maxT)
    (hPre : ∀ s, P s → ∃ env Δ, MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s ∧
      condE.safe cfg witBits s.mem env ∧
      condE.eval cfg witBits s.mem env = (if lh < rh then 1 else 0) ∧
      s.mem.length + condE.memCost + 12 ≤ cfg.maxMem ∧
      ∀ s', MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' →
        MF cfg dataBits witBits Mut fp 24 s0 env vs cs (Δ + condE.memCost) s' →
        (¬ lh < rh → PreE s') ∧ (lh < rh → PreT s'))
    (hT : Mk lib cfg dataBits witBits thB PreE (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs
      cs prmPtr j n db hdr w R A u i L nl rw simEnd ΔEnd) BThen)
    (hE : Mk lib cfg dataBits witBits elB PreT (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs
      cs prmPtr j n db hdr w R A u i L nl rw simEnd ΔEnd) BElse) :
    Mk lib cfg dataBits witBits (seqMini (condE.compile 0) (ifJzMini thB elB)) P
      (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i
        L nl rw simEnd ΔEnd) maxT :=
  dgIf_cond_ok hTime (fun s hp => by
    obtain ⟨env, Δ, hmf, hsf, hev, hm, hPost⟩ := hPre s hp
    exact ⟨env, Δ, hmf, hsf, hm, fun s' hmf' hfr => ⟨fun hz => (hPost s' hfr hmf').1 (by
        rw [hev] at hz; split_ifs at hz with c; exact c),
      fun hnz => (hPost s' hfr hmf').2 (by
        rw [hev] at hnz; split_ifs at hnz with c
        · exact c
        · exact absurd rfl hnz)⟩⟩)
    hT hE (fun _ => diagRR_bpSafe hfpMin hs0Max) (fun p _ => diagRR_bpPc p)
private theorem diagRR_decRSet_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp offDecR : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hDecR : MiniSubSpec diagDecodeRAMStateVecCode lib offDecR cfg dataBits witBits
      (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
      (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
      (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime))
    (hfpK : fp + 24 ≤ s0.mem.length) {α : Type} (Extra : α → MiniState → Prop)
    (hExtraFr : ∀ a s s', Extra a s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' →
      Extra a s') (regP : Fin 24) (arr : List ℕ) (hlenArr : 25 ≤ arr.length) (f : ℕ → ℕ)
    (hEqF : ∀ (s : MiniState) ptr, ArrOk cfg s.mem ptr arr → ∀ o < 25, s.mem.getD (ptr + o) 0 = f o)
    (ptr : α → ℕ) (env : α → Fin 24 → ℕ) (okIn Δ : ℕ) (hokIn : okIn ≤ 1)
    (h17 : ∀ a, env a 17 = okIn) (hRegP : ∀ a, env a regP = ptr a)
    (hMem : s0.mem.length + Δ + diagDecodeRAMStateMem + 64 ≤ cfg.maxMem) : MiniStateOk lib
      (seqMini (dgCall offDecR (19 : Fin 24)
        [.var regP]) (dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19))))
      cfg dataBits witBits
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        MF cfg dataBits witBits Mut fp 24 s0 (env a) vs cs Δ s)
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        MF cfg dataBits witBits Mut fp 24 s0 (Function.update (Function.update (env a) 19
              (if (decodeRAMStateVec f).isSome then 1 else 0)) 17
            (if okIn = 1 ∧ (decodeRAMStateVec f).isSome then 1 else 0))
          vs cs (Δ + diagDecodeRAMStateMem + 58) s) (diagDecodeRAMStateTime + 36) := by
  let Mf := fun env Δ' s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ' s
  let Mk := Mk lib cfg dataBits witBits; let decR := if (decodeRAMStateVec f).isSome then 1 else 0
  let okOut := if okIn = 1 ∧ (decodeRAMStateVec f).isSome then 1 else 0
  have hD : Mk (dgCall offDecR (19 : Fin 24) [.var regP])
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        Mf (env a) Δ s)
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        Mf (Function.update (env a) 19 decR) (Δ + diagDecodeRAMStateMem + 30) s)
      (diagDecodeRAMStateTime + 16) :=
    dgCallDecodeRAM_ok (fp := fp) (K := 24) (s0 := s0) hDecR
      (Δ := Δ) (maxΔ := diagDecodeRAMStateMem + 30) (maxT := diagDecodeRAMStateTime + 16)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
    (fun s ⟨a, hEx, ha, hp0, hmf⟩ => by
      have hlenP : ptr a + 25 ≤ s.mem.length := by have := ha.1; omega
      have hargs : evalArgs cfg witBits s.mem (env a) [.var regP] = [ptr a] := by
        change [env a regP] = [ptr a]; rw [hRegP a]
      have := hmf.2.2; refine ⟨_, hmf, ⟨trivial, trivial⟩, ⟨ptr a, hargs, hlenP, fun t ht =>
          (ha.2.2 t (by omega)).1⟩, by dsimp only [argsMemCost, MiniExpr.memCost]; omega,
        fun _ _ hf' hfr ⟨_, hEqA, hRes⟩ => ?_⟩
      rw [hargs] at hEqA; cases hEqA; simp only [List.cons.injEq, and_true] at hRes
      rw [decRAM_congr (fun o ho => hEqF s (ptr a) ha o ho)] at hRes; subst hRes
      exact ⟨a, hExtraFr a s _ hEx hfr, arrOk_frame_above hfpK hp0 hfr ha, hp0, hf'⟩)
  have hM : Mk (dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19)))
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        Mf (Function.update (env a) 19 decR) (Δ + diagDecodeRAMStateMem + 30) s)
      (fun s => ∃ a, Extra a s ∧ ArrOk cfg s.mem (ptr a) arr ∧ s0.mem.length ≤ ptr a ∧
        Mf (Function.update (Function.update (env a) 19 decR) 17 okOut)
          (Δ + diagDecodeRAMStateMem + 58) s) 16 :=
    dgSet_ok (Δ := Δ + diagDecodeRAMStateMem + 30) (Δ' := 28) (maxT := 16)
      (by decide) (by decide)
    (fun s ⟨a, hEx, ha, hp0, hmf⟩ => by
      let env1 := Function.update (env a) 19 decR
      have he17 : env1 17 = okIn := by
        dsimp only [env1]; rw [Function.update_of_ne (by decide)]; exact h17 a
      have he19 : env1 19 = decR := Function.update_self 19 decR (env a)
      have hmul : okIn * decR = okOut := by
        dsimp only [decR, okOut]
        rcases (by omega : okIn = 0 ∨ okIn = 1) with rfl | rfl <;>
          by_cases h2 : (decodeRAMStateVec f).isSome <;> simp [h2]
      have hsf : (MiniExpr.bin .mul (.var 17) (.var 19)).safe cfg witBits s.mem env1 :=
        ⟨oMl, trivial, trivial, by
          change env1 17 * env1 19 < 2 ^ cfg.W; rw [he17, he19, hmul]
          dsimp only [okOut]; split_ifs <;> [exact cW1; exact cW0]⟩
      have := hmf.2.2
      refine ⟨_, hmf, hsf, by dsimp only [MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
      have hev : (MiniExpr.bin .mul (.var 17) (.var 19)).eval cfg witBits s.mem env1 = okOut := by
        dsimp only [MiniExpr.eval, miniBinEval]; rw [he17, he19, hmul]
      rw [hev] at hf'
      exact ⟨a, hExtraFr a s s' hEx hfr, arrOk_frame_above hfpK hp0 hfr ha, hp0, hf'⟩)
  intro code
  exact mOkT (by omega : (diagDecodeRAMStateTime + 16) + 16 ≤ diagDecodeRAMStateTime + 36)
    (miniStateOk_seq hD hM)
private theorem diagRR_chkZero_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool}
    {fp prmPtr j n db hdr w R A u i L nl rw simEnd lim ok0' e19' e20' e21' e22' e23' Δ : ℕ}
    {s0 : MiniState} {vs cs : List ℕ} (hfpK : fp + 24 ≤ s0.mem.length)
    (hlim : lim ≤ 30) (hok0 : ok0' < 2) (hMem : s0.mem.length + Δ + 3200 ≤ cfg.maxMem) :
    let v := diagRRSw dataBits n db hdr w L rw j 0
    MiniStateOk lib (diagRRChkZero lim) cfg dataBits witBits
      (diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw simEnd
        Δ ok0' 0 e19' e20' e21' e22' e23')
      (diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw simEnd
        (Δ + 32 + lim * 100 + 18)
        (if ok0' = 1 ∧ ∀ t, t < lim → v t = 0 then 1 else 0) lim lim e20' e21' e22' e23')
      ((lim + 1) * 50 + 14) := by
  intro v; let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  have hvArrLen : vArr.length = 30 := by simp [vArr, diagRRVArr]
  have hvVal : ∀ (s : MiniState) vPtr, ArrOk cfg s.mem vPtr vArr → ∀ t (ht : t < 30),
      s.mem.getD (vPtr + t) 0 = v t := fun _ _ haV t ht => by
    have h := (haV.2.2 t (by rw [hvArrLen]; exact ht)).2.1
    rw [h]; simp [vArr, diagRRVArr, v]
  let VInv := diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  have hSetsZ : Mk lib cfg dataBits witBits (dgSets (K := 24) [(18, .const 0), (19, .const lim)])
      (VInv Δ ok0' 0 e19' e20' e21' e22' e23') (VInv (Δ + 32) ok0' 0 lim e20' e21' e22' e23') 14 :=
    fun {c' he' o' ms' b' rm' hc' hr' hl' hp'} ⟨vp, haV, hv0, hmf⟩ hct' =>
      miniStateOk_mono (fun _ h => h) (fun _ ⟨hf', ha'⟩ => ⟨vp, ha', hv0, hf'⟩) le_rfl
        (diagRR_sets1819_ok (Extra := fun s => ArrOk cfg s.mem vp vArr)
          (fun _ _ ha hfr => arrOk_frame_above hfpK hv0 hfr ha) (cW (by omega))
          (by funext x; fin_cases x <;> rfl) (by omega)) he' hc' hr' hl' hp' ⟨hmf, haV⟩ hct'
  have hLoopZ : Mk lib cfg dataBits witBits (dgProdLoopCode (K := 24) 17 18 19
      (.bin .eq (.load (.bin .add (.var 16) (.var 18))) (.const 0)))
      (fun s => ∃ env0, (∃ vp, env0 = Env (i + R * j) (R * A) vp ok0' 0 lim e20' e21' e22' e23' ∧
          ArrOk cfg s.mem vp vArr ∧ s0.mem.length ≤ vp) ∧ env0 19 = lim ∧ env0 18 = 0 ∧
        env0 17 < 2 ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 24 s0 env0 vs cs
          (Δ + 32) s)
      (fun s => ∃ env0 env1, (∃ vp, env0 = Env (i + R * j) (R * A) vp ok0' 0 lim e20' e21' e22'
          e23' ∧ ArrOk cfg s.mem vp vArr ∧ s0.mem.length ≤ vp) ∧
        (∀ r, r ≠ 17 → r ≠ 18 → env1 r = env0 r) ∧ env1 19 = lim ∧ env1 18 = lim ∧
        env1 17 = (if env0 17 = 1 ∧ ∀ t, t < lim → s.mem.getD (env0 16 + t) 0 = 0 then 1 else 0) ∧
        MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp 24 s0 env1 vs cs
          (Δ + 32 + lim * 100 + 18) s)
      ((lim + 1) * 50) :=
    dgArrZeroLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
    (okIdx := (17 : Fin 24)) (ptrIdx := 16) (idx := 18) (limIdx := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (limVal := lim) (baseΔ := Δ + 32)
    (maxIter := lim) le_rfl (by omega)
    (P := fun m env => ∃ vp, env = Env (i + R * j) (R * A) vp ok0' 0 lim e20' e21' e22' e23' ∧
      ArrOk cfg m vp vArr ∧ s0.mem.length ≤ vp)
    (fun _ _ _ ⟨vp, he, haV, hv0⟩ hfr => ⟨vp, he, arrOk_frame_above hfpK hv0 hfr haV, hv0⟩)
    (fun _ _ ⟨vp, he, haV, hv0⟩ => by
      subst he; have hlen := diagRR_arrLen haV hvArrLen hlim
      exact ⟨rfl, hlen, diagRR_arrLtW haV hvArrLen hlim,
        fun t ht => ⟨(haV.2.2 t (by rw [hvArrLen]; omega)).1,
          by change ¬ (fp ≤ vp + t ∧ vp + t < fp + 24); omega⟩⟩)
  intro code
  exact miniStateOk_mono (fun _ h => h)
    (fun s ⟨_, env1, ⟨vp, he0, haV, hv0⟩, hro, hlim', hidx', hok', hmf⟩ => (by
      subst he0
      have he1 : env1 = Env (i + R * j) (R * A) vp
          (if ok0' = 1 ∧ ∀ t, t < lim → v t = 0 then 1 else 0) lim lim e20' e21' e22' e23' := by
        funext x; fin_cases x <;> dsimp only <;> first
          | exact hok'.trans (by
              dsimp only [Env, diagUnpackEnv]
              exact if_congr (and_congr_right fun _ =>
                ⟨fun h t ht => (hvVal s vp haV t (by omega)).symm.trans (h t ht),
                 fun h t ht => (hvVal s vp haV t (by omega)).trans (h t ht)⟩) rfl rfl)
          | exact hidx' | exact hlim' | (apply hro <;> decide)
      rw [he1] at hmf; exact ⟨vp, haV, hv0, hmf⟩ :
        diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
          simEnd (Δ + 32 + lim * 100 + 18)
          (if ok0' = 1 ∧ ∀ t, t < lim → v t = 0 then 1 else 0) lim lim e20' e21' e22' e23' s))
    (by omega : 14 + (lim + 1) * 50 ≤ (lim + 1) * 50 + 14)
    (miniStateOk_seq hSetsZ (miniStateOk_mono
      (fun _ ⟨vp, haV, hv0, hmf⟩ => ⟨_, ⟨vp, rfl, haV, hv0⟩, rfl, rfl, hok0, hmf⟩)
      (fun _ h => h) le_rfl hLoopZ))
private theorem diagRamRowBool_none_mask {dataBits : ℕ → Bool}
    {n db hdr w R A u i L rw simEnd j : ℕ}
    {p0 : ProbeTuple} {st : RAMState}
    (hp0 : decodeProbeTuple (diagRRSw dataBits n db hdr w L rw j 0) 25 = some p0)
    (hpr : p0.rowNum = i + R * j) (hge : ¬ i + R * j < R * A) (hlt : i + R * j < simEnd)
    (hst : decodeRAMStateVec (diagRRSw dataBits n db hdr w L rw j 0) = some st)
    (hrl : i + R * j + 1 < simEnd)
    (hdm : diagMaskSlot L ((i + R * j) ^^^ (i + R * j + 1)) = none) :
    diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j = false := by
  have hv : ∀ off, readFinBE (fun x : Fin n => dataBits (db + x.val)) w
      (hdr + ((j * (4 * L) + 0) * rw + off) * w) = diagRRSw dataBits n db hdr w L rw j 0 off :=
    fun _ => readFinBE_eq_readBE_slice dataBits db w _
  dsimp only [diagRamRowBool]; simp_rw [hv, hp0, hst, hdm]
  simp only [hpr, ne_eq, not_true_eq_false, hge, Nat.not_le.mpr hlt, hrl, ↓reduceIte,
    Bool.and_false]
  cases stepRAMMicro w R A u (i + R * j) (diagRRSw dataBits n db hdr w L rw j 0 24 == 1) p0.val st
    <;> rfl
private theorem diagRR_nextSim_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {offReadBEData offMask offDecR offAlloc
      prmPtr j n db hdr w R A u i L nl rw simEnd Δ4 ΔEnd fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
      (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
      (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0)))
    (hDecR : MiniSubSpec diagDecodeRAMStateVecCode lib offDecR cfg dataBits witBits
      (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
      (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
      (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime))
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg dataBits witBits
      (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0)))
    (hAllocPre : ∀ sl cnt, sl < 4 * L → cnt ≤ 31 →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, 0, cnt])
    (hfpMin : cfg.minAddr ≤ fp) (hfpK : fp + 24 ≤ s0.mem.length)
    (_hw1 : 1 ≤ w) (hwPowW : 2 ^ w < 2 ^ cfg.W) (hL1 : 1 ≤ L) (hLW : L + 2 < cfg.W)
    (h4LW : 4 * L < 2 ^ cfg.W) (hrw31 : 31 ≤ rw) (hRuW : R * u < 2 ^ w) (hsE : simEnd ≤ R * u)
    {p0 : ProbeTuple} {st : RAMState} {ok0 initOk stepProbeOk : ℕ}
    (hp0 : decodeProbeTuple (diagRRSw dataBits n db hdr w L rw j 0) 25 = some p0)
    (hpr : p0.rowNum = i + R * j)
    (hst : decodeRAMStateVec (diagRRSw dataBits n db hdr w L rw j 0) = some st)
    (_hok0 : ok0 = if (decodeProbeTuple (diagRRSw dataBits n db hdr w L rw j 0) 25).isSome ∧
      diagRRSw dataBits n db hdr w L rw j 0 27 = i + R * j then 1 else 0)
    (hinitOk : initOk = if i + R * j = R * A then (if st = ramInitState then 1 else 0) else 1)
    (hstepProbeOk : stepProbeOk = if initOk = 1 ∧ ∃ p, stepRAMMicro w R A u (i + R * j)
        (diagRRSw dataBits n db hdr w L rw j 0 24 == 1) p0.val st = some p ∧ p0 = p.2
      then 1 else 0)
    (hcond : ¬ i + R * j < R * A ∧ i + R * j < simEnd) (hrl : i + R * j + 1 < simEnd)
    (hMem : s0.mem.length + ΔEnd + 4 ≤ cfg.maxMem)
    (hΔ : Δ4 + 22 + diagMaskMem L + diagAllocSlotMem w 25 + diagDecodeRAMStateMem + 3100 ≤ ΔEnd) :
    let v := diagRRSw dataBits n db hdr w L rw j 0
    let stepOpt := stepRAMMicro w R A u (i + R * j) (v 24 == 1) p0.val st
    let stepOk := stepOpt.isSome
    let stepSt := match stepOpt with | none => ramInitState | some p => p.1
    let stepPr := match stepOpt with
      | none => (⟨.dummy, 0, 0, false, 0⟩ : ProbeTuple) | some p => p.2
    Mk lib cfg dataBits witBits (diagRRNextSim offMask offDecR offAlloc)
      (fun s => ∃ x18 x19, diagRRVRInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr
        w R A u i L nl rw simEnd stepOk stepSt stepPr (Δ4 + 22) stepProbeOk x18 x19 0 s)
      (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl
        rw simEnd ΔEnd)
      (diagAllocSlotTime w 25 + diagMaskTime L + diagDecodeRAMStateTime + 1650) := by
  intro v stepOpt stepOk stepSt stepPr; let Mk := Mk lib cfg dataBits witBits
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  let asm := diagAllocSlotMem; let ast := diagAllocSlotTime; let drm := diagDecodeRAMStateMem
  let drt := diagDecodeRAMStateTime; let msm := diagMaskMem; let mst := diagMaskTime
  let r := i + R * j; let ra := R * A; let sw := diagRRSw dataBits n db hdr w L rw j
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  let E := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd r ra
  let BranchPost := diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w
    R A u i L nl rw simEnd
  let VRInv := diagRRVRInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L
    nl rw simEnd stepOk stepSt stepPr
  let VRRInv := diagRRVRRInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L
    nl rw simEnd stepOk stepSt stepPr
  let resVal := if diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j then 1 else 0
  let mask := r ^^^ (r + 1); let mSlot := diagMaskSlotCodeVal L mask
  let Δ5 := Δ4 + 22 + msm L + 50
  have hSRf : ∀ {m0' m1' : MiniState} {rp' : ℕ}, s0.mem.length ≤ rp' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) m0' m1' →
      StepRAMResOk cfg m0'.mem rp' stepOk stepSt stepPr →
      StepRAMResOk cfg m1'.mem rp' stepOk stepSt stepPr := fun _ hfr hSR =>
    stepRAMResOk_frameDisj hfr (fun _ _ _ => by omega) hSR
  have hMaskC : Mk (dgCall offMask (22 : Fin 24)
        [.var 10, .bin .bxor (.var 14) (.bin .add (.var 14) (.const 1))])
      (fun s => ∃ x18 x19, VRInv (Δ4 + 22) stepProbeOk x18 x19 0 s)
      (fun s => ∃ x18 x19, VRInv Δ5 stepProbeOk x18 x19 mSlot s) (mst L + 30) :=
    dgCallMaskSlot_ok hMask (maxExtra := msm L) (maxTime := mst L)
      (maxΔ := msm L + 50) (maxT := mst L + 30)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (fun s ⟨x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ => by
        have hargs : evalArgs cfg witBits s.mem (E vp stepProbeOk x18 x19 rp 0 0 0)
            [.var 10, .bin .bxor (.var 14) (.bin .add (.var 14) (.const 1))] = [L, mask] := rfl
        have := hmf.2.2
        refine ⟨_, hmf, ⟨trivial, ⟨oBx, trivial, ⟨oAd, trivial, cW (by decide), by
            change r + 1 < 2 ^ cfg.W; exact lt_trans (lt_of_lt_of_le (by omega) hRuW) hwPowW⟩,
            trivial⟩, trivial⟩, ⟨L, mask, hargs, hL1, hLW⟩, by rw [hargs]; exact le_rfl,
          by rw [hargs]; exact le_rfl,
          by rw [hargs]
             change s.mem.length + argsMemCost _ + msm L + 20 ≤ cfg.maxMem
             dsimp only [argsMemCost, MiniExpr.memCost, msm, asm, drm] at *; omega,
          fun _ _ hf' hfr ⟨_, _, hEqA, hRes⟩ => ?_⟩
        rw [hargs] at hEqA; cases hEqA; cases hRes
        have heq : Function.update (E vp stepProbeOk x18 x19 rp 0 0 0) 22 mSlot =
            E vp stepProbeOk x18 x19 rp 0 mSlot 0 := by funext x; fin_cases x <;> rfl
        rw [heq] at hf'
        exact ⟨x18, x19, vp, rp, arrOk_frame_above hfpK hv0 hfr haV, hv0, hrp0,
          hSRf hrp0 hfr hSR, hf'⟩)
  have hElseZ : Mk (dgSet (17 : Fin 24) (.const 0))
      (fun s => ¬ mSlot < 2 * L - 1 ∧ ∃ x18 x19, VRInv (Δ5 + 26) stepProbeOk x18 x19 mSlot s)
      (BranchPost ΔEnd) 10 := dgSet_ok (Δ' := 20) (maxT := 10) (by decide) (by decide)
      (fun _ ⟨hnlt, x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ => by
        have := hmf.2.2
        refine ⟨_, hmf, cW (by decide),
          by dsimp only [Δ5, msm, asm, drm, MiniExpr.memCost] at *; omega,
          fun _ hf' _ => ?_⟩
        have hdmNone : diagMaskSlot L mask = none := by
          cases hd : diagMaskSlot L mask with
          | none => rfl
          | some m => exact False.elim (hnlt (diagMaskSlotCodeVal_lt_iff.1.mpr (by simp [hd])))
        have hrz : resVal = 0 := by
          dsimp only [resVal]
          rw [diagRamRowBool_none_mask hp0 hpr hcond.1 hcond.2 hst hrl hdmNone]; rfl
        have heq : Function.update (E vp stepProbeOk x18 x19 rp 0 mSlot 0) 17 0 =
            E vp resVal x18 x19 rp 0 mSlot 0 := by
          funext x; fin_cases x <;> simp [Function.update, E, diagUnpackEnv, hrz]
        dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
        exact ⟨vp, x18, x19, rp, 0, mSlot, 0,
          mutFrameInv_mono_delta (by dsimp only [Δ5, msm] at *; omega) hf'⟩)
  have hThenB : Mk (dgSeqs [
        dgCall offAlloc (21 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
          .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25],
        dgCall offDecR (19 : Fin 24) [.var 21], dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19)),
        dgSets (K := 24) [(18, .const 0), (19, .const 24)],
        dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 21) (.var 18)))
          (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18)))))])
      (fun s => mSlot < 2 * L - 1 ∧ ∃ x18 x19, VRInv (Δ5 + 26) stepProbeOk x18 x19 mSlot s)
      (BranchPost ΔEnd) (ast w 25 + drt + 1590) := by
    by_cases hmsN : ¬ mSlot < 2 * L - 1
    · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
      intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hmsN
    have hms : mSlot < 2 * L - 1 := (by omega); let mFin : Fin (2 * L - 1) := ⟨mSlot, hms⟩
    have hmFin : diagMaskSlot L mask = some mFin := diagMaskSlotCodeVal_lt_iff.2 hms
    let rcvArr := (List.range 25).map (sw (3 + 2 * mSlot))
    have hrcvLen : rcvArr.length = 25 := by simp [rcvArr]
    let rcvF : ℕ → ℕ := fun off => if off < rw then sw (3 + 2 * mFin.val) off else 0
    have hrcvEq : ∀ o, o < 25 → sw (3 + 2 * mSlot) o = rcvF o := fun o ho => by
      dsimp only [rcvF]; rw [if_pos (by omega)]
    let decR2 := if (decodeRAMStateVec rcvF).isSome then 1 else 0
    let ok2 := if stepProbeOk = 1 ∧ (decodeRAMStateVec rcvF).isSome then 1 else 0
    let Δ6 := Δ5 + 26 + asm w 25 + 120; let Δ7 := Δ6 + drm + 30
    have hAl : Mk (dgCall offAlloc (21 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
          .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25])
        (fun s => mSlot < 2 * L - 1 ∧ ∃ x18 x19, VRInv (Δ5 + 26) stepProbeOk x18 x19 mSlot s)
        (fun s => ∃ x18 x19, VRRInv rcvArr Δ6 stepProbeOk x18 x19 mSlot s) (ast w 25 + 60) :=
      dgCallAllocSlot_ok hAlloc (maxExtra := asm w 25) (maxTime := ast w 25)
        (maxΔ := asm w 25 + 120) (maxT := ast w 25 + 60)
        (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
        (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
        (fun s ⟨_, x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ => by
          have h4LW' : 3 + 2 * mSlot < 4 * L := by omega
          have h4LW'' : 3 + 2 * mSlot < 2 ^ cfg.W := lt_trans h4LW' h4LW
          have has : argsSafe cfg witBits s.mem (E vp stepProbeOk x18 x19 rp 0 mSlot 0)
              [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
                .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25] :=
            ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ⟨oAd, cW (by decide),
              ⟨oMl, cW (by decide), trivial, lt_of_le_of_lt (by
                change 2 * mSlot ≤ 3 + 2 * mSlot; omega) h4LW''⟩,
              h4LW''⟩, cW (by decide), cW (by decide), trivial⟩
          have hargs : evalArgs cfg witBits s.mem (E vp stepProbeOk x18 x19 rp 0 mSlot 0)
              [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
                .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25] =
              [n, db, hdr, w, L, rw, j, 3 + 2 * mSlot, 0, 25] := rfl
          have := hmf.2.2
          refine ⟨_, hmf, has, by rw [hargs]; exact hAllocPre (3 + 2 * mSlot) 25 h4LW' (by decide),
            by rw [hargs]; exact le_rfl, by rw [hargs]; exact le_rfl,
            by rw [hargs]
               change s.mem.length + argsMemCost _ + asm w 25 + 20 ≤ cfg.maxMem
               dsimp only [argsMemCost, MiniExpr.memCost, Δ5, asm, msm, drm] at *; omega,
            fun s' rcvP hf' hfr ⟨_, _, _, _, _, _, _, _, _, _, rcvP', hEqA, hRes, hlp, harr⟩ => ?_⟩
          rw [hargs] at hEqA; cases hEqA; cases hRes
          have heq : Function.update (E vp stepProbeOk x18 x19 rp 0 mSlot 0) 21 rcvP =
              E vp stepProbeOk x18 x19 rp rcvP mSlot 0 := by funext x; fin_cases x <;> rfl
          rw [heq] at hf'
          simp only [Nat.zero_add] at harr
          have harr' : ArrOk cfg s'.mem rcvP rcvArr := harr
          exact ⟨x18, x19, vp, rp, rcvP, arrOk_frame_above hfpK hv0 hfr haV, harr', hv0, hrp0,
            le_trans hmf.2.1.1 hlp, hSRf hrp0 hfr hSR,
            mutFrameInv_mono_delta (by dsimp only [Δ6]; omega) hf'⟩)
    have hDec2Mul2 : Mk
        (seqMini (dgCall offDecR (19 : Fin 24)
          [.var 21]) (dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19))))
        (fun s => ∃ x18 x19, VRRInv rcvArr Δ6 stepProbeOk x18 x19 mSlot s)
        (fun s => ∃ x18, VRRInv rcvArr (Δ7 + 28) ok2 x18 decR2 mSlot s) (drt + 36) :=
      miniStateOk_mono
        (fun _ ⟨x18, x19, vp, rp, rcvP, haV, haR, hv0, hrp0, hrc0, hSR, hmf⟩ =>
          ⟨(vp, rp, rcvP, x18, x19), ⟨haV, hv0, hrp0, hSR⟩, haR, hrc0, hmf⟩)
        (fun _ ⟨(vp, rp, rcvP, x18, x19), ⟨haV, hv0, hrp0, hSR⟩, haR, hrc0, hmf⟩ => by
          have heq : Function.update (Function.update (E vp stepProbeOk x18 x19 rp rcvP mSlot 0) 19
              decR2) 17 ok2 = E vp ok2 x18 decR2 rp rcvP mSlot 0 := by
            funext x; fin_cases x <;> rfl
          rw [heq] at hmf; exact ⟨x18, vp, rp, rcvP, haV, haR, hv0, hrp0, hrc0, hSR, hmf⟩) le_rfl
        (diagRR_decRSet_ok hDecR hfpK (fun (vp, rp, _, _, _) s => ArrOk cfg s.mem vp vArr ∧
            s0.mem.length ≤ vp ∧ s0.mem.length ≤ rp ∧
            StepRAMResOk cfg s.mem rp stepOk stepSt stepPr)
          (fun (_, _, _, _, _) _ _ ⟨haV, hv0, hrp0, hSR⟩ hfr =>
            ⟨arrOk_frame_above hfpK hv0 hfr haV, hv0, hrp0, hSRf hrp0 hfr hSR⟩)
          21 rcvArr (by rw [hrcvLen]) rcvF
          (fun _ _ haR o ho => by
            rw [(haR.2.2 o (by rw [hrcvLen]; exact ho)).2.1]; simp [rcvArr, hrcvEq o ho])
          (fun (_, _, rcvP, _, _) => rcvP)
          (fun (vp, rp, rcvP, x18, x19) => E vp stepProbeOk x18 x19 rp rcvP mSlot 0)
          stepProbeOk Δ6 (by rw [hstepProbeOk]; split_ifs <;> decide)
          (fun _ => rfl) (fun _ => rfl) (by dsimp only [Δ6, Δ5, asm, msm, drm] at *; omega))
    have hSetsProd : Mk (dgSets (K := 24) [(18, .const 0), (19, .const 24)])
        (fun s => ∃ x18, VRRInv rcvArr (Δ7 + 28) ok2 x18 decR2 mSlot s)
        (VRRInv rcvArr (Δ7 + 60) ok2 0 24 mSlot) 14 :=
      fun {c' he' o' ms' b' rm' hc' hr' hl' hp'}
          ⟨x18, vp, rp, rcvP, haV, haR, hv0, hrp0, hrc0, hSR, hmf⟩ hct' =>
        miniStateOk_mono (fun _ h => h)
          (fun _ ⟨hf', haV', ha', hsr'⟩ =>
            ⟨vp, rp, rcvP, haV', ha', hv0, hrp0, hrc0, hsr', hf'⟩) le_rfl
          (diagRR_sets1819_ok (Extra := fun s => ArrOk cfg s.mem vp vArr ∧
              ArrOk cfg s.mem rcvP rcvArr ∧ StepRAMResOk cfg s.mem rp stepOk stepSt stepPr)
            (fun _ _ ⟨hav, ha, hsr⟩ hfr =>
              ⟨arrOk_frame_above hfpK hv0 hfr hav, arrOk_frame_above hfpK hrc0 hfr ha,
                hSRf hrp0 hfr hsr⟩)
            (cW (by decide)) (by funext x; fin_cases x <;> rfl)
            (by dsimp only [Δ7, Δ6, Δ5, asm, msm, drm] at *; omega))
          he' hc' hr' hl' hp' ⟨hmf, haV, haR, hSR⟩ hct'
    have hProd : Mk (dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load
      (.bin .add (.var 21) (.var 18)))
          (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18))))))
        (VRRInv rcvArr (Δ7 + 60) ok2 0 24 mSlot) (BranchPost ΔEnd) 1475 := by
      open Classical in
      have hPL : Mk (dgProdLoopCode (K := 24) 17 18 19 (.bin .eq
            (.load (.bin .add (.var 21) (.var 18)))
            (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18))))))
          (fun s => ∃ env0, (∃ vp rp rcvP, env0 = E vp ok2 0 24 rp rcvP mSlot 0 ∧
            ArrOk cfg s.mem rcvP rcvArr ∧ s0.mem.length ≤ rcvP ∧ s0.mem.length ≤ rp ∧
            rp + 30 < 2 ^ cfg.W ∧ StepRAMResOk cfg s.mem rp stepOk stepSt stepPr) ∧
            env0 19 = 24 ∧ env0 18 = 0 ∧ env0 17 < 2 ∧ Mf env0 (Δ7 + 60) s)
          (fun s => ∃ env0 env1, (∃ vp rp rcvP, env0 = E vp ok2 0 24 rp rcvP mSlot 0 ∧
            ArrOk cfg s.mem rcvP rcvArr ∧ s0.mem.length ≤ rcvP ∧ s0.mem.length ≤ rp ∧
            rp + 30 < 2 ^ cfg.W ∧ StepRAMResOk cfg s.mem rp stepOk stepSt stepPr) ∧
            (∀ k, k ≠ 17 → k ≠ 18 → env1 k = env0 k) ∧ env1 19 = 24 ∧ env1 18 = 24 ∧
            (env1 17 = if env0 17 = 1 ∧ ∀ t, 0 ≤ t → t < 24 →
              s.mem.getD (env0 21 + t) 0 = s.mem.getD (env0 20 + (1 + t)) 0 then 1 else 0) ∧
            Mf env1 (Δ7 + 60 + 24 * 110 + 18) s) 1475 := by
        intro code
        exact miniStateOk_mono (fun _ h => h)
          (fun _ ⟨e0, e1, hP, hro, h19, h18, h17, hmf⟩ =>
            ⟨e0, e1, hP, hro, h19, h18,
              by rw [h17]; split_ifs with h1 <;> rfl, hmf⟩) le_rfl
          (dgProdLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
         (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
         (okIdx := (17 : Fin 24)) (idx := 18) (limIdx := 19)
         (predE := .bin .eq (.load (.bin .add (.var 21) (.var 18)))
           (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18)))))
         (by decide) (by decide) (by decide)
         (P := fun m env0 => ∃ vp rp rcvP, env0 = E vp ok2 0 24 rp rcvP mSlot 0 ∧
           ArrOk cfg m rcvP rcvArr ∧ s0.mem.length ≤ rcvP ∧ s0.mem.length ≤ rp ∧
           rp + 30 < 2 ^ cfg.W ∧ StepRAMResOk cfg m rp stepOk stepSt stepPr)
         (test := fun m env0 t => m.getD (env0 21 + t) 0 = m.getD (env0 20 + (1 + t)) 0)
         (startVal := 0) (limVal := 24) (baseΔ := Δ7 + 60) (iterΔ := 110) (stepTime := 48)
         (maxIter := 24) (maxTotalTime := 1475) (by decide) le_rfl (by decide) (by decide)
         (by decide) (by dsimp only [Δ7, Δ6, Δ5, asm, msm, drm] at *; omega)
         (fun _ _ _ ⟨vp, rp, rcvP, he0, haR, hrc0, hrp0, hrpW, hSR⟩ hfr =>
           ⟨vp, rp, rcvP, he0, arrOk_frame_above hfpK hrc0 hfr haR, hrc0, hrp0, hrpW,
             hSRf hrp0 hfr hSR⟩)
         (fun _ _ _ t _ ht ⟨_, rp, rcvP, he0, haR, _, _, _, hSR⟩ hfr => by
           have hg1 := memFrame_getD hfr (by have := haR.1; rw [hrcvLen] at this; omega) (by omega)
             (haR.2.2 t (by rw [hrcvLen]; omega)).1
           have hg2 := memFrame_getD hfr (by have := hSR.1; omega) (by omega)
             (hSR.2.1 (1 + t) (by omega))
           simpa [he0, E, diagUnpackEnv] using congr_arg₂ (· = ·) hg1 hg2)
         (fun s env _ k hk ⟨_, rp, rcvP, he0, haR, _, _, hrpW, hSR⟩ _ hidx _ hro => by
           have e20 : env 20 = rp := by rw [hro 20 (by decide) (by decide), he0]; rfl
           have e21 : env 21 = rcvP := by rw [hro 21 (by decide) (by decide), he0]; rfl
           have hlR := diagRR_arrLen haR hrcvLen (by omega : k + 1 ≤ 25)
           have hwR := diagRR_arrLtW haR hrcvLen (by omega : k ≤ 25)
           have hlenP : rp + (1 + k) < s.mem.length := by have := hSR.1; omega
           refine ⟨⟨oEq, ⟨⟨oAd, trivial, trivial,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e21, hidx, Nat.zero_add]
                    exact hwR⟩,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e21, hidx, Nat.zero_add]; omega,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e21, hidx, Nat.zero_add]
                    exact (haR.2.2 k (by rw [hrcvLen]; omega)).1⟩,
               ⟨⟨oAd, trivial, ⟨oAd, cW (by decide), trivial,
                   by dsimp only [MiniExpr.eval, miniBinEval]; rw [hidx, Nat.zero_add]
                      exact cW (by omega)⟩,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e20, hidx, Nat.zero_add]
                    exact lt_of_le_of_lt (by omega : rp + (1 + k) ≤ rp + 30) hrpW⟩,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e20, hidx, Nat.zero_add]
                    exact hlenP,
                 by dsimp only [MiniExpr.eval, miniBinEval]; rw [e20, hidx, Nat.zero_add]
                    exact hSR.2.1 (1 + k) (by omega)⟩, trivial⟩, ?_⟩
           simp only [MiniExpr.eval, miniBinEval, e21, e20, hidx, Nat.zero_add, he0, E,
             diagUnpackEnv]))
      intro code
      exact miniStateOk_mono
        (fun s ⟨vp, rp, rcvP, _, haR, _, hrp0, hrc0, hSR, hmf⟩ =>
          ⟨_, ⟨vp, rp, rcvP, rfl, haR, hrc0, hrp0,
              lt_of_le_of_lt hSR.1 (lt_of_le_of_lt
                (by have := hmf.2.2; dsimp only [Δ7, Δ6, Δ5, asm, msm, drm] at *; omega :
                  s.mem.length ≤ cfg.maxMem)
                cfg.hMaxW), hSR⟩,
            rfl, rfl, by change ok2 < 2; dsimp only [ok2]; split_ifs <;> decide, hmf⟩)
        (fun s ⟨_, env1, ⟨vp, rp, rcvP, he0, haR, _, _, _, hSR⟩, hro, _, _, hok17, hmf⟩ => by
          subst he0
          have h24Eq : ∀ t, t < 24 → s.mem.getD (rcvP + t) 0 = rcvF t := fun t ht => by
            rw [(haR.2.2 t (by rw [hrcvLen]; omega)).2.1]
            simp only [rcvArr, List.getElem_map, List.getElem_range]
            exact hrcvEq t (by omega)
          have hMatch : env1 17 = resVal := by
            have hsw : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = v := rfl
            have hsw24 : readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + 24) * w) = v 24 := rfl
            have hnr : ¬ simEnd ≤ r := by omega
            have hrne : ¬ p0.rowNum ≠ r := by omega
            have hrb : diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j =
                match stepOpt with
                | none => false
                | some p =>
                  let initOkB := if r = ra then decide (st = ramInitState) else true
                  let probeOkB := decide (p0 = p.2)
                  let nextOkB := match decodeRAMStateVec rcvF with
                    | none => false | some stNext => decide (stNext = p.1)
                  initOkB && probeOkB && nextOkB := by
              dsimp only [diagRamRowBool]
              rw [hsw, hsw24, hp0]; dsimp only
              rw [if_neg hrne, if_neg hcond.1, if_neg hnr, hst]
              dsimp only [stepOpt]
              cases stepRAMMicro w R A u (i + R * j) (v 24 == 1) p0.val st with
              | none => rfl
              | some p =>
                dsimp only; rw [if_pos hrl, hmFin]; dsimp only
                congr 1
            rw [hok17]; dsimp only [resVal, E, diagUnpackEnv]; simp only [hrb]
            cases hOpt : stepOpt with
            | none =>
              have hsp0 : stepProbeOk = 0 := by
                rw [hstepProbeOk, if_neg]; rintro ⟨_, p, hc, _⟩
                rw [show stepRAMMicro w R A u (i + R * j)
                  (diagRRSw dataBits n db hdr w L rw j 0 24 == 1) p0.val st = none from hOpt]
                  at hc
                cases hc
              have hok0' : ok2 = 0 := by dsimp only [ok2]; rw [hsp0]; rfl
              rw [hok0']; exact if_neg (by rintro ⟨h, _⟩; exact Nat.zero_ne_one h)
            | some p =>
              have hSRO : StepRAMResOk cfg s.mem rp true p.1 p.2 :=
                ⟨hSR.1, hSR.2.1,
                 by simpa [stepOk, stepOpt, hOpt] using hSR.2.2.1,
                 fun _ => by
                   have h2 := hSR.2.2.2
                   simp only [stepOk, stepSt, stepPr, stepOpt, hOpt, Option.isSome_some,
                     forall_const] at h2 ⊢
                   exact h2⟩
              dsimp only
              cases hdR : decodeRAMStateVec rcvF with
              | none =>
                have hok0' : ok2 = 0 := by
                  dsimp only [ok2]; rw [hdR]; exact if_neg (by simp)
                simp only [hok0', Bool.and_false, ↓reduceIte, Bool.false_eq_true]
                exact if_neg (by rintro ⟨h, _⟩; exact Nat.zero_ne_one h)
              | some stNext =>
                have heqSt := decodeRAMStateVec_eq_stepRAM_iff hdR hSRO
                have h24Iff : (∀ t, 0 ≤ t → t < 24 →
                    s.mem.getD (rcvP + t) 0 = s.mem.getD (rp + (1 + t)) 0) ↔ stNext = p.1 := by
                  rw [heqSt]; exact ⟨fun h t ht => by
                    rw [← h24Eq t ht, Nat.add_assoc]; exact h t (Nat.zero_le _) ht,
                    fun h t _ ht => by rw [h24Eq t ht, ← Nat.add_assoc]; exact h t ht⟩
                have hok2s : ok2 = if stepProbeOk = 1 then 1 else 0 := by
                  dsimp only [ok2]; rw [hdR]; simp only [Option.isSome_some, and_true]
                have hiIff : initOk = 1 ↔
                    (if r = ra then decide (st = ramInitState) else true) = true := by
                  rw [hinitOk]; by_cases hr : r = ra <;> by_cases hs : st = ramInitState <;>
                    simp [r, ra, hr, hs]
                simp only [hok2s, h24Iff]
                by_cases hsP : stepProbeOk = 1
                · have h1 : initOk = 1 ∧ p0 = p.2 := by
                    rw [hstepProbeOk] at hsP; split_ifs at hsP with h
                    rcases h.2 with ⟨_, hc, hpe⟩
                    rw [show stepRAMMicro w R A u (i + R * j)
                      (diagRRSw dataBits n db hdr w L rw j 0 24 == 1) p0.val st = some p
                      from hOpt] at hc
                    cases hc; exact ⟨h.1, hpe⟩
                  simp only [hsP, ↓reduceIte, true_and, hiIff.mp h1.1, h1.2, decide_true,
                    Bool.true_and, decide_eq_true_eq]
                · have hm : stepRAMMicro w R A u r (v 24 == 1) p0.val st = some p := hOpt
                  have hfBool : ((if r = ra then decide (st = ramInitState) else true) &&
                      decide (p0 = p.2) && decide (stNext = p.1)) = false := by
                    by_cases hi : initOk = 1
                    · have hnp : p0 ≠ p.2 := fun heq =>
                        hsP (by rw [hstepProbeOk, if_pos ⟨hi, p, hm, heq⟩])
                      simp [hnp]
                    · have hni : (if r = ra then decide (st = ramInitState) else true) = false :=
                        by cases hb : (if r = ra then decide (st = ramInitState) else true)
                           · rfl
                           · exact absurd (hiIff.mpr hb) hi
                      simp [hni]
                  simp only [hsP, ↓reduceIte, hfBool, Bool.false_eq_true]
                  exact if_neg (by rintro ⟨h, _⟩; exact Nat.zero_ne_one h)
          have he1 : env1 = E vp resVal (env1 18) (env1 19) rp rcvP mSlot 0 := by
            funext x; fin_cases x <;> first | exact hMatch | rfl |
              exact hro _ (by decide) (by decide)
          rw [he1] at hmf
          exact ⟨vp, env1 18, env1 19, rp, rcvP, mSlot, 0,
            mutFrameInv_mono_delta (by dsimp only [Δ7, Δ6, Δ5, asm, msm, drm] at *; omega) hmf⟩)
        le_rfl hPL
    have hThenTail : Mk (seqMini (seqMini (dgCall offDecR (19 : Fin 24) [.var 21])
          (dgSet 17 (.bin .mul (.var 17) (.var 19))))
        (seqMini (dgSets (K := 24) [(18, .const 0), (19, .const 24)])
          (dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 21) (.var 18)))
            (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18))))))))
        (fun s => ∃ x18 x19, VRRInv rcvArr Δ6 stepProbeOk x18 x19 mSlot s) (BranchPost ΔEnd)
        ((drt + 36) + (14 + 1475)) :=
      miniStateOk_seq hDec2Mul2 (miniStateOk_seq hSetsProd hProd)
    rw [dgSeqMini_assoc] at hThenTail; dsimp only [dgSeqs]
    exact mOkT (show (ast w 25 + 60) + ((drt + 36) + (14 + 1475)) ≤ ast w 25 + drt + 1590 by
      linarith) (miniStateOk_seq hAl hThenTail)
  have hIfSlot : Mk (seqMini ((MiniExpr.bin .lt (.var 22)
        (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).compile 0)
      (ifJzMini (dgSet (17 : Fin 24) (.const 0)) (dgSeqs [
        dgCall offAlloc (21 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
          .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), .const 0, .const 25],
        dgCall offDecR (19 : Fin 24) [.var 21],
        dgSet (17 : Fin 24) (.bin .mul (.var 17) (.var 19)),
        dgSets (K := 24) [(18, .const 0), (19, .const 24)],
        dgProdLoopCode (K := 24) 17 18 19 (.bin .eq (.load (.bin .add (.var 21) (.var 18)))
          (.load (.bin .add (.var 20) (.bin .add (.const 1) (.var 18)))))])))
      (fun s => ∃ x18 x19, VRInv Δ5 stepProbeOk x18 x19 mSlot s) (BranchPost ΔEnd)
      (ast w 25 + drt + 1620) :=
    diagRR_ifLt_ok hfpMin hMem
    (condE := (.bin .lt (.var 22) (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) :
      MiniExpr 24))
    (lh := mSlot) (rh := 2 * L - 1)
    (P := fun s => ∃ x18 x19, VRInv Δ5 stepProbeOk x18 x19 mSlot s)
    (BThen := 10) (BElse := ast w 25 + drt + 1590) (maxT := ast w 25 + drt + 1620)
    (by
      have hc : (MiniExpr.bin .lt (.var 22)
        (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).timeCost ≤ 15 :=
        by decide
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (max_le
        (Nat.le_trans (by decide) (Nat.le_add_left 1590 (ast w 25 + drt))) le_rfl) _) 2)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hc _) 2)
          ((Nat.le_of_eq (by ring : 15 + (ast w 25 + drt + 1590) + 2 =
            ast w 25 + drt + 1607)).trans (Nat.add_le_add_left (by decide) _))))
    (fun _ ⟨x18, x19, vp, rp, haV, hv0, hrp0, hSR,
        hmf⟩ => by
      have h2LW : 2 * L < 2 ^ cfg.W := lt_of_le_of_lt (by omega : 2 * L ≤ 4 * L) h4LW
      refine ⟨_, _, hmf, ⟨oLt, trivial, ⟨oSb, ⟨oMl, cW2, trivial, h2LW⟩, cW1, trivial⟩, trivial⟩,
        rfl, by have := hmf.2.2; dsimp only [MiniExpr.memCost, Δ5, msm, asm, drm] at *; omega,
        fun _ hfr hmf' => by
          have ha' := arrOk_frame_above hfpK hv0 hfr haV; have hsr' := hSRf hrp0 hfr hSR
          exact ⟨fun h => ⟨h, x18, x19, vp, rp, ha', hv0, hrp0, hsr', hmf'⟩,
            fun h => ⟨h, x18, x19, vp, rp, ha', hv0, hrp0, hsr', hmf'⟩⟩⟩)
    hElseZ hThenB
  dsimp only [diagRRNextSim, dgSeqs]; intro code'
  exact mOkT (show (mst L + 30) + (ast w 25 + drt + 1620) ≤ ast w 25 + mst L + drt + 1650 by
    linarith) (miniStateOk_seq hMaskC hIfSlot)
private theorem diagRR_ltZ {a b : ℕ} (h : (if a < b then (1 : ℕ) else 0) = 0) : ¬ a < b := by
  split_ifs at h with c; exact c
private theorem diagRR_ltNz {a b : ℕ} (h : (if a < b then (1 : ℕ) else 0) ≠ 0) : a < b := by
  split_ifs at h with c
  · exact c
  · exact absurd rfl h
def diagCheckRamRowCode (offReadBEData offMask offDecP offDecR offStepRAM offAlloc : ℕ) :
    List MiniInstr := seqMini (allocFrameProg 4 24)
    (diagCheckRamRowBody offReadBEData offMask offDecP offDecR offStepRAM offAlloc)
def diagCheckRamRowBodyMem (w L : ℕ) : ℕ :=
  diagAllocSlotMem w 30 + diagAllocSlotMem w 25 + diagMaskMem L + diagStepRAMMicroMem +
    2 * diagDecodeRAMStateMem + diagDecodeProbeMem + w * 140 + 9500
def diagCheckRamRowBodyTime (w L : ℕ) : ℕ :=
  diagAllocSlotTime w 30 + diagAllocSlotTime w 25 + diagMaskTime L + diagStepRAMMicroTime +
    2 * diagDecodeRAMStateTime + diagDecodeProbeTime + w * 80 + 7500
def diagCheckRamRowMem (w L : ℕ) : ℕ := 24 + 4 + 14 * 4 + diagCheckRamRowBodyMem w L
def diagCheckRamRowTime (w L : ℕ) : ℕ := 2 + 6 * 4 + diagCheckRamRowBodyTime w L
def DiagCheckRamRowPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ prmPtr j n db hdr w R A u i L nl rw U simEnd, args = [prmPtr, j, w, L] ∧ j < u ∧
    DiagPrmOk cfg m0 prmPtr n db hdr w R A u i L nl rw U simEnd
def DiagCheckRamRowPost (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args res : List ℕ) : Prop :=
  ∃ prmPtr j w L, args = [prmPtr, j, w, L] ∧ ∀ n db hdr R A u i nl rw U simEnd,
    DiagPrmOk cfg m0 prmPtr n db hdr w R A u i L nl rw U simEnd → j < u →
    res = [if diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j then 1 else 0]
private theorem diagRR_ifOuter_time (a b : ℕ) :
    9 + max (b + 3300) (a + 1650) + 2 ≤ a + b + 3400 := by omega
private theorem diagRR_descr_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {offReadBEData : ℕ}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib offReadBEData cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    {fp prmPtr j n db hdr w R A u i L nl rw simEnd decPVal : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hfpK : fp + 24 ≤ s0.mem.length)
    (hs0Max : s0.mem.length + diagCheckRamRowBodyMem w L ≤ cfg.maxMem)
    (hw1 : 1 ≤ w) (hwPowW : 2 ^ w < 2 ^ cfg.W) (hdbM : db + n ≤ cfg.M)
    (hhdr : hdr = (4 + A) * w) (hBit : hdr + 4 * L * u * rw * w ≤ n) (hnW : n < 2 ^ cfg.W) :
    let asm := diagAllocSlotMem; let drm := diagDecodeRAMStateMem
    let dpm := diagDecodeProbeMem; let msm := diagMaskMem; let srm := diagStepRAMMicroMem
    let v := diagRRSw dataBits n db hdr w L rw j 0
    let r := i + R * j; let ra := R * A
    let Δ0 := 532 + asm w 30 + dpm
    let ok0 := if (decodeProbeTuple v 25).isSome ∧ v 27 = r then 1 else 0
    let ΔEnd := asm w 30 + asm w 25 + msm L + srm + 2 * drm + dpm + w * 140 + 9480
    Mk lib cfg dataBits witBits (diagRRDescr offReadBEData)
      (fun s => r < ra ∧ diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
        i L nl rw simEnd (Δ0 + 18) ok0 0 decPVal 0 0 0 0 s)
      (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
        i L nl rw simEnd ΔEnd) (w * 80 + 1650) := by
  intro asm drm dpm msm srm v r ra Δ0 ok0 ΔEnd
  let Mk := Mk lib cfg dataBits witBits
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  have hvArrLen : vArr.length = 30 := by simp [vArr, diagRRVArr]
  let chkZero := diagRRChkZero; let ldOff := diagRRLd; let eqLd := diagRREqLd
  let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd; let ER := Env r ra
  let VInv := diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  let BranchPost := diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
    i L nl rw simEnd
  let resBool := diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j
  let resVal := if resBool then 1 else 0
  have bpMono : ∀ {Δ1 Δ2 : ℕ}, Δ1 ≤ Δ2 → ∀ {s}, BranchPost Δ1 s → BranchPost Δ2 s :=
    fun hle _ ⟨vp, x18, x19, x20, x21, x22, x23, hf⟩ =>
      ⟨vp, x18, x19, x20, x21, x22, x23, mutFrameInv_mono_delta hle hf⟩
  intro code'
  by_cases hrRA : r < ra
  · dsimp only [diagRRDescr]
    let Δ1 := Δ0 + 18 + 32 + 25 * 100 + 18
    let dVal := readBigEndian w (fun t => if t < n then dataBits (db + t) else false)
      ((4 + r / R) * w)
    have hrDiv : r / R < A := Nat.div_lt_of_lt_mul hrRA
    have h4A : 4 + A ≤ hdr := by rw [hhdr]; exact Nat.le_mul_of_pos_right _ hw1
    have h4rA : 4 + r / R < 2 ^ cfg.W :=
      lt_of_le_of_lt (by omega : 4 + r / R ≤ hdr) (lt_of_le_of_lt (by omega : hdr ≤ n) hnW)
    have h4rw : (4 + r / R) * w + w ≤ hdr := by
      have hm := Nat.mul_le_mul_right w (by omega : 4 + r / R + 1 ≤ 4 + A)
      rw [Nat.add_mul, Nat.one_mul] at hm; rw [hhdr]; exact hm
    have h4rwW : (4 + r / R) * w < 2 ^ cfg.W :=
      lt_of_le_of_lt (by omega : (4 + r / R) * w ≤ hdr)
        (lt_of_le_of_lt (by omega : hdr ≤ n) hnW)
    open Classical in
    let ok1 := if ok0 = 1 ∧ ∀ t, t < 25 → v t = 0 then 1 else 0
    have h1 : Mk (chkZero 25) (fun s => r < ra ∧ VInv (Δ0 + 18) ok0 0 decPVal 0 0 0 0 s)
        (VInv Δ1 ok1 25 25 0 0 0 0) 1314 :=
      miniStateOk_mono (fun _ h => h.2) (fun _ h => by convert h) (by decide)
        (diagRR_chkZero_ok (lim := 25) (ok0' := ok0) (e19' := decPVal) (e20' := 0)
          (e21' := 0) (e22' := 0) (e23' := 0) (Δ := Δ0 + 18) hfpK (by decide)
          (by dsimp only [ok0]; split_ifs <;> decide)
          (by have hle : Δ0 + 18 + 3200 ≤ diagCheckRamRowBodyMem w L := by
                dsimp only [Δ0, asm, dpm, diagCheckRamRowBodyMem]; omega
              rw [Nat.add_assoc, Nat.add_assoc]
              exact le_trans (Nat.add_le_add_left
                (by rw [← Nat.add_assoc]; exact hle) s0.mem.length) hs0Max))
    have h2 : Mk (dgCall (K := 24) offReadBEData 23 [.var 5,
          .bin .mul (.bin .add (.const 4) (.bin .div (.var 14) (.var 6))) (.var 5),
          .var 3, .var 2]) (VInv Δ1 ok1 25 25 0 0 0 0)
        (VInv (Δ1 + w * 140 + 302) ok1 25 25 0 0 0 dVal) (w * 80 + 170) :=
      dgCallPure_ok hReadBE (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl) (iOut := 23)
      (argEs := [.var 5, .bin .mul (.bin .add (.const 4) (.bin .div (.var 14) (.var 6)))
        (.var 5), .var 3, .var 2])
      (P := VInv Δ1 ok1 25 25 0 0 0 0) (Q := VInv (Δ1 + w * 140 + 302) ok1 25 25 0 0 0 dVal)
      (Δ := Δ1) (maxExtra := w * 140 + 226) (maxTime := w * 80 + 135)
      (maxΔ := w * 140 + 302) (maxT := w * 80 + 170)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega) (fun s ⟨vp, haV, hv0, hmf⟩ => by
        have hRne : R ≠ 0 := by intro h; dsimp only [ra] at hrRA; rw [h, Nat.zero_mul] at hrRA
                                omega
        have hdiv : miniBinEval .div r R = r / R := if_neg hRne
        have has : argsSafe cfg witBits s.mem (ER vp ok1 25 25 0 0 0 0) [.var 5, .bin .mul
            (.bin .add (.const 4) (.bin .div (.var 14) (.var 6))) (.var 5), .var 3, .var 2] :=
          ⟨trivial, ⟨oMl, ⟨oAd, cW (by decide), ⟨oDv, trivial, trivial, trivial⟩,
            by dsimp only [MiniBinSafe, MiniExpr.eval, ER, Env, diagUnpackEnv]
               rw [hdiv]; exact h4rA⟩, trivial,
            by dsimp only [MiniBinSafe, MiniExpr.eval, ER, Env, diagUnpackEnv]
               rw [hdiv]; exact h4rwW⟩,
            trivial, trivial, trivial⟩
        have hargs : evalArgs cfg witBits s.mem (ER vp ok1 25 25 0 0 0 0) [.var 5, .bin .mul
            (.bin .add (.const 4) (.bin .div (.var 14) (.var 6))) (.var 5), .var 3, .var 2] =
            [w, (4 + r / R) * w, db, n] := by
          dsimp only [evalArgs, List.map, MiniExpr.eval, ER, Env, diagUnpackEnv]
          rw [hdiv]; rfl
        have hs := hmf.2.2
        have hAm : argsMemCost ([.var 5, .bin .mul (.bin .add (.const 4)
            (.bin .div (.var 14) (.var 6))) (.var 5), .var 3, .var 2] :
            List (MiniExpr 24)) = 56 := rfl
        refine ⟨_, hmf, has, ⟨w, (4 + r / R) * w, db, n, hargs, hwPowW, hdbM,
            by omega, by have := cfg.hMW; omega⟩,
          by rw [hargs]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega,
          by rw [hargs]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega,
          by rw [hargs, hAm]
             simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
             have hle : Δ1 + 56 + (6 + 4 + 14 * 4 + (w * 140 + 160)) + 20 ≤
                 diagCheckRamRowBodyMem w L := by
               dsimp only [Δ1, Δ0, asm, dpm, diagCheckRamRowBodyMem]; omega
             linarith only [hs, hle, hs0Max],
          fun s' rv hf' hfr ⟨_, _, _, _, hEqA, hRes⟩ => ?_⟩
        rw [hargs] at hEqA
        simp only [List.cons.injEq, and_true] at hEqA hRes
        rcases hEqA with ⟨rfl, rfl, rfl, rfl⟩; subst hRes
        have heq : Function.update (ER vp ok1 25 25 0 0 0 0) 23 dVal =
            ER vp ok1 25 25 0 0 0 dVal := by funext x; fin_cases x <;> rfl
        rw [heq] at hf'
        exact ⟨vp, arrOk_frame_above hfpK hv0 hfr haV, hv0,
          mutFrameInv_mono_delta (Nat.add_assoc Δ1 (w * 140) 302).symm.le hf'⟩)
    let descrE : MiniExpr 24 := .bin .mul (.var 17) (.bin .mul (eqLd 25 (.const 0)) (.bin .mul
      (eqLd 26 (.var 14)) (.bin .mul (eqLd 27 (.var 14))
        (.bin .mul (eqLd 28 (.const 1)) (eqLd 29 (.var 23))))))
    have h3 : Mk (dgSet 17 descrE) (VInv (Δ1 + w * 140 + 302) ok1 25 25 0 0 0 dVal)
        (BranchPost ΔEnd) 100 :=
      dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) (i := (17 : Fin 24)) (e := descrE)
        (Δ := Δ1 + w * 140 + 302) (Δ' := 200) (maxT := 100)
        (P := VInv (Δ1 + w * 140 + 302) ok1 25 25 0 0 0 dVal) (Q := BranchPost ΔEnd)
        (by decide) (by decide) (fun s ⟨vp, haV, hv0, hmf⟩ => by
        let env := ER vp ok1 25 25 0 0 0 dVal
        have hM := diagRR_mulEq16 (cfg := cfg) (witBits := witBits) (env := env) haV hvArrLen rfl
        have hE29 := diagRR_eqLd16 (cfg := cfg) (witBits := witBits) (env := env)
          haV hvArrLen rfl (o := 29) (by decide) (e := .var 23) trivial
        have h5 := hM 28 (by decide) (.const 1) (cW (by decide)) _ hE29.1 hE29.2
        have h4 := hM 27 (by decide) (.var 14) trivial _ h5.1 h5.2
        have h3' := hM 26 (by decide) (.var 14) trivial _ h4.1 h4.2
        have h2' := hM 25 (by decide) (.const 0) (cW (by decide)) _ h3'.1 h3'.2
        have h1' := diagRR_mul01 (a := .var 17) trivial h2'.1
          (by dsimp only [env, ER, Env, diagUnpackEnv, ok1, MiniExpr.eval]; split_ifs <;> decide)
          h2'.2
        have hs := hmf.2.2
        have hle : Δ1 + w * 140 + 302 + descrE.memCost + 14 ≤ diagCheckRamRowBodyMem w L := by
          have hd : descrE.memCost ≤ 190 := by decide
          dsimp only [Δ1, Δ0, asm, dpm, diagCheckRamRowBodyMem]; omega
        refine ⟨_, hmf, h1'.1, by linarith only [hs, hle, hs0Max], fun s' hf' _ => ?_⟩
        have g25 := diagRR_vVal haV (t := 25) (by decide); have g26 :=
          diagRR_vVal haV (t := 26) (by decide)
        have g27 := diagRR_vVal haV (t := 27) (by decide); have g28 :=
          diagRR_vVal haV (t := 28) (by decide)
        have g29 := diagRR_vVal haV (t := 29) (by decide)
        have hMatch : (if ok1 = 1 ∧ v 25 = 0 ∧ v 26 = r ∧ v 27 = r ∧ v 28 = 1 ∧ v 29 = dVal
            then 1 else 0) = resVal := by
          refine ite_congr_dec ?_
          let yFin : Fin n → Bool := fun x => dataBits (db + x.val)
          dsimp only [resBool, diagRamRowBool]
          have hvEq : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
              (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = v := rfl
          rw [hvEq, show i + R * j = r from rfl, show R * A = ra from rfl]
          cases hd : decodeProbeTuple v 25 with
          | none => simp [ok1, ok0, hd]
          | some p0 =>
            have dp0 := (decodeProbeTuple_iff_vec v 25).2 p0 hd
            have hregD : p0.reg = MemRegion.descr ↔ v 25 = 0 := by
              rw [← dp0.1]; cases p0.reg <;> simp [memRegionRank]
            have hisW : p0.isWrite = true ↔ v 28 = 1 := by
              rw [← dp0.2.2.2.1]; cases p0.isWrite <;> simp
            have hdEq : readFinBE yFin w ((4 + r / R) * w) = dVal :=
              readFinBE_eq_readBE_slice dataBits db w ((4 + r / R) * w)
            have heqP : p0 = ⟨MemRegion.descr, r, r, true, readFinBE yFin w ((4 + r / R) * w)⟩ ↔
                v 25 = 0 ∧ v 26 = r ∧ v 27 = r ∧ v 28 = 1 ∧ v 29 = dVal := by
              have h1 : p0 = ⟨MemRegion.descr, r, r, true, readFinBE yFin w ((4 + r / R) * w)⟩ ↔
                  p0.reg = MemRegion.descr ∧ p0.addr = r ∧ p0.rowNum = r ∧ p0.isWrite = true ∧
                  p0.val = readFinBE yFin w ((4 + r / R) * w) := by
                cases p0; simp only [ProbeTuple.mk.injEq]
              rw [h1, hregD, dp0.2.1, dp0.2.2.1, hisW, dp0.2.2.2.2, hdEq]
            dsimp only
            by_cases hpr : p0.rowNum = r
            · simp only [ok1, ok0, hd, Option.isSome_some, hpr, ← dp0.2.2.1, ↓reduceIte,
                ne_eq, not_true_eq_false, hrRA, Bool.and_eq_true, decide_eq_true_eq, heqP,
                true_and, and_true, yFin]
              have hvEq2 : ∀ t, readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                  (hdr + (j * (4 * L) * rw + t) * w) = v t := fun t => by
                dsimp only [v, diagRRSw]; rw [Nat.add_zero]
                exact readFinBE_eq_readBE_slice dataBits db w _
              by_cases hA : (∀ t, t < 25 → v t = 0) ∧ v 25 = 0 ∧ v 26 = r ∧ v 27 = r ∧
                  v 28 = 1 ∧ v 29 = dVal
              · simpa [hvEq2, hA] using hA.1
              · simp [hvEq2, Fin.forall_iff]
            · simp [ok1, ok0, hd, ← dp0.2.2.1, hpr]
        have hokIte : ok1 = if ok1 = 1 then 1 else 0 := ite_self01
        have hev17 : descrE.eval cfg witBits s.mem env = resVal := by
          change ok1 * ((if s.mem.getD (vp + 25) 0 = 0 then 1 else 0) *
            ((if s.mem.getD (vp + 26) 0 = r then 1 else 0) *
            ((if s.mem.getD (vp + 27) 0 = r then 1 else 0) *
            ((if s.mem.getD (vp + 28) 0 = 1 then 1 else 0) *
            (if s.mem.getD (vp + 29) 0 = dVal then 1 else 0))))) = resVal
          rw [show s.mem.getD (vp + 25) 0 = v 25 from g25,
            show s.mem.getD (vp + 26) 0 = v 26 from g26,
            show s.mem.getD (vp + 27) 0 = v 27 from g27,
            show s.mem.getD (vp + 28) 0 = v 28 from g28,
            show s.mem.getD (vp + 29) 0 = v 29 from g29, ← hMatch]
          conv_lhs => rw [hokIte]
          simp only [diagRR_iteMul]
        have hev : Function.update env 17 (descrE.eval cfg witBits s.mem env) =
            ER vp resVal 25 25 0 0 0 dVal :=
              by funext x; fin_cases x <;> first | exact hev17 | rfl
        rw [hev] at hf'; exact bpMono (by omega) ⟨vp, 25, 25, 0, 0, 0, dVal, hf'⟩)
    exact mOkT (by omega) (miniStateOk_seq h1 (miniStateOk_seq h2 h3))
  · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hrRA
private theorem diagRR_out_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool}
    {fp prmPtr j n db hdr w R A u i L nl rw simEnd decPVal : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hfpK : fp + 24 ≤ s0.mem.length)
    (hs0Max : s0.mem.length + diagCheckRamRowBodyMem w L ≤ cfg.maxMem) :
    let asm := diagAllocSlotMem; let drm := diagDecodeRAMStateMem
    let dpm := diagDecodeProbeMem; let msm := diagMaskMem; let srm := diagStepRAMMicroMem
    let v := diagRRSw dataBits n db hdr w L rw j 0
    let r := i + R * j; let ra := R * A
    let Δ0 := 532 + asm w 30 + dpm
    let ok0 := if (decodeProbeTuple v 25).isSome ∧ v 27 = r then 1 else 0
    let ΔEnd := asm w 30 + asm w 25 + msm L + srm + 2 * drm + dpm + w * 140 + 9480
    Mk lib cfg dataBits witBits diagRROut
      (fun s => ¬ r < ra ∧ simEnd ≤ r ∧ diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n
        db hdr w R A u i L nl rw simEnd (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
      (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
        i L nl rw simEnd ΔEnd) 1400 := by
  intro asm drm dpm msm srm v r ra Δ0 ok0 ΔEnd
  let Mk := Mk lib cfg dataBits witBits
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  have hvArrLen : vArr.length = 30 := by simp [vArr, diagRRVArr]
  let chkZero := diagRRChkZero; let ldOff := diagRRLd; let eqLd := diagRREqLd
  let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd; let ER := Env r ra
  let VInv := diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  let BranchPost := diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
    i L nl rw simEnd
  let resBool := diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j
  let resVal := if resBool then 1 else 0
  have bpMono : ∀ {Δ1 Δ2 : ℕ}, Δ1 ≤ Δ2 → ∀ {s}, BranchPost Δ1 s → BranchPost Δ2 s :=
    fun hle _ ⟨vp, x18, x19, x20, x21, x22, x23, hf⟩ =>
      ⟨vp, x18, x19, x20, x21, x22, x23, mutFrameInv_mono_delta hle hf⟩
  intro code'
  by_cases hcond : ¬ r < ra ∧ simEnd ≤ r
  · dsimp only [diagRROut]
    let Δ1 := Δ0 + 36 + 32 + 25 * 100 + 18
    open Classical in
    let ok1 := if ok0 = 1 ∧ ∀ t, t < 25 → v t = 0 then 1 else 0
    have h1 : Mk (chkZero 25)
        (fun s => ¬ r < ra ∧ simEnd ≤ r ∧ VInv (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
        (VInv Δ1 ok1 25 25 0 0 0 0) 1314 :=
      miniStateOk_mono (fun _ h => h.2.2) (fun _ h => by convert h) (by decide)
        (diagRR_chkZero_ok (lim := 25) (ok0' := ok0) (e19' := decPVal) (e20' := 0)
          (e21' := 0) (e22' := 0) (e23' := 0) (Δ := Δ0 + 36) hfpK (by decide)
          (by dsimp only [ok0]; split_ifs <;> decide)
          (by have hle : Δ0 + 36 + 3200 ≤ diagCheckRamRowBodyMem w L := by
                dsimp only [Δ0, asm, dpm, diagCheckRamRowBodyMem]; omega
              rw [Nat.add_assoc, Nat.add_assoc]
              exact le_trans (Nat.add_le_add_left
                (by rw [← Nat.add_assoc]; exact hle) s0.mem.length) hs0Max))
    have h2 : Mk (dgSet 19 (.bin .sub (.var 14) (.var 13))) (VInv Δ1 ok1 25 25 0 0 0 0)
        (VInv (Δ1 + 30) ok1 25 (r - simEnd) 0 0 0 0) 16 :=
      dgSet_ok (i := (19 : Fin 24)) (e := .bin .sub (.var 14) (.var 13)) (Δ := Δ1)
        (Δ' := 30) (maxT := 16) (by decide) (by decide) (fun s ⟨vp, haV, hv0, hmf⟩ => by
        have hs := hmf.2.2
        have hle : Δ1 + (MiniExpr.bin .sub (.var 14) (.var 13) : MiniExpr 24).memCost + 14 ≤
            diagCheckRamRowBodyMem w L := by
          dsimp only [Δ1, Δ0, asm, dpm, MiniExpr.memCost, diagCheckRamRowBodyMem]; omega
        refine ⟨_, hmf, ⟨oSb, trivial, trivial, trivial⟩, by linarith only [hs, hle, hs0Max],
          fun s' hf' hfr => ⟨vp, arrOk_frame_above hfpK hv0 hfr haV, hv0, ?_⟩⟩
        have heq : Function.update (ER vp ok1 25 25 0 0 0 0) 19
            ((MiniExpr.bin .sub (.var 14) (.var 13)).eval cfg witBits s.mem
              (ER vp ok1 25 25 0 0 0 0)) = ER vp ok1 25 (r - simEnd) 0 0 0 0 := by
          funext x; fin_cases x <;> rfl
        rwa [heq] at hf')
    let outE : MiniExpr 24 := .bin .mul (.var 17) (.bin .mul (eqLd 25 (.const 2)) (.bin .mul
      (eqLd 26 (.var 19)) (.bin .mul (eqLd 28 (.const 0)) (.bin .lt (ldOff 16 29) (.const 2)))))
    have h3 : Mk (dgSet 17 outE) (VInv (Δ1 + 30) ok1 25 (r - simEnd) 0 0 0 0)
        (BranchPost ΔEnd) 70 :=
      dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits) (witBits := witBits)
        (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (i := (17 : Fin 24)) (e := outE) (Δ := Δ1 + 30) (Δ' := 120) (maxT := 70)
        (P := VInv (Δ1 + 30) ok1 25 (r - simEnd) 0 0 0 0) (Q := BranchPost ΔEnd)
        (by decide) (by decide) (fun s ⟨vp, haV, hv0, hmf⟩ => by
        let env := ER vp ok1 25 (r - simEnd) 0 0 0 0
        have hM := diagRR_mulEq16 (cfg := cfg) (witBits := witBits) (env := env)
          haV hvArrLen rfl
        have hLt29 : (MiniExpr.bin .lt (ldOff 16 29) (.const 2)).safe cfg witBits s.mem env ∧
            (MiniExpr.bin .lt (ldOff 16 29) (.const 2)).eval cfg witBits s.mem env ≤ 1 :=
          ⟨⟨oLt, diagRR_ld16 (cfg := cfg) (witBits := witBits) (env := env)
              haV hvArrLen rfl (o := 29) (by decide), cW (by decide), trivial⟩,
            ite01_le1 ((ldOff 16 29).eval cfg witBits s.mem env < 2)⟩
        have h4 := hM 28 (by decide) (.const 0) (cW (by decide)) _ hLt29.1 hLt29.2
        have h3' := hM 26 (by decide) (.var 19) trivial _ h4.1 h4.2
        have h2' := hM 25 (by decide) (.const 2) (cW (by decide)) _ h3'.1 h3'.2
        have h1' := diagRR_mul01 (a := .var 17) trivial h2'.1
          (by dsimp only [env, ER, Env, diagUnpackEnv, ok1, MiniExpr.eval]; split_ifs <;> decide)
          h2'.2
        have hs := hmf.2.2
        have hle : Δ1 + 30 + outE.memCost + 14 ≤ diagCheckRamRowBodyMem w L := by
          have ho : outE.memCost ≤ 110 := by decide
          dsimp only [Δ1, Δ0, asm, dpm, diagCheckRamRowBodyMem]; omega
        refine ⟨_, hmf, h1'.1, by linarith only [hs, hle, hs0Max], fun s' hf' _ => ?_⟩
        have g25 := diagRR_vVal haV (t := 25) (by decide); have g26 :=
          diagRR_vVal haV (t := 26) (by decide)
        have g28 := diagRR_vVal haV (t := 28) (by decide); have g29 :=
          diagRR_vVal haV (t := 29) (by decide)
        have hMatch : (if ok1 = 1 ∧ v 25 = 2 ∧ v 26 = r - simEnd ∧ v 28 = 0 ∧ v 29 < 2
            then 1 else 0) = resVal := by
          refine ite_congr_dec ?_
          dsimp only [resBool, diagRamRowBool]
          have hvEq : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
              (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = v := rfl
          rw [hvEq, show i + R * j = r from rfl, show R * A = ra from rfl]
          cases hd : decodeProbeTuple v 25 with
          | none => simp [ok1, ok0, hd]
          | some p0 =>
            have dp0 := (decodeProbeTuple_iff_vec v 25).2 p0 hd
            have hregOut : p0.reg = MemRegion.out ↔ v 25 = 2 := by
              rw [← dp0.1]; cases p0.reg <;> simp [memRegionRank]
            have hisW : p0.isWrite = false ↔ v 28 = 0 := by
              rw [← dp0.2.2.2.1]; cases p0.isWrite <;> simp
            dsimp only
            by_cases hpr : p0.rowNum = r
            · simp only [ok1, ok0, hd, Option.isSome_some, hpr, ← dp0.2.2.1, ↓reduceIte,
                ne_eq, not_true_eq_false, hcond.1, hcond.2, Bool.and_eq_true,
                decide_eq_true_eq, hregOut, dp0.2.1, hisW, dp0.2.2.2.2,
                true_and, and_true]
              have hvEq2 : ∀ t, readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                  (hdr + (j * (4 * L) * rw + t) * w) = v t := fun t => by
                dsimp only [v, diagRRSw]; rw [Nat.add_zero]
                exact readFinBE_eq_readBE_slice dataBits db w _
              by_cases hA : (∀ t, t < 25 → v t = 0) ∧ v 25 = 2 ∧ v 26 = r - simEnd ∧
                  v 28 = 0 ∧ v 29 < 2
              · simpa [hvEq2, hA] using hA.1
              · simp [hvEq2, Fin.forall_iff]
            · simp [ok1, ok0, hd, ← dp0.2.2.1, hpr]
        have hokIte : ok1 = if ok1 = 1 then 1 else 0 := ite_self01
        have hev17 : outE.eval cfg witBits s.mem env = resVal := by
          change ok1 * ((if s.mem.getD (vp + 25) 0 = 2 then 1 else 0) *
            ((if s.mem.getD (vp + 26) 0 = r - simEnd then 1 else 0) *
            ((if s.mem.getD (vp + 28) 0 = 0 then 1 else 0) *
            (if s.mem.getD (vp + 29) 0 < 2 then 1 else 0)))) = resVal
          rw [show s.mem.getD (vp + 25) 0 = v 25 from g25,
            show s.mem.getD (vp + 26) 0 = v 26 from g26,
            show s.mem.getD (vp + 28) 0 = v 28 from g28,
            show s.mem.getD (vp + 29) 0 = v 29 from g29, ← hMatch]
          conv_lhs => rw [hokIte]
          simp only [diagRR_iteMul]
        have hev : Function.update env 17 (outE.eval cfg witBits s.mem env) =
            ER vp resVal 25 (r - simEnd) 0 0 0 0 := by
          funext x; fin_cases x <;> first | exact hev17 | rfl
        rw [hev] at hf'
        exact bpMono (by dsimp only [Δ1, Δ0, ΔEnd]; omega) ⟨vp, 25, r - simEnd, 0, 0, 0, 0, hf'⟩)
    exact mOkT (by omega) (miniStateOk_seq h1 (miniStateOk_seq h2 h3))
  · intro _ _ _ _ _ _ _ _ _ ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hcond
private theorem diagRR_sim_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {offReadBEData offMask offDecR offStepRAM offAlloc : ℕ}
    (hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
      (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
      (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0)))
    (hDecR : MiniSubSpec diagDecodeRAMStateVecCode lib offDecR cfg dataBits witBits
      (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
      (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
      (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime)) {offPhase5 : ℕ}
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg
      dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0)))
    {fp prmPtr j n db hdr w R A u i L nl rw U simEnd decPVal : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hAllocPre : ∀ sl cnt, sl < 4 * L → cnt ≤ 31 →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, 0, cnt])
    (hfpMin : cfg.minAddr ≤ fp) (hfpK : fp + 24 ≤ s0.mem.length)
    (hs0Max : s0.mem.length + diagCheckRamRowBodyMem w L ≤ cfg.maxMem)
    (hw1 : 1 ≤ w) (hwW : 2 * w + 5 < cfg.W) (hwPowW : 2 ^ w < 2 ^ cfg.W)
    (hL1 : 1 ≤ L) (hLW : L + 2 < cfg.W) (h4LW : 4 * L < 2 ^ cfg.W) (hrw31 : 31 ≤ rw)
    (hU : U = R * u) (hsE : simEnd = U - U / 16) (hRuW : R * u < 2 ^ w)
    (hrWcfg : i + R * j < 2 ^ cfg.W) (hRAWcfg : R * A < 2 ^ cfg.W)
    (hStepSub : MiniSubSpec (diagStepRAMMicroCode offPhase5) lib offStepRAM cfg dataBits witBits
      (fun m0 a => DiagStepRAMPre cfg m0 a)
      (fun m0 a m1 res => (DiagStepRAMPre cfg m0 a → DiagStepRAMPost cfg m0 a m1 res) ∧
        res.length = 1)
      (fun _ => diagStepRAMMicroMem) (fun _ => diagStepRAMMicroTime)) :
    let asm := diagAllocSlotMem; let ast := diagAllocSlotTime; let drm := diagDecodeRAMStateMem
    let drt := diagDecodeRAMStateTime; let dpm := diagDecodeProbeMem
    let msm := diagMaskMem; let mst := diagMaskTime; let srm := diagStepRAMMicroMem
    let srt := diagStepRAMMicroTime
    let v := diagRRSw dataBits n db hdr w L rw j 0
    let r := i + R * j; let ra := R * A
    let Δ0 := 532 + asm w 30 + dpm
    let ok0 := if (decodeProbeTuple v 25).isSome ∧ v 27 = r then 1 else 0
    let ΔEnd := asm w 30 + asm w 25 + msm L + srm + 2 * drm + dpm + w * 140 + 9480
    Mk lib cfg dataBits witBits (diagRRSim offMask offDecR offStepRAM offAlloc)
      (fun s => ¬ r < ra ∧ r < simEnd ∧ diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n
        db hdr w R A u i L nl rw simEnd (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
      (diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
        i L nl rw simEnd ΔEnd) (ast w 25 + mst L + srt + 2 * drt + 3280) := by
  intro asm ast drm drt dpm msm mst srm srt v r ra Δ0 ok0 ΔEnd
  let Mk := Mk lib cfg dataBits witBits
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  have hvArrLen : vArr.length = 30 := by simp [vArr, diagRRVArr]
  have vLtW : ∀ t, t < 30 → v t < 2 ^ cfg.W := fun _ _ =>
    lt_trans (CoreSubroutines.readBigEndian_lt_two_pow _ _ _) hwPowW
  let chkZero := diagRRChkZero; let ldOff := diagRRLd; let eqLd := diagRREqLd
  let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd; let ER := Env r ra
  let VInv := diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  let VRInv := diagRRVRInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  let BranchPost := diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
    i L nl rw simEnd
  let resBool := diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j
  let resVal := if resBool then 1 else 0
  have bpMono : ∀ {Δ1 Δ2 : ℕ}, Δ1 ≤ Δ2 → ∀ {s}, BranchPost Δ1 s → BranchPost Δ2 s :=
    fun hle _ ⟨vp, x18, x19, x20, x21, x22, x23, hf⟩ =>
      ⟨vp, x18, x19, x20, x21, x22, x23, mutFrameInv_mono_delta hle hf⟩
  have hs0E : s0.mem.length + ΔEnd + 4 ≤ cfg.maxMem := by
    have hle : ΔEnd + 4 ≤ diagCheckRamRowBodyMem w L := by
      dsimp only [ΔEnd, asm, msm, srm, drm, dpm, diagCheckRamRowBodyMem]; omega
    rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add_left hle s0.mem.length) hs0Max
  intro code'; by_cases hcond : ¬ r < ra ∧ r < simEnd
  · dsimp only [diagRRSim]
    let decR0 := if (decodeRAMStateVec v).isSome then 1 else 0
    let ok1 := if ok0 = 1 ∧ (decodeRAMStateVec v).isSome then 1 else 0
    let Δ1 := Δ0 + 36 + drm + 30
    have hDec01 : Mk (seqMini (dgCall offDecR 19 [.var 16])
          (dgSet 17 (.bin .mul (.var 17) (.var 19))))
        (fun s => ¬ r < ra ∧ r < simEnd ∧ VInv (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
        (VInv (Δ1 + 28) ok1 0 decR0 0 0 0 0) (drt + 36) :=
      miniStateOk_mono (fun _ ⟨_, _, vp, haV, hv0, hmf⟩ => ⟨vp, trivial, haV, hv0, hmf⟩)
        (fun _ ⟨vp, _, haV, hv0, hmf⟩ => by
          have heq : Function.update (Function.update (ER vp ok0 0 decPVal 0 0 0 0)
              19 decR0) 17 ok1 = ER vp ok1 0 decR0 0 0 0 0 := by funext x; fin_cases x <;> rfl
          rw [heq] at hmf; exact ⟨vp, haV, hv0, hmf⟩) le_rfl
        (diagRR_decRSet_ok hDecR hfpK (fun _ _ => True) (fun _ _ _ h _ => h) 16 vArr
          (by rw [hvArrLen]; decide) v
          (fun _ _ h _ ho => diagRR_vVal h (by omega)) (fun vp => vp)
          (fun vp => ER vp ok0 0 decPVal 0 0 0 0) ok0 (Δ0 + 36)
          (by dsimp only [ok0]; split_ifs <;> decide) (fun _ => rfl) (fun _ => rfl)
          (by dsimp only [Δ0, asm, dpm, diagCheckRamRowBodyMem] at hs0Max ⊢; omega))
    have hG17 : Mk (dgGuardNz (K := 24) (.var 17) (dgSeqs [
          dgGuardNz (K := 24) (.bin .eq (.var 14) (.var 15)) (chkZero 24),
          dgCall offStepRAM 20 [.var 5, .var 6, .var 7, .var 8, .var 14, .var 16, ldOff 16 29],
          dgSet 17 (.bin .mul (.var 17) (.bin .mul (.load (.var 20)) (.bin .mul
            (eqLd 25 (ldOff 20 25)) (.bin .mul (eqLd 26 (ldOff 20 26)) (.bin .mul
              (eqLd 27 (ldOff 20 27)) (.bin .mul (eqLd 28 (ldOff 20 28))
                (eqLd 29 (ldOff 20 29)))))))),
          seqMini ((MiniExpr.bin .lt (.bin .add (.var 14) (.const 1)) (.var 13) :
            MiniExpr 24).compile 0)
            (ifJzMini (dgSet 17 (.bin .mul (.var 17) (.bin .eq (ldOff 20 24) (.const 1))))
              (diagRRNextSim offMask offDecR offAlloc))]))
        (VInv (Δ1 + 28) ok1 0 decR0 0 0 0 0) (BranchPost ΔEnd)
        (ast w 25 + mst L + srt + drt + 3200) := by
      refine dgGuardNz_ok (BodyPre := fun s => ok1 = 1 ∧ VInv (Δ1 + 36) 1 0 1 0 0 0 0 s)
        (BBody := ast w 25 + mst L + srt + drt + 3190)
        (by have ht : (MiniExpr.var 17 : MiniExpr 24).timeCost ≤ 8 := by decide
            linarith only [ht])
        (fun s ⟨vp, haV, hv0, hmf⟩ => by
          have := hmf.2.2
          have hm17 : Δ1 + 28 + (MiniExpr.var 17 : MiniExpr 24).memCost + 12 ≤
              diagCheckRamRowBodyMem w L := by
            dsimp only [Δ1, Δ0, asm, dpm, drm, MiniExpr.memCost, diagCheckRamRowBodyMem]; omega
          refine ⟨ER vp ok1 0 decR0 0 0 0 0, Δ1 + 28, hmf, trivial,
            by linarith only [this, hm17, hs0Max],
            fun s' hf' hfr => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
          · have hz1 : ok1 = 0 := hz
            have hrb : resBool = false := by
              have h0' : ok0 = 0 ∨ decR0 = 0 := by
                dsimp only [ok1] at hz1
                split_ifs at hz1 with h
                rcases eq_or_ne ok0 1 with h1 | hne
                · right; dsimp only [decR0]
                  cases hds : (decodeRAMStateVec v).isSome
                  · rfl
                  · exact absurd ⟨h1, hds⟩ h
                · left; dsimp only [ok0] at hne ⊢
                  split_ifs at hne ⊢
                  · exact absurd rfl hne
                  · rfl
              dsimp only [resBool, diagRamRowBool]
              have hvEq : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                  (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = v := rfl
              rw [hvEq, show i + R * j = r from rfl, show R * A = ra from rfl]
              cases hdP : decodeProbeTuple v 25 with
              | none => rfl
              | some p0 =>
                have dp0 := (decodeProbeTuple_iff_vec v 25).2 p0 hdP
                dsimp only
                by_cases hpr : p0.rowNum = r
                · rw [if_neg (not_not.mpr hpr), if_neg hcond.1, if_neg (not_le.mpr hcond.2)]
                  cases hdR : decodeRAMStateVec v with
                  | none => rfl
                  | some st =>
                    exfalso; rcases h0' with h | h <;>
                      simp [ok0, decR0, hdP, hdR, ← dp0.2.2.1, hpr] at h
                · exact if_pos hpr
            have hrv0 : resVal = 0 := by dsimp only [resVal]; rw [hrb]; rfl
            dsimp only [BranchPost, diagRRBranchPost]
            have hle : Δ1 + 28 + (MiniExpr.var 17 : MiniExpr 24).memCost ≤ ΔEnd := by
              dsimp only [Δ1, Δ0, ΔEnd, asm, msm, srm, drm, dpm, MiniExpr.memCost]; omega
            exact bpMono hle ⟨vp, 0, decR0, 0, 0, 0, 0, by
              have hEq0 : ok1 = resVal := hz1.trans hrv0.symm
              rw [hEq0] at hf'; exact hf'⟩
          · have hnz1 : ok1 ≠ 0 := hnz
            have h11 : ok1 = 1 := by
              dsimp only [ok1] at hnz1 ⊢
              split_ifs at hnz1 ⊢
              · rfl
              · exact absurd rfl hnz1
            have hd1 : ok0 = 1 ∧ (decodeRAMStateVec v).isSome := by
              dsimp only [ok1] at h11; split_ifs at h11 with h; exact h
            have hdr1 : decR0 = 1 := by simp [decR0, hd1.2]
            have h36 : Δ1 + 28 + (MiniExpr.var 17 : MiniExpr 24).memCost ≤ Δ1 + 36 := by
              dsimp only [MiniExpr.memCost]; rw [Nat.add_assoc]
            rw [h11, hdr1] at hf'
            exact ⟨h11, vp, arrOk_frameFalse hfr haV, hv0, mutFrameInv_mono_delta h36 hf'⟩)
        (?_) (fun _ => diagRR_bpSafe hfpMin hs0E) (fun p _ => diagRR_bpPc p)
      · intro code'; by_cases h11 : ok1 = 1
        · have hd1 : ok0 = 1 ∧ (decodeRAMStateVec v).isSome := by
            dsimp only [ok1] at h11; split_ifs at h11 with h; exact h
          rcases Option.isSome_iff_exists.mp (by
              dsimp only [ok0] at hd1
              by_cases h : (decodeProbeTuple v 25).isSome ∧ v 27 = r
              · exact h.1
              · simp [h] at hd1)
            with ⟨p0, hp0⟩
          rcases Option.isSome_iff_exists.mp hd1.2 with ⟨st, hst⟩
          have dp0 := (decodeProbeTuple_iff_vec v 25).2 p0 hp0
          have dSt := (decodeRAMStateVec_iff_vec v).2 st hst
          have hpr : p0.rowNum = r := by
            rw [dp0.2.2.1]; dsimp only [ok0] at hd1
            by_cases h : (decodeProbeTuple v 25).isSome ∧ v 27 = r
            · exact h.2
            · simp [h] at hd1
          let Δ2 := Δ1 + 36
          let initOk : ℕ := if r = ra then (if st = ramInitState then 1 else 0) else 1
          have hInitG : Mk (dgGuardNz (K := 24) (.bin .eq (.var 14) (.var 15)) (chkZero 24))
              (fun s => ok1 = 1 ∧ VInv Δ2 1 0 1 0 0 0 0 s)
              (fun s => ∃ x18 x19, VInv (Δ2 + 2468) initOk x18 x19 0 0 0 0 s) 1280 := by
            refine dgGuardNz_ok (BodyPre := fun s => r = ra ∧ VInv (Δ2 + 18) 1 0 1 0 0 0 0 s)
              (BBody := 1264) (by decide) (fun s ⟨_, vp, haV, hv0, hmf⟩ => by
                have := hmf.2.2
                refine ⟨ER vp 1 0 1 0 0 0 0, Δ2, hmf, ⟨oEq, trivial, trivial, trivial⟩,
                  by dsimp only [Δ2, Δ1, Δ0, asm, dpm, drm, MiniExpr.memCost,
                      diagCheckRamRowBodyMem] at hs0Max ⊢; omega,
                  fun s' hf' hfr => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
                · have hz' : (if r = ra then 1 else 0) = 0 := hz
                  have hne : r ≠ ra := by split_ifs at hz' with h; exact h
                  have hi1 : initOk = 1 := by simp [initOk, hne]
                  have hEnvI : ER vp 1 0 1 0 0 0 0 = ER vp initOk 0 1 0 0 0 0 := by rw [hi1]
                  exact ⟨0, 1, vp, arrOk_frameFalse hfr haV, hv0,
                    mutFrameInv_mono_delta (by omega : Δ2 + 18 ≤ Δ2 + 2468)
                      (mfEq (congrFun hEnvI) hf')⟩
                · have hnz' : (if r = ra then 1 else 0) ≠ 0 := hnz
                  have heq : r = ra := by
                    split_ifs at hnz' with h
                    · exact h
                    · exact absurd rfl hnz'
                  exact ⟨heq, vp, arrOk_frameFalse hfr haV, hv0,
                    mutFrameInv_mono_delta (Nat.le_refl (Δ2 + 18)) hf'⟩)
              (?_) (fun _ ⟨_, _, _, _, _, hmf⟩ =>
                ⟨le_trans (le_trans hfpMin (by omega)) hmf.2.1.1, by
                  have := hmf.2.2
                  dsimp only [Δ2, Δ1, Δ0, asm, dpm, drm, diagCheckRamRowBodyMem] at hs0Max ⊢
                  omega⟩)
              (fun p _ ⟨x18, x19, vp, haV, hv0, hmf⟩ =>
                ⟨x18, x19, vp, haV, hv0, mutFrameInv_with_pc p hmf⟩)
            · intro code'; by_cases hreq : r = ra
              · refine miniStateOk_mono (fun _ h => h.2) (fun _ ⟨vp, haV, hv0, hmf⟩ => ?_)
                  le_rfl (diagRR_chkZero_ok (lim := 24) (ok0' := 1) (e19' := 1) (e20' := 0)
                    (e21' := 0) (e22' := 0) (e23' := 0) (Δ :=
                      Δ2 + 18) hfpK (by decide) (by decide)
                    (by have hle : Δ2 + 18 + 3200 ≤ diagCheckRamRowBodyMem w L := by
                          dsimp only [Δ2, Δ1, Δ0, asm, dpm, drm, diagCheckRamRowBodyMem]
                          linarith only []
                        linarith only [hle, hs0Max]))
                have hInit : (if 1 = 1 ∧ ∀ t, t < 24 → v t = 0 then 1 else 0) = initOk := by
                  simp [initOk, hreq, decodeRAMStateVec_eq_ramInit_iff hst]
                rw [hInit] at hmf
                exact ⟨24, 24, vp, haV, hv0,
                  mutFrameInv_mono_delta (by linarith : Δ2 + 18 + 32 + 24 * 100 + 18 ≤ Δ2 + 2468)
                    hmf⟩
              · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hreq
          let Δ3 := Δ2 + 2468 + srm + 100
          let stepOpt := stepRAMMicro w R A u r (v 24 == 1) p0.val st; let stepOk :=
            stepOpt.isSome
          let stepSt := match stepOpt with | none => ramInitState | some p => p.1
          let stepPr := match stepOpt with
            | none => (⟨.dummy, 0, 0, false, 0⟩ : ProbeTuple) | some p => p.2
          have hStepPreFr : ∀ {m0 m1 : MiniState} {a : List ℕ},
              MemFrame cfg.M (fun _ => False) m0 m1 →
              DiagStepRAMPre cfg m0.mem a → DiagStepRAMPre cfg m1.mem a :=
            fun hfr ⟨w', R', A', u', rn, vp, rv, st', ha, hw', hW', hRA', hRu',
                hrn, hrv, hpc', h25W, hrvk⟩ =>
              ⟨w', R', A', u', rn, vp, rv, st', ha, hw', hW', hRA', hRu', hrn, hrv, hpc',
                fun t ht => by
                  rw [memFrame_getD hfr (by have := hrvk.1; omega) (fun h => h) (hrvk.2.1 t ht)]
                  exact h25W t ht, ramVecOk_frameFalse hfr hrvk⟩
          have hStepCall : Mk (dgCall offStepRAM 20
                [.var 5, .var 6, .var 7, .var 8, .var 14, .var 16, ldOff 16 29])
              (fun s => ∃ x18 x19, VInv (Δ2 + 2468) initOk x18 x19 0 0 0 0 s)
              (fun s => ∃ x18 x19,
                VRInv stepOk stepSt stepPr Δ3 initOk x18 x19 0 s) (srt + 50) :=
            dgCallMem_ok (fp := fp) hStepSub (fun _ _ _ hfr hpre => hStepPreFr hfr hpre)
              (fun m0 m1 _ a _ h01 _ ⟨hp1, hlen⟩ => ⟨fun hpre0 => by
                obtain ⟨w0, R0, A0, u0, rn0, vp0, rv0, rp, ha0, hr0, hl0, hfn⟩ :=
                  hp1 (hStepPreFr h01 hpre0)
                obtain ⟨w', R', A', u', rn, vp, rv, st', ha, hw', hW', hRA', hRu', hrn, hrv,
                  hpc', h25W, hrvk⟩ := hpre0
                have haEq := ha0.symm.trans ha
                simp only [List.cons.injEq, and_true] at haEq
                rcases haEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                have h24 : m1.mem.getD (vp0 + 24) 0 = m0.mem.getD (vp0 + 24) 0 :=
                  memFrame_getD h01 (by have := hrvk.1; omega) (fun h => h)
                    (hrvk.2.1 24 (by decide))
                refine ⟨w0, R0, A0, u0, rn0, vp0, rv0, rp, ha0, hr0, le_trans h01.1 hl0,
                  fun st0 hst0 => ?_⟩
                have h := hfn st0 (ramVecOk_frameFalse h01 hst0)
                dsimp only at h ⊢; rwa [h24] at h, hlen⟩)
              (fun m0 _ _ _ _ _ hfpM0 hfr ⟨hp1, hlen⟩ => ⟨fun hpre => by
                obtain ⟨w0, R0, A0, u0, rn0, vp0, rv0, rp, ha0, hr0, hl0, hfn⟩ := hp1 hpre
                refine ⟨w0, R0, A0, u0, rn0, vp0, rv0, rp, ha0, hr0, hl0, fun st0 hst0 => ?_⟩
                have hdisj : ∀ t, t < 30 → ¬ (fp ≤ rp + t ∧ rp + t < fp + 24) := fun _ _ h => by
                  omega
                dsimp only
                cases hs : stepRAMMicro w0 R0 A0 u0 rn0
                    (m0.mem.getD (vp0 + 24) 0 == 1) rv0 st0 with
                | none =>
                  have h := hfn st0 hst0; dsimp only at h; rw [hs] at h
                  exact stepRAMResOk_frameDisj hfr hdisj h
                | some p =>
                  have h := hfn st0 hst0; dsimp only at h; rw [hs] at h
                  exact stepRAMResOk_frameDisj hfr hdisj h, hlen⟩) (fun _ _ _ _ h => h.2)
              (Δ := Δ2 + 2468) (maxExtra := srm) (maxTime := srt) (maxΔ := srm + 100)
              (by have ham : argsMemCost ([.var 5, .var 6, .var 7, .var 8, .var 14, .var 16,
                    ldOff 16 29] : List (MiniExpr 24)) = 62 := rfl; rw [ham]; omega)
              (by have hat : argsTimeCost ([.var 5, .var 6, .var 7, .var 8, .var 14, .var 16,
                    ldOff 16 29] : List (MiniExpr 24)) ≤ 40 := by decide
                  omega)
              (fun s ⟨x18, x19, vp, haV, hv0, hmf⟩ => by
                have hlenV := diagRR_arrLen haV hvArrLen (le_refl 30)
                have hwV := diagRR_arrLtW haV hvArrLen (by decide : 29 ≤ 30)
                have g29 := diagRR_vVal haV (t := 29) (by decide)
                have hargs : evalArgs cfg witBits s.mem (ER vp initOk x18 x19 0 0 0 0)
                    [.var 5, .var 6, .var 7, .var 8, .var 14, .var 16, ldOff 16 29] =
                    [w, R, A, u, r, vp, v 29] := by
                  simp only [evalArgs, List.map, MiniExpr.eval, miniBinEval, ldOff, diagRRLd,
                    ER, Env, diagUnpackEnv, g29]; rfl
                have hRVK : RAMVecOk cfg s.mem vp st :=
                  ⟨by omega, fun t ht => (haV.2.2 t (by rw [hvArrLen]; omega)).1, by
                    rw [decRAM_congr fun o ho => diagRR_vVal haV (t := o) (by omega)]; exact hst⟩
                have hstPc : st.pc < 2 ^ w := by
                  rw [dSt.2.1]; exact CoreSubroutines.readBigEndian_lt_two_pow _ _ _
                have := hmf.2.2
                refine ⟨_, hmf, ⟨trivial, trivial, trivial, trivial, trivial,
                  trivial, ⟨⟨oAd, trivial, cW (by decide),
                    by change vp + 29 < 2 ^ cfg.W; exact hwV⟩,
                    by change vp + 29 < s.mem.length; omega,
                    (haV.2.2 29 (by rw [hvArrLen]; decide)).1⟩, trivial⟩,
                  ⟨w, R, A, u, r, vp, v 29, st, hargs, hw1, hwW, hRAWcfg,
                    lt_trans hRuW hwPowW, hrWcfg, vLtW 29 (by decide), hstPc, fun t ht =>
                      by rw [diagRR_vVal haV (t := t) (by omega)]; exact vLtW t (by omega),
                    hRVK⟩, le_rfl, le_rfl,
                  by have ham : argsMemCost ([.var 5, .var 6, .var 7, .var 8, .var 14, .var 16,
                         ldOff 16 29] : List (MiniExpr 24)) = 62 := rfl
                     have hle : Δ2 + 2468 + 62 + srm + 20 ≤ diagCheckRamRowBodyMem w L := by
                       dsimp only [Δ2, Δ1, Δ0, asm, dpm, drm, srm, diagCheckRamRowBodyMem]; omega
                     rw [ham]; linarith only [this, hle, hs0Max],
                  fun s' rp hf' hfr ⟨hp1, _⟩ => ?_⟩
                obtain ⟨w0, R0, A0, u0, rn0, vp0, rv0, rp', ha0, hr0, hl0, hfn⟩ :=
                  hp1 ⟨w, R, A, u, r, vp, v 29, st, hargs, hw1, hwW, hRAWcfg,
                    lt_trans hRuW hwPowW, hrWcfg, vLtW 29 (by decide), hstPc, fun t ht =>
                      by rw [diagRR_vVal haV (t := t) (by omega)]; exact vLtW t (by omega), hRVK⟩
                rw [hargs] at ha0; simp only [List.cons.injEq, and_true] at ha0
                obtain ⟨ew, eR, eA, eu, er, evp, erv⟩ := ha0
                cases hr0; subst ew; subst eR; subst eA; subst eu; subst er; subst evp
                have hrvEq : rv0 = p0.val := by rw [← erv, dp0.2.2.2.2]
                have h24Eq : s.mem.getD (vp + 24) 0 = v 24 :=
                  diagRR_vVal haV (t := 24) (by decide)
                have hSpec := hfn st hRVK; rw [hrvEq, h24Eq] at hSpec
                have hRes : StepRAMResOk cfg s'.mem rp stepOk stepSt stepPr := by
                  dsimp only [stepOk, stepSt, stepPr, stepOpt]
                  cases hm : stepRAMMicro w R A u r (v 24 == 1) p0.val st <;>
                    simpa [hm] using hSpec
                have heq : Function.update (ER vp initOk x18 x19 0 0 0 0) 20 rp =
                    ER vp initOk x18 x19 rp 0 0 0 := by funext x; fin_cases x <;> rfl
                rw [heq] at hf'
                exact ⟨x18, x19, vp, rp, arrOk_frame_above hfpK hv0 hfr haV, hv0,
                  le_trans hmf.2.1.1 hl0, hRes,
                  mutFrameInv_mono_delta (Nat.add_assoc (Δ2 + 2468) srm 100).symm.le hf'⟩)
          let stepProbeOk := if initOk = 1 ∧ ∃ p, stepOpt = some p ∧ p0 = p.2 then 1 else 0
          let Δ4 := Δ3 + 250
          let chkE : MiniExpr 24 := .bin .mul (.var 17) (.bin .mul (.load (.var 20)) (.bin .mul
            (eqLd 25 (ldOff 20 25)) (.bin .mul (eqLd 26 (ldOff 20 26)) (.bin .mul
              (eqLd 27 (ldOff 20 27)) (.bin .mul (eqLd 28 (ldOff 20 28))
                (eqLd 29 (ldOff 20 29)))))))
          have hProbeChk : Mk (dgSet 17 chkE)
              (fun s => ∃ x18 x19, VRInv stepOk stepSt stepPr Δ3 initOk x18 x19 0 s)
              (fun s => ∃ x18 x19, VRInv stepOk stepSt stepPr Δ4 stepProbeOk x18 x19 0 s) 100 :=
            dgSet_ok (Δ' := 250) (maxT := 100) (by decide) (by decide)
              (fun s ⟨x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ => by
                let env := ER vp initOk x18 x19 rp 0 0 0; have hrpLen := hSR.1
                have hrpW : rp + 30 < 2 ^ cfg.W := lt_of_le_of_lt hrpLen
                  (lt_of_le_of_lt (by have := hmf.2.2; omega) cfg.hMaxW)
                have hLd20 : ∀ o (ho : o < 30), (ldOff 20 o).safe cfg witBits s.mem env :=
                  fun o ho => ⟨⟨oAd, trivial, cW (by omega),
                      by change rp + o < 2 ^ cfg.W; exact lt_of_le_of_lt (by omega) hrpW⟩,
                    by change rp + o < s.mem.length; omega, hSR.2.1 o ho⟩
                have hr0S : (MiniExpr.load (.var 20) : MiniExpr 24).safe cfg witBits s.mem env :=
                  ⟨trivial, by change rp < s.mem.length; omega, hSR.2.1 0 (by decide)⟩
                have hr01 : (MiniExpr.load (.var 20) : MiniExpr 24).eval cfg witBits s.mem env ≤
                    1 := by
                      dsimp only [MiniExpr.eval, env, ER, Env, diagUnpackEnv]; rw [hSR.2.2.1]
                      split_ifs <;> decide
                have hM := diagRR_mulEq16 (cfg := cfg) (witBits := witBits) (env := env)
                  haV hvArrLen rfl
                have hE29 := diagRR_eqLd16 (cfg := cfg) (witBits := witBits) (env := env)
                  haV hvArrLen rfl (o := 29) (by decide) (hLd20 29 (by decide))
                have m5 := hM 28 (by decide) (ldOff 20 28) (hLd20 28 (by decide)) _ hE29.1 hE29.2
                have m4 := hM 27 (by decide) (ldOff 20 27) (hLd20 27 (by decide)) _ m5.1 m5.2
                have m3 := hM 26 (by decide) (ldOff 20 26) (hLd20 26 (by decide)) _ m4.1 m4.2
                have m2 := hM 25 (by decide) (ldOff 20 25) (hLd20 25 (by decide)) _ m3.1 m3.2
                have m1 := diagRR_mul01 hr0S m2.1 hr01 m2.2
                have m0 := diagRR_mul01 (a := .var 17) trivial m1.1
                  (by dsimp only [env, ER, Env, diagUnpackEnv, initOk, MiniExpr.eval]
                      split_ifs <;> decide) m1.2
                have := hmf.2.2
                have hle : Δ3 + 220 + 14 ≤ diagCheckRamRowBodyMem w L := by
                  dsimp only [Δ3, Δ2, Δ1, Δ0, asm, dpm, drm, srm, diagCheckRamRowBodyMem]
                  linarith only []
                refine ⟨_, hmf, m0.1, by
                  have hc : chkE.memCost ≤ 220 := by decide
                  linarith only [this, hc, hle, hs0Max], fun s' hf' hfr => ?_⟩
                have g25 := diagRR_vVal haV (t := 25) (by decide)
                have g26 := diagRR_vVal haV (t := 26) (by decide)
                have g27 := diagRR_vVal haV (t := 27) (by decide)
                have g28 := diagRR_vVal haV (t := 28) (by decide)
                have g29 := diagRR_vVal haV (t := 29) (by decide)
                have hPeq : (initOk = 1 ∧ s.mem.getD rp 0 = 1 ∧
                    ∀ t, t < 5 → v (25 + t) = s.mem.getD (rp + (25 + t)) 0) ↔
                    (initOk = 1 ∧ ∃ p, stepOpt = some p ∧ p0 = p.2) := by
                  rw [hSR.2.2.1]; cases hOpt : stepOpt with
                  | none => simp [stepOk, stepOpt, hOpt]
                  | some p =>
                    have hSRO := hSR.2.2.2 (by simp [stepOk, stepOpt, hOpt])
                    have gv : ∀ o, o < 5 → s.mem.getD (vp + (25 + o)) 0 = v (25 + o) :=
                      fun o ho => diagRR_vVal haV (t := 25 + o) (by omega)
                    have hpm0 : ProbeMemOk cfg s.mem (vp + 25) p0 :=
                      ⟨by have := diagRR_arrLen haV hvArrLen (le_refl 30); linarith only [this],
                        fun t ht => by
                          rw [Nat.add_assoc]; exact (haV.2.2 (25 + t) (by rw [hvArrLen]; omega)).1,
                        by have hdEq : decodeProbeTuple (fun o => s.mem.getD (vp + 25 + o) 0) 0 =
                               decodeProbeTuple v 25 := by
                             dsimp only [decodeProbeTuple]
                             simp only [Nat.zero_add, Nat.add_assoc, gv 0 (by decide),
                               gv 1 (by decide), gv 2 (by decide), gv 3 (by decide),
                               gv 4 (by decide)]
                           rw [hdEq, hp0]⟩
                    have hpmR : ProbeMemOk cfg s.mem (rp + 25) p.2 := by
                      simpa [stepPr, stepOpt, hOpt] using hSRO.2.2.2.2.2.2.2
                    have heqv : (∀ t, t < 5 → v (25 + t) = s.mem.getD (rp + (25 + t)) 0) ↔
                        (∀ t, t < 5 → s.mem.getD (vp + 25 + t) 0 = s.mem.getD (rp + 25 + t) 0) :=
                      ⟨fun h t ht => by rw [Nat.add_assoc, gv t ht, h t ht, Nat.add_assoc],
                       fun h t ht => by rw [← gv t ht, ← Nat.add_assoc, h t ht, Nat.add_assoc]⟩
                    simp only [stepOk, stepOpt, hOpt, Option.isSome_some, ↓reduceIte,
                      Option.some.injEq, exists_eq_left', probeEq_of_memOk hpm0 hpmR, heqv,
                      true_and]
                have hFin17 : chkE.eval cfg witBits s.mem env = stepProbeOk := by
                  have hr0I : s.mem.getD rp 0 = if s.mem.getD rp 0 = 1 then 1 else 0 := by
                    rw [hSR.2.2.1]; cases stepOk <;> rfl
                  have hiI : initOk = if initOk = 1 then 1 else 0 := by
                    dsimp only [initOk]; by_cases h : r = ra
                    · simp only [h, ↓reduceIte]; exact ite_self01
                    · simp [h]
                  change initOk * (s.mem.getD rp 0 *
                    ((if s.mem.getD (vp + 25) 0 = s.mem.getD (rp + 25) 0 then 1 else 0) *
                    ((if s.mem.getD (vp + 26) 0 = s.mem.getD (rp + 26) 0 then 1 else 0) *
                    ((if s.mem.getD (vp + 27) 0 = s.mem.getD (rp + 27) 0 then 1 else 0) *
                    ((if s.mem.getD (vp + 28) 0 = s.mem.getD (rp + 28) 0 then 1 else 0) *
                    (if s.mem.getD (vp + 29) 0 = s.mem.getD (rp + 29) 0 then 1 else 0)))))) =
                    stepProbeOk
                  rw [show s.mem.getD (vp + 25) 0 = v 25 from g25,
                    show s.mem.getD (vp + 26) 0 = v 26 from g26,
                    show s.mem.getD (vp + 27) 0 = v 27 from g27,
                    show s.mem.getD (vp + 28) 0 = v 28 from g28,
                    show s.mem.getD (vp + 29) 0 = v 29 from g29]
                  conv_lhs => rw [hiI, hr0I]
                  simp only [diagRR_iteMul]; dsimp only [stepProbeOk]
                  refine ite_congr_dec ?_; rw [← hPeq]
                  exact and_congr_right fun _ => and_congr_right fun _ =>
                    ⟨fun ⟨h0, h1, h2, h3, h4⟩ t ht => by
                      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with
                        rfl | rfl | rfl | rfl | rfl <;> assumption,
                     fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide),
                       h 3 (by decide), h 4 (by decide)⟩⟩
                have hev : Function.update env 17 (chkE.eval cfg witBits s.mem env) =
                    ER vp stepProbeOk x18 x19 rp 0 0 0 := by
                  funext x; fin_cases x <;> first | exact hFin17 | rfl
                rw [hev] at hf'
                exact ⟨x18, x19, vp, rp, arrOk_frame_above hfpK hv0 hfr haV, hv0, hrp0,
                  stepRAMResOk_frameDisj hfr (fun _ _ _ => by omega) hSR, hf'⟩)
          have hBNext : Mk (seqMini
                ((MiniExpr.bin .lt (.bin .add (.var 14) (.const 1)) (.var 13) :
                  MiniExpr 24).compile 0)
                (ifJzMini (dgSet 17 (.bin .mul (.var 17) (.bin .eq (ldOff 20 24) (.const 1))))
                  (diagRRNextSim offMask offDecR offAlloc)))
              (fun s => ∃ x18 x19, VRInv stepOk stepSt stepPr Δ4 stepProbeOk x18 x19 0 s)
              (BranchPost ΔEnd) (ast w 25 + mst L + drt + 1680) := by
            have hElse : Mk (dgSet 17 (.bin .mul (.var 17) (.bin .eq (ldOff 20 24) (.const 1))))
                (fun s => ¬ r + 1 < simEnd ∧
                  ∃ x18 x19, VRInv stepOk stepSt stepPr (Δ4 + 22) stepProbeOk x18 x19 0 s)
                (BranchPost ΔEnd) 40 := by
              intro code'; by_cases hnl : ¬ r + 1 < simEnd
              · refine dgSet_ok (Δ' := 40) (maxT := 40) (by decide) (by decide)
                  (fun s ⟨_, x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ => by
                    have hrpLen := hSR.1
                    have hm4 : Δ4 + 22 + (MiniExpr.bin .mul (.var 17) (.bin .eq (ldOff 20 24)
                        (.const 1)) : MiniExpr 24).memCost + 14 ≤
                        diagCheckRamRowBodyMem w L := by
                      dsimp only [Δ4, Δ3, Δ2, Δ1, Δ0, asm, dpm, drm, srm, MiniExpr.memCost,
                        ldOff, diagRRLd, diagCheckRamRowBodyMem]; linarith only []
                    have h24lt : rp + 24 < s.mem.length := by linarith only [hrpLen]
                    have hsl : s.mem.length ≤ cfg.maxMem := by
                      have := hmf.2.2; linarith only [this, hm4, hs0Max]
                    have hrpW : rp + 24 < 2 ^ cfg.W := lt_trans h24lt (lt_of_le_of_lt hsl cfg.hMaxW)
                    have hsf : (MiniExpr.bin .mul (.var 17) (.bin .eq (ldOff 20 24)
                        (.const 1))).safe cfg witBits s.mem (ER vp stepProbeOk x18 x19 rp 0 0 0)
                          :=
                      ⟨oMl, trivial, ⟨oEq, ⟨⟨oAd, trivial, cW (by decide), hrpW⟩, h24lt,
                          hSR.2.1 24 (by decide)⟩, cW (by decide), trivial⟩, by
                        change stepProbeOk * (if s.mem.getD (rp + 24) 0 = 1 then 1 else 0) <
                          2 ^ cfg.W
                        dsimp only [stepProbeOk]
                        exact cW_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _))⟩
                    have := hmf.2.2
                    refine ⟨_, hmf, hsf, by linarith only [this, hm4, hs0Max], fun s' hf' _ => ?_⟩
                    have heqRes : (if stepProbeOk = 1 ∧
                      s.mem.getD (rp + 24) 0 = 1 then 1 else 0) =
                        resVal := by
                      refine ite_congr_dec ?_
                      dsimp only [resBool, diagRamRowBool]
                      have hvEq : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                          (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = v := rfl
                      rw [hvEq, show i + R * j = r from rfl, show R * A = ra from rfl, hp0]
                      dsimp only
                      rw [if_neg (not_not.mpr hpr), if_neg hcond.1,
                        if_neg (not_le.mpr hcond.2), hst]
                      have hv24 : readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                          (hdr + ((j * (4 * L) + 0) * rw + 24) * w) = v 24 := rfl
                      dsimp only; rw [hv24]
                      cases hOpt : stepOpt with
                      | none =>
                        have hm : stepRAMMicro w R A u r (v 24 == 1) p0.val st = none := hOpt
                        simp [stepProbeOk, hm, hOpt]
                      | some p =>
                        have hm : stepRAMMicro w R A u r (v 24 == 1) p0.val st = some p := hOpt
                        have hSRO := hSR.2.2.2 (by simp [stepOk, stepOpt, hOpt])
                        have h24 : s.mem.getD (rp + 24) 0 = 1 ↔ p.1.halted = some true := by
                          have hp' : stepSt = p.1 := by simp [stepSt, stepOpt, hOpt]
                          rw [hp'] at hSRO
                          rw [hSRO.2.2.2.2.1, hSRO.2.2.2.2.2.1]
                          cases p.1.padded <;> simp
                        have hiIff : initOk = 1 ↔
                            (if r = ra then decide (st = ramInitState) else true) = true := by
                          dsimp only [initOk]; by_cases hr : r = ra <;> by_cases hs :
                            st = ramInitState <;> simp [hr, hs]
                        simp only [stepProbeOk, hm, hOpt, h24, if_neg hnl]
                        by_cases hi : initOk = 1
                        · by_cases hpq : p0 = p.2 <;> by_cases hh : p.1.halted = some true <;>
                            simp [hi, hiIff.mp hi, hpq, hh]
                        · have hnf : (if r = ra then decide (st = ramInitState) else true) =
                              false := by
                            cases hb : (if r = ra then decide (st = ramInitState) else true) with
                            | false => rfl
                            | true => exact absurd (hiIff.mpr hb) hi
                          simp [hi, hnf]
                    have hsp01 : stepProbeOk = 0 ∨ stepProbeOk = 1 := by
                      dsimp only [stepProbeOk]; split_ifs <;> omega
                    have hev17 : (MiniExpr.bin .mul (.var 17) (.bin .eq (ldOff 20 24)
                        (.const 1))).eval cfg witBits s.mem
                        (ER vp stepProbeOk x18 x19 rp 0 0 0) = resVal := by
                      dsimp only [MiniExpr.eval, miniBinEval, ldOff, diagRRLd, ER, Env,
                        diagUnpackEnv]
                      rw [← heqRes]; rcases hsp01 with h | h; · simp [h]
                      rw [h]; simp
                    have hev : Function.update (ER vp stepProbeOk x18 x19 rp 0 0 0) 17
                        ((MiniExpr.bin .mul (.var 17) (.bin .eq (ldOff 20 24) (.const 1))).eval
                          cfg witBits s.mem (ER vp stepProbeOk x18 x19 rp 0 0 0)) =
                        ER vp resVal x18 x19 rp 0 0 0 := by
                      funext x; fin_cases x <;> first | exact hev17 | rfl
                    rw [hev] at hf'
                    exact bpMono (by
                        dsimp only [ΔEnd, Δ4, Δ3, Δ2, Δ1, Δ0, asm, msm, srm, drm, dpm]
                        linarith only []) ⟨vp, x18, x19, rp, 0, 0, 0, hf'⟩)
              · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hnl
            have hThen : Mk (diagRRNextSim offMask offDecR offAlloc) (fun s => r + 1 < simEnd ∧
                  ∃ x18 x19, VRInv stepOk stepSt stepPr (Δ4 + 22) stepProbeOk x18 x19 0 s)
                (BranchPost ΔEnd) (ast w 25 + mst L + drt + 1650) := by
              intro code'; by_cases hrl : r + 1 < simEnd
              · exact miniStateOk_mono (fun _ h => h.2) (fun _ h => h) le_rfl
                  (diagRR_nextSim_ok hMask hDecR hAlloc hAllocPre hfpMin hfpK hw1 hwPowW hL1 hLW
                    h4LW hrw31
                  hRuW (by rw [hsE, hU]; exact Nat.sub_le _ _) hp0 hpr hst rfl rfl rfl hcond hrl
                    (by dsimp only [ΔEnd, asm, msm, srm, drm, dpm,
                      diagCheckRamRowBodyMem] at hs0Max ⊢; omega)
                    (by dsimp only [ΔEnd, Δ4, Δ3, Δ2, Δ1, Δ0, asm, msm, srm, drm, dpm]
                        linarith only []))
              · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h hrl
            intro code'
            exact diagRR_ifLt_ok hfpMin hs0E
              (condE := .bin .lt (.bin .add (.var 14) (.const 1)) (.var 13))
              (lh := r + 1) (rh := simEnd) (by dsimp only [MiniExpr.timeCost]; omega)
              (fun _ ⟨x18, x19, vp, rp, haV, hv0, hrp0, hSR, hmf⟩ =>
                ⟨_, _, hmf, ⟨oLt, ⟨oAd, trivial, cW1, lt_of_le_of_lt (Nat.succ_le_of_lt hcond.2)
                    (lt_of_le_of_lt (by rw [hsE, hU]; exact Nat.sub_le _ _)
                      (lt_trans hRuW hwPowW))⟩, trivial, trivial⟩, rfl,
                  by have := hmf.2.2
                     have hm : Δ4 + (MiniExpr.bin .lt (.bin .add (.var 14) (.const 1))
                         (.var 13) : MiniExpr 24).memCost + 12 ≤ diagCheckRamRowBodyMem w L := by
                       dsimp only [Δ4, Δ3, Δ2, Δ1, Δ0, asm, dpm, drm, srm, MiniExpr.memCost,
                         diagCheckRamRowBodyMem]; linarith only []
                     linarith only [this, hm, hs0Max], fun _ hfr hmf' => by
                    have ha' := arrOk_frame_above hfpK hv0 hfr haV
                    have hsr' := stepRAMResOk_frameDisj hfr (fun _ _ _ => by omega) hSR
                    have h22 : Δ4 + (MiniExpr.bin .lt (.bin .add (.var 14) (.const 1))
                        (.var 13) : MiniExpr 24).memCost ≤ Δ4 + 22 := by
                      dsimp only [MiniExpr.memCost]; linarith only []
                    exact ⟨fun h => ⟨h, x18, x19, vp, rp, ha', hv0, hrp0, hsr',
                        mutFrameInv_mono_delta h22 hmf'⟩,
                      fun h => ⟨h, x18, x19, vp, rp, ha', hv0, hrp0, hsr',
                        mutFrameInv_mono_delta h22 hmf'⟩⟩⟩)
              hElse hThen
          exact mOkT (by linarith only [])
            (miniStateOk_seq hInitG (miniStateOk_seq hStepCall (miniStateOk_seq hProbeChk
              hBNext)))
        · intro _ _ _ _ _ _ _ _ _ ⟨h, _⟩; exact absurd h h11
    dsimp only [dgSeqs]; exact mOkT (by linarith only []) (dgSeq2_seq hDec01 hG17)
  · intro _ _ _ _ _ _ _ _ _ ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hcond
theorem diagCheckRamRow_execOk {lib : List MiniInstr} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {offReadBEData offMask offDecP offDecR offStepRAM offAlloc : ℕ}
    (hReadBE : MiniSubSpec readBEDataSliceCode lib offReadBEData cfg dataBits witBits
      (fun _ args => ∃ len off base limit, args = [len, off, base, limit] ∧
        2 ^ len < 2 ^ cfg.W ∧ base + limit ≤ cfg.M ∧
        off + len < 2 ^ cfg.W ∧ base + off + len < 2 ^ cfg.W)
      (fun _ args _ res => ∃ len off base limit, args = [len, off, base, limit] ∧
        res = [readBigEndian len (fun i => if i < limit then dataBits (base + i) else false) off])
      (fun args => 6 + 4 + 14 * 4 + (args.getD 0 0 * 140 + 160))
      (fun args => 2 + 6 * 4 + (20 + (args.getD 0 0 + 1) * 80)))
    (hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
      (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
      (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0)))
    (hDecP : MiniSubSpec diagDecodeProbeCode lib offDecP cfg dataBits witBits
      (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
      (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime))
    (hDecR : MiniSubSpec diagDecodeRAMStateVecCode lib offDecR cfg dataBits witBits
      (fun m0 a => DiagDecodeRAMStatePre cfg m0 a)
      (fun m0 a _ res => DiagDecodeRAMStatePost m0 a res)
      (fun _ => diagDecodeRAMStateMem) (fun _ => diagDecodeRAMStateTime)) {offPhase5 : ℕ}
    (hStepRAM : MiniSubSpec (diagStepRAMMicroCode offPhase5) lib offStepRAM cfg dataBits witBits
      (fun m0 a => DiagStepRAMPre cfg m0 a) (fun m0 a m1 res => DiagStepRAMPost cfg m0 a m1 res)
      (fun _ => diagStepRAMMicroMem) (fun _ => diagStepRAMMicroTime))
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg
      dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ}, MiniExecBlockOk lib
        (diagCheckRamRowCode offReadBEData offMask offDecP offDecR offStepRAM offAlloc)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagCheckRamRowPre cfg s.mem args ∧
          s.mem.length + diagCheckRamRowMem (args.getD 2 0) (args.getD 3 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagCheckRamRowMem (args.getD 2 0) (args.getD 3 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagCheckRamRowPost cfg dataBits s.mem args res)
        (fun _ => diagCheckRamRowTime (args.getD 2 0) (args.getD 3 0)) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagCheckRamRowPre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagCheckRamRowPost cfg dataBits m0 a res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨p, j', n', db', hdr', w', R', A', u', i', L', nl', rw', U', sE', ha, hj',
        hp⟩ =>
      ⟨p, j', n', db', hdr', w', R', A', u', i', L', nl', rw', U', sE', ha, hj',
        arrOk_frameFalse hfr hp.1, hp.2⟩)
    (fun orig m0 _ _ res h0 _ _ ⟨p, j', w', L', ha, hfn⟩ =>
      ⟨p, j', w', L', ha, fun n' db' hdr' R' A' u' i' nl' rw' U' sE' hpO hj' =>
        hfn n' db' hdr' R' A' u' i' nl' rw' U' sE' ⟨arrOk_frameFalse h0 hpO.1, hpO.2⟩ hj'⟩)
    (fun a => diagCheckRamRowBodyMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckRamRowBodyTime (a.getD 2 0) (a.getD 3 0)) ?_
  intro Mut args vs cs fp s0 _ hfpMin hfpK hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, ⟨orig, hOrigFp, _, pO, jO, _, _, _, _, _, _, _, _, _, _, _, _, _, haO, _, hpO⟩,
      ⟨prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd, hArgs, hj, hPrm0⟩, hs0Max⟩
    hcont
  subst ms0; rw [hArgs] at haO; injection haO with hpEq _; rw [← hpEq] at hpO; subst hArgs
  change s0.mem.length + diagCheckRamRowBodyMem w L ≤ cfg.maxMem at hs0Max
  have hPrmBd : prmPtr + 13 ≤ fp := by
    have := hpO.1.1; simp only [List.length_cons, List.length_nil] at this; omega
  have ⟨hArrPrm, hw1, hwW, hdbM, hL1, hLW, h4LW, hnl, hrw, hU, hsE, hAu, h16u, hR1, hiR,
    hRuW, hhdr, hBit⟩ := hPrm0
  have hwPowW : 2 ^ w < 2 ^ cfg.W := cWp (by omega); have hrw31 : 31 ≤ rw := by omega
  have hrLt : i + R * j < R * u := by
    have := Nat.mul_le_mul_left R (by omega : j ≤ u - 1)
    have h2 : R - 1 + R * (u - 1) + 1 = R * u := by
      calc R - 1 + R * (u - 1) + 1 = R + R * (u - 1) := by omega
        _ = R * (1 + (u - 1)) := by ring
        _ = R * u := by congr 1; omega
    omega
  have hrW : i + R * j < 2 ^ w := lt_trans hrLt hRuW
  have hRAW : R * A < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_left R (by omega : A ≤ u)) hRuW
  have hrWcfg : i + R * j < 2 ^ cfg.W := lt_trans hrW hwPowW
  have hRAWcfg : R * A < 2 ^ cfg.W := lt_trans hRAW hwPowW
  let asm := diagAllocSlotMem; let ast := diagAllocSlotTime; let drm := diagDecodeRAMStateMem
  let drt := diagDecodeRAMStateTime; let dpm := diagDecodeProbeMem; let dpt := diagDecodeProbeTime
  let msm := diagMaskMem; let mst := diagMaskTime; let srm := diagStepRAMMicroMem
  let srt := diagStepRAMMicroTime; let Mk := Mk lib cfg dataBits witBits
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  have hs0M : diagCheckRamRowBodyMem w L =
      asm w 30 + asm w 25 + msm L + srm + 2 * drm + dpm + w * 140 + 9500 := rfl
  let sw := diagRRSw dataBits n db hdr w L rw j; let v := sw 0
  let vArr := diagRRVArr dataBits n db hdr w L rw j
  have hvArrLen : vArr.length = 30 := by simp [vArr, diagRRVArr]
  have hnW : n < 2 ^ cfg.W := lt_of_le_of_lt (by omega) cfg.hMW
  have hAllocPre : ∀ sl cnt, sl < 4 * L → cnt ≤ 31 →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, 0, cnt] := fun sl cnt hsl _ => by
    refine ⟨n, db, hdr, w, L, rw, j, sl, 0, cnt, rfl, hw1, hwPowW, hdbM, hL1, h4LW, by omega, ?_⟩
    have h1 : (j * (4 * L) + sl) * rw + (0 + cnt) ≤ (j + 1) * (4 * L) * rw := by
      have ha : j * (4 * L) + sl + 1 ≤ (j + 1) * (4 * L) := by rw [Nat.add_mul, Nat.one_mul]; omega
      calc (j * (4 * L) + sl) * rw + (0 + cnt) ≤ (j * (4 * L) + sl) * rw + rw := by omega
        _ = (j * (4 * L) + sl + 1) * rw := by ring
        _ ≤ (j + 1) * (4 * L) * rw := Nat.mul_le_mul_right rw ha
    have h2 : (j + 1) * (4 * L) ≤ 4 * L * u := by
      rw [Nat.mul_comm (j + 1)]; exact Nat.mul_le_mul_left _ hj
    have h4 := Nat.mul_le_mul_right w (le_trans h1 (Nat.mul_le_mul_right rw h2)); omega
  let r := i + R * j; let ra := R * A
  let chkZero := diagRRChkZero; let ldOff := diagRRLd; let eqLd := diagRREqLd
  let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd; let ER := Env r ra
  let VInv := diagRRVInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  let VRInv := diagRRVRInv cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u i L nl rw
    simEnd
  have hUp : Mk diagUnpackPrmCode (fun s => s = s0 ∧ Mf (fun idx : Fin 24 =>
        [prmPtr, j, w, L].getD idx.1 0) 0 s)
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        Mf (Env 0 0 0 0 0 0 0 0 0 0) 284 s) 150 :=
    diagUnpackPrm_ok (args0 := [prmPtr, j, w, L]) rfl rfl (by dsimp; omega) hPrmBd hs0Max
      (by dsimp only [diagCheckRamRowBodyMem]; omega) hPrm0
  have hSets1 : Mk (dgSets [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
        (15, .bin .mul (.var 6) (.var 7)), (17, .const 1)])
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        Mf (Env 0 0 0 0 0 0 0 0 0 0) 284 s) (fun s => Mf (ER 0 1 0 0 0 0 0 0) 374 s) 42 :=
    miniStateOk_mono (fun _ h => h.2) (fun _ h => h) le_rfl
      (dgSetsPure_ok [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
          (15, .bin .mul (.var 6) (.var 7)), (17, .const 1)] (by decide) (by decide)
        (by have hdm : dgSetsMem ([(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
              (15, .bin .mul (.var 6) (.var 7)), (17, .const 1)] :
              List (Fin 24 × MiniExpr 24)) ≤ 90 := by decide
            dsimp only [diagCheckRamRowBodyMem] at hs0Max; omega)
        (fun _ _ => by
          refine dgSets_cons_eq (env' := Env r 0 0 0 0 0 0 0 0 0)
            ⟨oAd, trivial, ⟨oMl, trivial, trivial,
              lt_of_le_of_lt (Nat.le_add_left _ _) hrWcfg⟩, hrWcfg⟩
            (by funext x; fin_cases x <;> rfl) ?_
          refine dgSets_cons_eq (env' := ER 0 0 0 0 0 0 0 0) ⟨oMl, trivial, trivial, hRAWcfg⟩
            (by funext x; fin_cases x <;> rfl) ?_
          exact dgSets_cons_eq (env' := ER 0 1 0 0 0 0 0 0) (cW (by decide))
            (by funext x; fin_cases x <;> rfl) ⟨trivial, rfl⟩))
  have hAllocV : Mk (dgCall offAlloc 16 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
        .var 1, .const 0, .const 0, .const 30])
      (fun s => Mf (ER 0 1 0 0 0 0 0 0) 374 s) (VInv (456 + asm w 30) 1 0 0 0 0 0 0)
      (ast w 30 + 38) :=
    dgCallAllocSlot_ok hAlloc (Δ := 374) (maxExtra := asm w 30) (maxTime := ast w 30)
      (maxΔ := 82 + asm w 30) (maxT := ast w 30 + 38)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega) (fun s hmf => by
        have hargs : evalArgs cfg witBits s.mem (ER 0 1 0 0 0 0 0 0) [.var 2, .var 3, .var 4,
            .var 5, .var 10, .var 12, .var 1, .const 0, .const 0, .const 30] =
            [n, db, hdr, w, L, rw, j, 0, 0, 30] := rfl
        have := hmf.2.2; refine ⟨_, hmf, ⟨trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, cW (by decide), cW (by decide), cW (by decide), trivial⟩,
          by rw [hargs]; exact hAllocPre 0 30 (by omega) (by decide),
          by rw [hargs]; exact le_rfl, by rw [hargs]; exact le_rfl,
          by rw [hargs]; change s.mem.length + argsMemCost _ + asm w 30 + 20 ≤ cfg.maxMem
             dsimp only [argsMemCost, MiniExpr.memCost, asm, diagCheckRamRowBodyMem] at *; omega,
          fun s' vPtr hf' _ hPost => ?_⟩
        rcases hPost with ⟨_, _, _, _, _, _, _, _, _, _, ptr', hEqA, hRes, hmp, harr⟩
        rw [hargs] at hEqA; cases hEqA; cases hRes
        have heq : Function.update (ER 0 1 0 0 0 0 0 0) 16 vPtr = ER vPtr 1 0 0 0 0 0 0 := by
          funext x; fin_cases x <;> rfl
        simp only [Nat.zero_add] at harr; rw [heq] at hf'
        exact ⟨vPtr, harr, le_trans hmf.2.1.1 hmp, mutFrameInv_mono_delta (by omega) hf'⟩)
  let decPVal := if (decodeProbeTuple v 25).isSome then 1 else 0; let Δ0 := 532 + asm w 30 + dpm
  have hDecP0 : Mk (dgCall offDecP 19 [.bin .add (.var 16) (.const 25)])
      (VInv (456 + asm w 30) 1 0 0 0 0 0 0) (VInv (488 + asm w 30 + dpm) 1 0 decPVal 0 0 0 0)
      (dpt + 13) :=
    dgCallDecodeProbe_ok hDecP (Δ := 456 + asm w 30) (maxΔ := 32 + dpm) (maxT := dpt + 13)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega) (fun s ⟨vPtr, haV, hv0, hmf⟩ => by
        have hlenV := diagRR_arrLen haV hvArrLen (le_refl 30)
        have hwV := diagRR_arrLtW haV hvArrLen (by decide : 25 ≤ 30)
        have h16 : ER vPtr 1 0 0 0 0 0 0 16 = vPtr := rfl
        have := hmf.2.2; refine ⟨ER vPtr 1 0 0 0 0 0 0, hmf,
          ⟨⟨oAd, trivial, cW (by decide),
            by dsimp only [MiniBinSafe, MiniExpr.eval]; rw [h16]; exact hwV⟩, trivial⟩,
          ⟨vPtr + 25, by simp only [evalArgs, List.map, MiniExpr.eval, miniBinEval, h16],
            by omega, fun t ht => by
            rw [Nat.add_assoc]; exact (haV.2.2 (25 + t) (by rw [hvArrLen]; omega)).1⟩,
          by dsimp only [argsMemCost, MiniExpr.memCost, asm, dpm, diagCheckRamRowBodyMem] at *
             omega,
          fun s' rv hf' hfr hPost => ?_⟩
        rcases hPost with ⟨p', hEqA, hRes⟩
        cases hEqA; simp only [List.cons.injEq, and_true] at hRes
        have hcg : decodeProbeTuple (fun o => s.mem.getD (vPtr + 25 + o) 0) 0 =
            decodeProbeTuple v 25 := decodeProbeTuple_congr fun o ho => by
          rw [Nat.zero_add, Nat.add_assoc, (haV.2.2 (25 + o) (by rw [hvArrLen]; omega)).2.1]
          simp only [diagRRVArr, v, sw, List.getElem_map, List.getElem_range]
        have hRes' : rv = if (decodeProbeTuple v 25).isSome then 1 else 0 := by
          change rv = if (decodeProbeTuple (fun o => s.mem.getD (vPtr + 25 + o) 0) 0).isSome
            then 1 else 0 at hRes
          rw [hcg] at hRes; exact hRes
        subst hRes'
        have heq : Function.update (ER vPtr 1 0 0 0 0 0 0) 19 decPVal =
            ER vPtr 1 0 decPVal 0 0 0 0 := by funext x; fin_cases x <;> rfl
        rw [heq] at hf'
        exact ⟨vPtr, arrOk_frame_above hfpK hv0 hfr haV, hv0,
          mutFrameInv_mono_delta (by omega) hf'⟩)
  let ok0 := if (decodeProbeTuple v 25).isSome ∧ v 27 = r then 1 else 0
  have hSetOk0 : Mk (dgSet 17 (.bin .mul (.var 19) (eqLd 27 (.var 14))))
      (VInv (488 + asm w 30 + dpm) 1 0 decPVal 0 0 0 0) (VInv Δ0 ok0 0 decPVal 0 0 0 0) 22 :=
    dgSet_ok (K := 24) (Δ := 488 + asm w 30 + dpm) (Δ' := 44) (maxT := 22) (by decide) (by decide)
      (fun s ⟨vPtr, haV, hv0, hmf⟩ => by
      have hlenV := diagRR_arrLen haV hvArrLen (le_refl 30)
      have hwV := diagRR_arrLtW haV hvArrLen (by decide : 27 ≤ 30)
      have hne27 := (haV.2.2 27 (by rw [hvArrLen]; decide)).1
      have hg27 := (haV.2.2 27 (by rw [hvArrLen]; decide)).2.1
      have hv27 : vArr[27]'(by rw [hvArrLen]; decide) = v 27 := rfl
      have hsf : (MiniExpr.bin .mul (.var 19) (eqLd 27 (.var 14))).safe cfg witBits s.mem
          (ER vPtr 1 0 decPVal 0 0 0 0) :=
        ⟨oMl, trivial, ⟨oEq, ⟨⟨oAd, trivial, cW (by decide),
            by change vPtr + 27 < 2 ^ cfg.W; exact hwV⟩,
            by change vPtr + 27 < s.mem.length; omega,
            by change vPtr + 27 ≠ cfg.M; exact hne27⟩,
          trivial, trivial⟩, by
            change decPVal * (if s.mem.getD (vPtr + 27) 0 = r then 1 else 0) < 2 ^ cfg.W
            dsimp only [decPVal]; split_ifs <;> exact lt_of_le_of_lt (by omega) cW2⟩
      have := hmf.2.2; refine ⟨_, hmf, hsf,
        by dsimp only [MiniExpr.memCost, eqLd, ldOff, diagRREqLd, diagRRLd, asm, dpm,
            diagCheckRamRowBodyMem] at *; omega,
        fun s' hf' hfr => ?_⟩
      have hev17 : (MiniExpr.bin .mul (.var 19) (eqLd 27 (.var 14))).eval cfg witBits s.mem
          (ER vPtr 1 0 decPVal 0 0 0 0) = ok0 := by
        have h27eq : s.mem.getD (vPtr + 27) 0 = v 27 := hg27.trans hv27
        dsimp only [MiniExpr.eval, miniBinEval, eqLd, ldOff, diagRREqLd, diagRRLd, ER, Env,
          diagUnpackEnv, decPVal, ok0]; simp only [h27eq]
        by_cases hd : (decodeProbeTuple v 25).isSome <;> by_cases h27 : v 27 = r <;> simp [hd, h27]
      have hev : Function.update (ER vPtr 1 0 decPVal 0 0 0 0) 17
          ((MiniExpr.bin .mul (.var 19) (eqLd 27 (.var 14))).eval cfg witBits s.mem
            (ER vPtr 1 0 decPVal 0 0 0 0)) = ER vPtr ok0 0 decPVal 0 0 0 0 := by
        funext x; fin_cases x <;> first | exact hev17 | rfl
      rw [hev] at hf'
      exact ⟨vPtr, arrOk_frame_above hfpK hv0 hfr haV, hv0,
        mutFrameInv_mono_delta (by dsimp only [Δ0]; omega) hf'⟩)
  let resBool := diagRamRowBool dataBits n db hdr w R A u i L rw simEnd j
  let ΔEnd := asm w 30 + asm w 25 + msm L + srm + 2 * drm + dpm + w * 140 + 9480
  let BranchPost := diagRRBranchPost cfg Mut dataBits witBits fp s0 vs cs prmPtr j n db hdr w R A u
    i L nl rw simEnd
  let resVal := if resBool then 1 else 0
  have hDescr : Mk (diagRRDescr offReadBEData)
      (fun s => r < ra ∧ VInv (Δ0 + 18) ok0 0 decPVal 0 0 0 0 s) (BranchPost ΔEnd)
      (w * 80 + 1650) :=
    diagRR_descr_ok hReadBE hfpK hs0Max hw1 hwPowW hdbM hhdr hBit hnW
  have hOut : Mk diagRROut
      (fun s => ¬ r < ra ∧ simEnd ≤ r ∧ VInv (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
      (BranchPost ΔEnd) 1400 :=
    diagRR_out_ok hfpK hs0Max
  have hStepSub := miniSubSpec_post_of_pre hStepRAM
    (by rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩; rfl)
  have hSim : Mk (diagRRSim offMask offDecR offStepRAM offAlloc)
      (fun s => ¬ r < ra ∧ r < simEnd ∧ VInv (Δ0 + 36) ok0 0 decPVal 0 0 0 0 s)
      (BranchPost ΔEnd) (ast w 25 + mst L + srt + 2 * drt + 3280) :=
    diagRR_sim_ok hMask hDecR hAlloc hAllocPre hfpMin hfpK hs0Max hw1 hwW hwPowW hL1 hLW h4LW hrw31
      hU hsE hRuW hrWcfg hRAWcfg hStepSub
  have hs0E : s0.mem.length + ΔEnd + 4 ≤ cfg.maxMem := by
    have hle : ΔEnd + 4 ≤ diagCheckRamRowBodyMem w L := by
      dsimp only [ΔEnd, asm, msm, srm, drm, dpm, diagCheckRamRowBodyMem]
      clear hSim hOut hDescr hSetOk0 hDecP0 hAllocV hSets1 hUp hReadBE hMask hDecP
      clear hDecR hStepRAM hAlloc hAllocPre hcont hs0Max
      omega
    rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add_left hle s0.mem.length) hs0Max
  have hΔEnd12 : ΔEnd + 20 ≤ diagCheckRamRowBodyMem w L := by
    dsimp only [ΔEnd, asm, msm, srm, drm, dpm, diagCheckRamRowBodyMem]
    clear hSim hOut hDescr hSetOk0 hDecP0 hAllocV hSets1 hUp hReadBE hMask hDecP
    clear hDecR hStepRAM hAlloc hAllocPre hcont hs0Max hs0E; omega
  have hs0E12 : s0.mem.length + ΔEnd + 20 ≤ cfg.maxMem := by linarith only [hΔEnd12, hs0Max]
  have hGeRA : Mk (diagRRGeRA offMask offDecR offStepRAM offAlloc)
      (fun s => ¬ r < ra ∧ VInv (Δ0 + 18) ok0 0 decPVal 0 0 0 0 s) (BranchPost ΔEnd)
      (ast w 25 + mst L + srt + 2 * drt + 3300) := by
    intro code'
    exact diagRR_ifLt_ok (P := fun s => ¬ r < ra ∧ VInv (Δ0 + 18) ok0 0 decPVal 0 0 0 0 s)
      hfpMin hs0E (condE := .bin .lt (.var 14) (.var 13)) (lh := r)
      (rh := simEnd)
      (by have ht : (MiniExpr.bin .lt (.var 14) (.var 13) : MiniExpr 24).timeCost = 9 := rfl
          have hm : 1400 ≤ ast w 25 + mst L + srt + 2 * drt + 3280 :=
            le_trans (by decide : 1400 ≤ 3280) (Nat.le_add_left _ _)
          rw [ht, Nat.max_eq_right hm]; linarith)
      (fun _ ⟨hnra, vp, haV, hv0, hmf⟩ => ⟨_, _, hmf, ⟨oLt, trivial, trivial, trivial⟩, rfl,
        by have := hmf.2.2; dsimp only [MiniExpr.memCost]; omega, fun _ hfr hmf' =>
          let ha' := arrOk_frame_above hfpK hv0 hfr haV
          let hm' := mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega) hmf'
          ⟨fun h => ⟨hnra, Nat.le_of_not_lt h, vp, ha', hv0, hm'⟩,
           fun h => ⟨hnra, h, vp, ha', hv0, hm'⟩⟩⟩)
      hOut hSim
  have hIfOuter : Mk (seqMini ((MiniExpr.bin .lt (.var 14) (.var 15)).compile 0)
        (ifJzMini (diagRRGeRA offMask offDecR offStepRAM offAlloc) (diagRRDescr offReadBEData)))
      (VInv Δ0 ok0 0 decPVal 0 0 0 0) (BranchPost ΔEnd)
      (w * 80 + ast w 25 + mst L + srt + 2 * drt + 3400) :=
    diagRR_ifLt_ok (P := VInv Δ0 ok0 0 decPVal 0 0 0 0)
      (maxT := w * 80 + ast w 25 + mst L + srt + 2 * drt + 3400)
      hfpMin hs0E (condE := .bin .lt (.var 14) (.var 15)) (lh := r)
      (rh := ra)
      (by have ht : (MiniExpr.bin .lt (.var 14) (.var 15) : MiniExpr 24).timeCost = 9 := rfl
          rw [ht]
          simpa only [Nat.add_assoc] using diagRR_ifOuter_time (w * 80)
            (ast w 25 + mst L + srt + 2 * drt))
    (fun _ ⟨vp, haV, hv0, hmf⟩ => ⟨_, _, hmf, ⟨oLt, trivial, trivial, trivial⟩, rfl,
      by have := hmf.2.2; dsimp only [MiniExpr.memCost]; omega, fun _ hfr hmf' =>
        let ha' := arrOk_frame_above hfpK hv0 hfr haV
        let hm' := mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega) hmf'
        ⟨fun h => ⟨h, vp, ha', hv0, hm'⟩, fun h => ⟨h, vp, ha', hv0, hm'⟩⟩⟩)
    hGeRA hDescr
  have hRet : Mk (seqMini ((MiniExpr.var 17 : MiniExpr 24).compile 0) freeFrameProg)
      (BranchPost ΔEnd)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagCheckRamRowBodyMem w L ∧
        DiagCheckRamRowPost cfg dataBits s0.mem [prmPtr, j, w, L] res) 6 :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, hok, hfr, hlen, hp⟩ => ⟨res, hok, hfr, by linarith only [hlen, hΔEnd12], hp⟩)
      le_rfl
      (dgReturn_ok (lib := lib) (cfg := cfg) (Mut := Mut) (OuterMut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs)
        (e := (.var 17 : MiniExpr 24)) (Δ := ΔEnd) (maxMemRet := 12) (maxT := 6)
        (args := [prmPtr, j, w, L])
        (PostMem := fun m0 a _ r => DiagCheckRamRowPost cfg dataBits m0 a r)
        (fun _ h => h) hMutB (by decide) (by decide) (P := BranchPost ΔEnd)
        (fun _ ⟨_, _, _, _, _, _, _, hmf⟩ => by
          have hs := hmf.2.2
          refine ⟨_, hmf, trivial, by dsimp only [MiniExpr.memCost]; linarith only [hs, hs0E12],
            fun _ _ =>
            ⟨prmPtr, j, w, L, rfl, fun n' db' hdr' R' A' u' i' nl' rw' U' sE' hp' _ => ?_⟩⟩
          obtain ⟨g0, g1, g2, _, g4, g5, g6, g7, _, _, g10, _, g12⟩ := diagPrm_unique hPrm0 hp'
          change [if resBool then 1 else 0] =
            [if diagRamRowBool dataBits n' db' hdr' w R' A' u' i' L rw' sE' j then 1 else 0]
          rw [← g0, ← g1, ← g2, ← g4, ← g5, ← g6, ← g7, ← g10, ← g12]))
  let pre5 : List (List MiniInstr) := [diagUnpackPrmCode,
    dgSets (K := 24) [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
      (15, .bin .mul (.var 6) (.var 7)), (17, .const 1)],
    dgCall (K := 24) offAlloc 16 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
      .const 0, .const 0, .const 30], dgCall (K := 24) offDecP 19
        [.bin .add (.var 16) (.const 25)],
    dgSet (K := 24) 17 (.bin .mul (.var 19) (diagRREqLd 27 (.var 14)))]
  let post2 : List (List MiniInstr) := [
    seqMini ((MiniExpr.bin .lt (.var 14) (.var 15) : MiniExpr 24).compile 0)
      (ifJzMini (diagRRGeRA offMask offDecR offStepRAM offAlloc) (diagRRDescr offReadBEData)),
    seqMini ((MiniExpr.var 17 : MiniExpr 24).compile 0) freeFrameProg]
  have hBodyEq : diagCheckRamRowBody offReadBEData offMask offDecP offDecR offStepRAM offAlloc =
      seqMini (dgSeqs pre5) (dgSeqs post2) :=
    dgSeqs_append pre5 post2 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  have hPre5 : Mk (dgSeqs pre5)
      (fun s => s = s0 ∧ Mf (fun idx : Fin 24 => [prmPtr, j, w, L].getD idx.1 0) 0 s)
      (VInv Δ0 ok0 0 decPVal 0 0 0 0) (ast w 30 + dpt + 265) :=
    mOkT (by omega : 150 + (42 + ((ast w 30 + 38) + ((dpt + 13) + 22))) ≤ ast w 30 + dpt + 265)
      (miniStateOk_seq hUp (miniStateOk_seq hSets1 (miniStateOk_seq hAllocV
        (miniStateOk_seq hDecP0 hSetOk0))))
  have hAll : Mk (seqMini (dgSeqs pre5) (dgSeqs post2))
      (fun s => s = s0 ∧ Mf (fun idx : Fin 24 => [prmPtr, j, w, L].getD idx.1 0) 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagCheckRamRowBodyMem w L ∧
        DiagCheckRamRowPost cfg dataBits s0.mem [prmPtr, j, w, L] res)
      (diagCheckRamRowBodyTime w L) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [diagCheckRamRowBodyTime, ast, drt, dpt, mst, srt]; linarith only [])
      (miniStateOk_seq hPre5 (miniStateOk_seq hIfOuter hRet))
  rw [← hBodyEq] at hAll
  exact hAll hext hc hrel hlen hpc ⟨rfl, hf0⟩ hcont
/-! ### 15. `diagCheckLayersSorted` -/
theorem dgCallProbeCE_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {offProbeCE offKeyCmp : ℕ}
    (hProbeCE : MiniSubSpec (diagProbeCompareExchangeCode offKeyCmp) lib offProbeCE cfg
      dataBits witBits (fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
      (fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
      (fun _ => diagProbeCompareExchangeMem) (fun _ => diagProbeCompareExchangeTime))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop} {Δ maxΔ maxT : ℕ}
    (hAM : argsMemCost argEs + diagProbeCompareExchangeMem + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + diagProbeCompareExchangeTime + 7 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧ DiagProbeCompareExchangePre cfg s.mem args ∧
      s.mem.length + argsMemCost argEs + diagProbeCompareExchangeMem + 20 ≤ cfg.maxMem ∧
      (∀ s' retVal, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagProbeCompareExchangePost cfg s.mem args [retVal] → Q s')) :
    MiniStateOk lib (dgCall offProbeCE iOut argEs) cfg dataBits witBits P Q maxT := by
  have hSub' := miniSubSpec_post_of_pre hProbeCE (by
    rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h)
  intro code; exact dgCallMem_ok hSub'
    (fun _ _ _ f ⟨w, b, t, r, a, m, o, ps, pm, po, ha, hw, hW, hb, ht, hr, p1, p2, p3⟩ =>
      ⟨w, b, t, r, a, m, o, ps, pm, po, ha, hw, hW, hb, ht, hr, probeMemOk_frameFalse f p1,
        probeMemOk_frameFalse f p2, probeMemOk_frameFalse f p3⟩)
    (fun _ _ _ _ _ f _ ⟨hp1, hlen⟩ => ⟨fun ⟨w, b, t, r, a, m, o, ps, pm, po, ha, hw, hW,
        hb, ht, hr, p1, p2, p3⟩ => by
      obtain ⟨w', b', t', r', a', m', o', ha', hl', fn⟩ := hp1 ⟨w, b, t, r, a, m, o, ps, pm, po,
        ha, hw, hW, hb, ht, hr, probeMemOk_frameFalse f p1, probeMemOk_frameFalse f p2,
        probeMemOk_frameFalse f p3⟩
      exact ⟨w', b', t', r', a', m', o', ha', hl', fun x y z q1 q2 q3 => fn x y z
        (probeMemOk_frameFalse f q1) (probeMemOk_frameFalse f q2)
        (probeMemOk_frameFalse f q3)⟩, hlen⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2) hAM hAT (fun s hp => by
      obtain ⟨env, hmf, has, hpre, hmm, hq⟩ := hP s hp
      exact ⟨env, hmf, has, hpre, le_rfl, le_rfl, hmm, fun s' rv hf' hfr ⟨hp1,
        _⟩ => hq s' rv hf' hfr (hp1 hpre)⟩)
theorem dgCallSortedMemStep_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp K : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {offSorted offKeyCmp : ℕ}
    (hSorted : MiniSubSpec (diagSortedMemStepOkCode offKeyCmp) lib offSorted cfg
      dataBits witBits (fun m0 a => DiagSortedMemStepPre cfg m0 a)
      (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
      (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime))
    {iOut : Fin K} {argEs : List (MiniExpr K)} {P Q : MiniState → Prop} {Δ maxΔ maxT : ℕ}
    (hAM : argsMemCost argEs + diagSortedMemStepMem + 20 ≤ maxΔ)
    (hAT : argsTimeCost argEs + diagSortedMemStepTime + 7 ≤ maxT) (hP : ∀ s, P s → ∃ env,
      let args := evalArgs cfg witBits s.mem env argEs
      MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0 env vs cs Δ s ∧
      argsSafe cfg witBits s.mem env argEs ∧ DiagSortedMemStepPre cfg s.mem args ∧
      s.mem.length + argsMemCost argEs + diagSortedMemStepMem + 20 ≤ cfg.maxMem ∧
      (∀ s' retVal, MutFrameInv cfg Mut (fun _ => False) dataBits witBits fp K s0
          (Function.update env iOut retVal) vs cs (Δ + maxΔ) s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        DiagSortedMemStepPost cfg s.mem args [retVal] → Q s')) :
    MiniStateOk lib (dgCall offSorted iOut argEs) cfg dataBits witBits P Q maxT := by
  have hSub' := miniSubSpec_post_of_pre hSorted (by
    rintro _ _ _ _ _ ⟨_, _, _, _, _, _, _, h, _⟩; exact h)
  intro code; exact dgCallMem_ok hSub'
    (fun _ _ _ f ⟨w, h, p, c, q, v, p1, p2, ha, hw, hW, hh, hc, hv, q1, q2⟩ =>
      ⟨w, h, p, c, q, v, p1, p2, ha, hw, hW, hh, hc, hv, probeMemOk_frameFalse f q1,
        probeMemOk_frameFalse f q2⟩)
    (fun _ _ _ _ _ f _ ⟨hp1, hlen⟩ => ⟨fun ⟨w, h, p, c, q, v, p1, p2, ha, hw, hW, hh, hc, hv,
        q1, q2⟩ => by
      obtain ⟨w', h', p', c', q', v', ha', hl', fn⟩ := hp1 ⟨w, h, p, c, q, v, p1, p2, ha, hw, hW,
        hh, hc, hv, probeMemOk_frameFalse f q1, probeMemOk_frameFalse f q2⟩
      exact ⟨w', h', p', c', q', v', ha', hl', fun x y r1 r2 =>
        fn x y (probeMemOk_frameFalse f r1) (probeMemOk_frameFalse f r2)⟩, hlen⟩)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h => h.2) hAM hAT (fun s hp => by
      obtain ⟨env, hmf, has, hpre, hmm, hq⟩ := hP s hp
      exact ⟨env, hmf, has, hpre, le_rfl, le_rfl, hmm, fun s' rv hf' hfr ⟨hp1,
        _⟩ => hq s' rv hf' hfr (hp1 hpre)⟩)
def diagLayersSortedBool (dataBits : ℕ → Bool) (n db hdr w R _u i L numLayers rw j : ℕ) : Bool :=
  let y : Fin n → Bool := fun x => dataBits (db + x.val)
  let sw : ℕ → ℕ → ℕ := fun sl off => readFinBE y w (hdr + ((j * (4 * L) + sl) * rw + off) * w)
  let v : ℕ → ℕ := sw 0
  let rcvVec : ℕ → ℕ → ℕ := fun mask off =>
    match diagMaskSlot L mask with
    | none => 0
    | some m => if off < rw then sw (3 + 2 * m.val) off else 0
  let r := i + R * j; let sched := bitonicSchedule L
  let layerCheck := (List.finRange numLayers).all fun lIdx =>
    let (spanBit, strideBit) := sched.getD lIdx.val (0, 0); let mask := 2 ^ strideBit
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
        | some _,
          some pPrev =>
          sortedMemStepOk w true pPrev (rcvVec ((r - 1) ^^^ r) (30 + 5 * numLayers)) pFinal curVal
        | _, _ => false
  layerCheck && sortedOk
def diagCLSOffSelf : MiniExpr 24 := .bin .add (.const 25) (.bin .mul (.const 5) (.var 18))
def diagCLSOffOut : MiniExpr 24 :=
  .bin .add (.const 25) (.bin .mul (.const 5) (.bin .add (.var 18) (.const 1)))
def diagCLSOffFin : MiniExpr 24 := .bin .add (.const 25) (.bin .mul (.const 5) (.var 11))
def diagCLSInnerCore (offDecP offProbeCE offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgCall offAlloc (20 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1, .const 0,
    diagCLSOffSelf, .const 5],
  dgCall offAlloc (21 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
    .bin .add (.const 3) (.bin .mul (.const 2) (.var 23)), diagCLSOffSelf, .const 5],
  dgCall offAlloc (22 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1, .const 0,
    diagCLSOffOut, .const 5],
  dgCall offDecP (23 : Fin 24) [.var 20], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
    dgGuardNz (K := 24) (.var 23) (dgSeqs [
    dgCall offDecP (23 : Fin 24) [.var 21], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
      dgGuardNz (K := 24) (.var 23) (dgSeqs [
      dgCall offDecP (23 : Fin 24) [.var 22], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
        dgGuardNz (K := 24) (.var 23) (dgSeqs [
        dgCall offProbeCE (23 : Fin 24)
          [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14, .var 20,
          .var 21, .var 22], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])])])]
def diagCLSInnerBody (offMask offDecP offProbeCE offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgCall offMask (23 : Fin 24) [.var 10, .bin .shl (.const 1) (.bin .sub (.var 16) (.var 17))],
  seqMini ((MiniExpr.bin .lt (.var 23) (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const
    1)) : MiniExpr 24).compile 0)
    (ifJzMini (dgSet (15 : Fin 24) (.const 0)) (diagCLSInnerCore offDecP offProbeCE offAlloc)),
  dgSets (K := 24) [(18, .bin .add (.var 18) (.const 1)), (17, .bin .add (.var 17) (.const 1))]]
def diagCLSOuterBody (offMask offDecP offProbeCE offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgSets (K := 24) [(17, .const 0), (19, .bin .add (.var 16) (.const 1))],
  whileMini (((MiniExpr.bin .lt (.var 17)
    (.var 19) : MiniExpr 24)).compile 0) (diagCLSInnerBody offMask offDecP
    offProbeCE offAlloc), dgSet (16 : Fin 24) (.bin .add (.var 16) (.const 1))]
def diagCLSSortZero (offSorted : ℕ) : List MiniInstr := dgGuardNz (K := 24)
  (.var 21) (dgSeqs [
  dgCall offSorted (23 : Fin 24) [.var 5, .const 0, .var 20, .const 0, .var 20,
    .load (.bin .add (.var 20) (.const 5))], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])
def diagCLSSortNz (offMask offDecP offSorted offAlloc : ℕ) : List MiniInstr := dgSeqs [
  dgCall offMask (22 : Fin 24) [.var 10, .bin .bxor (.bin .sub (.var 14) (.const 1)) (.var 14)],
  seqMini ((MiniExpr.bin .lt (.var 22) (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const
    1)) : MiniExpr 24).compile 0) (ifJzMini (dgSet (15 : Fin 24) (.const 0)) (dgSeqs [
      dgCall offAlloc (22 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
        .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), diagCLSOffFin, .const 6],
      dgCall offDecP (23 : Fin 24) [.var 22], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
      dgGuardNz (K := 24) (.bin .mul (.var 21) (.var 23)) (dgSeqs [
        dgCall offSorted (23 : Fin 24)
          [.var 5, .const 1, .var 22, .load (.bin .add (.var 22) (.const 5)),
          .var 20, .load (.bin .add (.var 20) (.const 5))],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])]))]
def diagCheckLayersSortedBody (offMask offDecP offProbeCE offSorted offAlloc : ℕ) : List MiniInstr
  := dgSeqs [ diagUnpackPrmCode,
  dgSets (K := 24) [(14, .bin .add (.var 9)
    (.bin .mul (.var 6) (.var 1))), (15, .const 1), (16, .const 0),
    (18, .const 0)],
  whileMini (((MiniExpr.bin .lt (.var 16)
    (.var 10) : MiniExpr 24)).compile 0) (diagCLSOuterBody offMask offDecP
    offProbeCE offAlloc),
  dgCall offAlloc (20 : Fin 24) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1, .const 0,
    diagCLSOffFin, .const 6],
  dgCall offDecP (21 : Fin 24) [.var 20], dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 21)),
  seqMini ((MiniExpr.var 14 : MiniExpr 24).compile 0)
    (ifJzMini (diagCLSSortZero offSorted) (diagCLSSortNz offMask offDecP offSorted offAlloc)),
  seqMini ((MiniExpr.var 15 : MiniExpr 24).compile 0) freeFrameProg]
def diagCheckLayersSortedCode (offMask offDecP offProbeCE offSorted offAlloc : ℕ) : List MiniInstr
  := seqMini (allocFrameProg 4 24) (diagCheckLayersSortedBody offMask offDecP offProbeCE offSorted
    offAlloc)
def diagLayerStepMem (w L : ℕ) : ℕ :=
  diagMaskMem L + 3 * diagAllocSlotMem w 5 + 3 * diagDecodeProbeMem + diagProbeCompareExchangeMem +
    850
def diagLayerStepTime (w L : ℕ) : ℕ :=
  diagMaskTime L + 3 * diagAllocSlotTime w 5 + 3 * diagDecodeProbeTime +
    diagProbeCompareExchangeTime + 530
def diagCheckLayersSortedBodyMem (w L : ℕ) : ℕ :=
  (2 * Compression.bitonicLayerCount L + L + 1) * diagLayerStepMem w L +
    2 * diagAllocSlotMem w 6 + diagMaskMem L + 2 * diagDecodeProbeMem + diagSortedMemStepMem + 1200
def diagCheckLayersSortedBodyTime (w L : ℕ) : ℕ :=
  (2 * Compression.bitonicLayerCount L + L + 2) * diagLayerStepTime w L +
    2 * diagAllocSlotTime w 6 + diagMaskTime L + 2 * diagDecodeProbeTime + diagSortedMemStepTime +
      800
def diagCheckLayersSortedMem (w L : ℕ) : ℕ := 24 + 4 + 14 * 4 + diagCheckLayersSortedBodyMem w L
def diagCheckLayersSortedTime (w L : ℕ) : ℕ := 2 + 6 * 4 + diagCheckLayersSortedBodyTime w L
def DiagCheckLayersSortedPre (cfg : MiniCfg) (m0 args : List ℕ) : Prop :=
  ∃ prmPtr j n db hdr w R A u i L nl rw U simEnd,
    args = [prmPtr, j, w, L] ∧ j < u ∧ DiagPrmOk cfg m0 prmPtr n db hdr w R A u i L nl rw U simEnd
def DiagCheckLayersSortedPost (cfg : MiniCfg) (dataBits : ℕ →
  Bool) (m0 args res : List ℕ) : Prop :=
  ∃ prmPtr j w L, args = [prmPtr, j, w, L] ∧ ∀ n db hdr R A u i nl rw U simEnd,
    DiagPrmOk cfg m0 prmPtr n db hdr w R A u i L nl rw U simEnd → j < u →
    res = [if diagLayersSortedBool dataBits n db hdr w R u i L nl rw j then 1 else 0]
def diagCLSSw (dataBits : ℕ → Bool) (n db hdr w L rw j sl off : ℕ) : ℕ :=
  readBigEndian w (fun t => if t < n then dataBits (db + t) else false)
    (hdr + ((j * (4 * L) + sl) * rw + off) * w)
def diagCLSRcv (dataBits : ℕ → Bool) (n db hdr w L rw j mask off : ℕ) : ℕ :=
  match diagMaskSlot L mask with
  | none => 0 | some m =>
    if off < rw then diagCLSSw dataBits n db hdr w L rw j (3 + 2 * m.val) off else 0
private def diagCLSLayerPred (dataBits : ℕ → Bool) (n db hdr w L rw j r lIdx : ℕ) : Prop :=
  let (spanBit, strideBit) := (bitonicSchedule L).getD lIdx (0, 0); let mask := 2 ^ strideBit
  ∃ m pSelf pMate pOut, diagMaskSlot L mask = some m ∧
    decodeProbeTuple (diagCLSSw dataBits n db hdr w L rw j 0) (25 + 5 * lIdx) = some pSelf ∧
    decodeProbeTuple (diagCLSRcv dataBits n db hdr w L rw j mask) (25 + 5 * lIdx) = some pMate ∧
    decodeProbeTuple (diagCLSSw dataBits n db hdr w L rw j 0) (25 + 5 * (lIdx + 1)) = some pOut ∧
    pOut = probeCompareExchange w spanBit strideBit r pSelf pMate
private theorem diagCLS_sq_le_bitonic (L : ℕ) : L * L ≤ 2 * Compression.bitonicLayerCount L := by
  dsimp only [Compression.bitonicLayerCount]; induction L with | zero => decide | succ k ih =>
  have hdiv : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
    rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
  rw [hdiv]; nlinarith
private theorem diagCLS_sets_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (pairs : List (Fin 24 × MiniExpr 24)) (env env' : Fin 24 → ℕ) (Δ ΔOut maxT : ℕ)
    (hSafe : ∀ s, MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s →
      dgSetsSafe cfg witBits fp s.mem env pairs ∧
        s0.mem.length + Δ + dgSetsMem pairs + 14 ≤ cfg.maxMem)
    (hEq : ∀ m, dgSetsEval cfg witBits m env pairs = env') (hΔ : Δ + dgSetsMem pairs ≤ ΔOut)
    (hT : dgSetsTime pairs ≤ maxT) : Mk lib cfg dataBits witBits (dgSets pairs)
      (fun s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s)
      (fun s => MF cfg dataBits witBits Mut fp 24 s0 env' vs cs ΔOut s)
      maxT := by
  intro c' he' o' ms' b' rm' hc' hr' hl' hp' hmf hct'; obtain ⟨hs, hm⟩ := hSafe ms' hmf
  exact miniStateOk_mono (fun _ h => h)
    (fun s ⟨hf', _⟩ => by rw [hEq ms'.mem] at hf'; exact mutFrameInv_mono_delta hΔ hf') hT
    (dgSets_ok (Extra := fun _ => True) pairs (fun _ _ h _ => h) hs hm) he' hc' hr' hl' hp'
    ⟨hmf, trivial, le_rfl, fun _ _ _ _ => rfl⟩ hct'
private theorem diagCLS_arrProbe_ok {cfg : MiniCfg} {mem : List ℕ} {ptr cnt : ℕ} {f : ℕ → ℕ}
    {p : ProbeTuple} (h5 : 5 ≤ cnt) (ha : ArrOk cfg mem ptr ((List.range cnt).map f))
    (hd : decodeProbeTuple f 0 = some p) : ProbeMemOk cfg mem ptr p ∧
      (5 < cnt → mem.getD (ptr + 5) 0 = f 5 ∧ ptr + 5 < mem.length ∧ ptr + 5 < 2 ^ cfg.W) := by
  have hl : ((List.range cnt).map f).length = cnt := by simp
  refine ⟨⟨by have := ha.1; rw [hl] at this; omega, fun t ht => (ha.2.2 t (by rw [hl]; omega)).1,
    by rw [decodeProbeTuple_congr (o1 := 0) (o2 := 0) fun o ho => by
         have hg := (ha.2.2 o (by rw [hl]; omega)).2.1
         rw [Nat.zero_add, hg, List.getElem_map, List.getElem_range]]; exact hd⟩,
    fun h5l => ⟨?_, by have := ha.1; rw [hl] at this; omega,
      by have := ha.2.1; rw [hl] at this; omega⟩⟩
  have hg := (ha.2.2 5 (by rw [hl]; omega)).2.1
  rw [hg, List.getElem_map, List.getElem_range]
private theorem diagCLS_allocStep_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp n db hdr w L rw j offReadBEData offAlloc : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg dataBits witBits
      (fun _ a => DiagAllocSlotPre cfg a) (fun m0 a m1 res =>
        DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0)))
    (hAllocPre : ∀ sl sO cnt, sl < 4 * L → sO + cnt ≤ rw →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, sO, cnt])
    {α : Type} {P Q : MiniState → Prop} (dst : Fin 24) (slE offE : MiniExpr 24)
    (cnt slVal offVal Δ Δ1 maxT : ℕ) (env0 : α → Fin 24 → ℕ)
    (hAM : argsMemCost ([.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1, slE, offE,
      .const cnt] : List (MiniExpr 24)) + diagAllocSlotMem w cnt + 20 ≤ Δ1 - Δ)
    (hΔ : Δ ≤ Δ1) (hΔM : s0.mem.length + Δ1 ≤ cfg.maxMem)
    (hAT : argsTimeCost ([.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1, slE, offE,
      .const cnt] : List (MiniExpr 24)) + diagAllocSlotTime w cnt + 7 ≤ maxT)
    (hsl : slVal < 4 * L) (hc : offVal + cnt ≤ rw) (hPre : ∀ s, P s → ∃ x : α,
      MF cfg dataBits witBits Mut fp 24 s0 (env0 x) vs cs Δ s ∧
      evalArgs cfg witBits s.mem (env0 x) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
        .var 1, slE, offE, .const cnt] = [n, db, hdr, w, L, rw, j, slVal, offVal, cnt] ∧
      argsSafe cfg witBits s.mem (env0 x) [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
        .var 1, slE, offE, .const cnt] ∧ (∀ s' ptr, MF cfg dataBits witBits Mut fp 24 s0
          (Function.update (env0 x) dst ptr) vs cs Δ1 s' →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → s0.mem.length ≤ ptr →
        ArrOk cfg s'.mem ptr ((List.range cnt).map (fun o =>
          diagCLSSw dataBits n db hdr w L rw j slVal (offVal + o))) → Q s')) :
    Mk lib cfg dataBits witBits
      (dgCall offAlloc dst [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
      .var 1, slE, offE, .const cnt]) P Q maxT :=
  dgCallAllocSlot_ok (maxExtra := diagAllocSlotMem w cnt) (maxTime := diagAllocSlotTime w cnt)
    (Δ := Δ) (maxΔ := Δ1 - Δ) hAlloc hAM hAT (fun s hp => by
      obtain ⟨x, hmf, hargs, has, hq⟩ := hPre s hp; have := hmf.2.2
      refine ⟨env0 x, hmf, has, by rw [hargs]; exact hAllocPre slVal offVal cnt hsl hc,
        by rw [hargs]; exact le_rfl, by rw [hargs]; exact le_rfl,
        by rw [hargs]
           change s.mem.length + argsMemCost _ + diagAllocSlotMem w cnt + 20 ≤ cfg.maxMem
           omega,
        fun s' ptr hf' hfr ⟨_, _, _, _, _, _, _, _, _, _, ptr', hEqA, hRes, hlp, harr⟩ => ?_⟩
      rw [hargs] at hEqA; cases hEqA; cases hRes; rw [show Δ + (Δ1 - Δ) = Δ1 by omega] at hf'
      exact hq s' ptr hf' hfr (le_trans hmf.2.1.1 hlp) harr)
private theorem diagCLS_decProbeSet_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp offDecP : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hDecP : MiniSubSpec diagDecodeProbeCode lib offDecP cfg dataBits witBits
      (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
      (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime))
    {α : Type} {P Q : MiniState → Prop} (pReg dReg : Fin 24) (lenF : ℕ) (f : ℕ → ℕ) (Δ : ℕ)
    (env0 env1 : α → Fin 24 → ℕ) (ext : α → MiniState → Prop) (hd15 : dReg ≠ 15) (hlenF : 5 ≤ lenF)
    (hΔM : s0.mem.length + (Δ + diagDecodeProbeMem + 62) ≤ cfg.maxMem)
    (hExtFr : ∀ s s' x, ext x s → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → ext x s')
    (hPre : ∀ s, P s → ∃ x : α, ext x s ∧ MutFrameInv cfg Mut (fun _ => False) dataBits witBits
        fp 24 s0 (env0 x) vs cs Δ s ∧
      ArrOk cfg s.mem (env0 x pReg) ((List.range lenF).map f) ∧ env0 x 15 < 2)
    (hUpd : ∀ x, Function.update (Function.update (env0 x) dReg
        (if (decodeProbeTuple f 0).isSome then 1 else 0)) 15
        (if env0 x 15 = 1 ∧ (decodeProbeTuple f 0).isSome then 1 else 0) = env1 x)
    (hPost : ∀ s' x, ext x s' → MF cfg dataBits witBits Mut fp 24 s0
        (env1 x) vs cs (Δ + diagDecodeProbeMem + 58) s' → Q s') :
    Mk lib cfg dataBits witBits
      (seqMini (dgCall offDecP dReg [.var pReg])
        (dgSet 15 (.bin .mul (.var 15) (.var dReg)))) P Q
      (diagDecodeProbeTime + 31) := by
  let d := if (decodeProbeTuple f 0).isSome then 1 else 0; let Δ1 := Δ + diagDecodeProbeMem + 30
  let Mf := fun env Δ' s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ' s
  have hC : MiniStateOk lib (dgCall offDecP dReg [.var pReg]) cfg dataBits witBits P
      (fun s => ∃ x : α, ext x s ∧ Mf (Function.update (env0 x) dReg d) Δ1 s ∧ env0 x 15 < 2)
      (diagDecodeProbeTime + 15) :=
    dgCallDecodeProbe_ok (fp := fp) (K := 24) (s0 := s0) (Δ := Δ)
      (maxΔ := diagDecodeProbeMem + 30) (maxT := diagDecodeProbeTime + 15) hDecP
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
    (fun s hp => by
      obtain ⟨x, hext, hmf, ha, h15⟩ := hPre s hp; have := hmf.2.2
      have hp5 : env0 x pReg + 5 ≤ s.mem.length := by
        have := ha.1; simp only [List.length_map, List.length_range] at this; omega
      refine ⟨env0 x, hmf, ⟨trivial, trivial⟩, ⟨env0 x pReg, rfl, hp5, fun t ht =>
          (ha.2.2 t (by simp only [List.length_map, List.length_range]; omega)).1⟩,
        by dsimp only [argsMemCost, MiniExpr.memCost]; omega, fun s' _ hf' hfr ⟨_, hEqA,
          hRes⟩ => ?_⟩
      cases hEqA; simp only [List.cons.injEq, and_true] at hRes
      have hcg : decodeProbeTuple (fun o => s.mem.getD (env0 x pReg + o) 0) 0 =
          decodeProbeTuple f 0 := decodeProbeTuple_congr fun o ho => by
        have hg := (ha.2.2 o (by simp only [List.length_map, List.length_range]; omega)).2.1
        rw [Nat.zero_add, hg, List.getElem_map, List.getElem_range]
      have hRes' : _ = if (decodeProbeTuple (fun o => s.mem.getD (env0 x pReg + o) 0) 0).isSome
          then 1 else 0 := hRes
      rw [hcg] at hRes'; subst hRes'
      exact ⟨x, hExtFr s s' x hext hfr, mutFrameInv_mono_delta (by dsimp only [Δ1]; omega) hf',
        h15⟩)
  have hM : MiniStateOk lib (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var dReg))) cfg dataBits
      witBits (fun s => ∃ x : α, ext x s ∧ Mf (Function.update (env0 x) dReg d) Δ1 s ∧
        env0 x 15 < 2) Q 16 :=
    dgSet_ok (Δ := Δ1) (Δ' := 28) (maxT := 16)
      (by dsimp only [MiniExpr.memCost]; omega) (by dsimp only [MiniExpr.timeCost]; omega)
      (fun s ⟨x, hext, hmf, h15⟩ => by
      have hd2 : d ≤ 1 := by dsimp only [d]; split_ifs <;> decide
      have hmb : env0 x 15 * d ≤ 1 := Nat.mul_le_mul (Nat.le_of_lt_succ h15) hd2
      have hsf : (MiniExpr.bin .mul (.var 15) (.var dReg)).safe cfg witBits s.mem
          (Function.update (env0 x) dReg d) := ⟨oMl, trivial, trivial, by
        change Function.update (env0 x) dReg d 15 * Function.update (env0 x) dReg d dReg < 2 ^
          cfg.W
        rw [Function.update_of_ne (Ne.symm hd15), Function.update_self]
        exact cW_le1 hmb⟩
      have := hmf.2.2
      refine ⟨_, hmf, hsf, by dsimp only [Δ1, MiniExpr.memCost]; omega, fun s' hf' hfr => ?_⟩
      have hev : (MiniExpr.bin .mul (.var 15) (.var dReg)).eval cfg witBits s.mem
          (Function.update (env0 x) dReg d) =
          if env0 x 15 = 1 ∧ (decodeProbeTuple f 0).isSome then 1 else 0 := by
        dsimp only [MiniExpr.eval, miniBinEval]; rw [Function.update_of_ne (Ne.symm hd15),
          Function.update_self]
        rcases (by omega : env0 x 15 = 0 ∨ env0 x 15 = 1) with h | h <;>
          cases hso : (decodeProbeTuple f 0).isSome <;> simp [d, h, hso]
      rw [hev, hUpd x] at hf'
      exact hPost s' x (hExtFr s s' x hext hfr) (mutFrameInv_mono_delta (by dsimp only [Δ1]; omega)
        hf'))
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by omega : (diagDecodeProbeTime + 15) + 16 ≤ diagDecodeProbeTime + 31)
    (miniStateOk_seq hC hM)
private theorem diagCLS_sortedStep_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool}
    {fp offSorted offKeyCmp prmPtr j n db hdr w R A u i L nl rw simEnd okCur r x23 : ℕ}
    {s0 : MiniState} {vs cs : List ℕ}
    (hSorted : MiniSubSpec (diagSortedMemStepOkCode offKeyCmp) lib offSorted cfg dataBits
      witBits (fun m0 a => DiagSortedMemStepPre cfg m0 a)
      (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
      (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime))
    (hw1 : 1 ≤ w) (hwPowW : 2 ^ w < 2 ^ cfg.W) (hok2 : okCur < 2) (isSecond : Bool)
    (pPrevReg : Fin 24) (pPrevValE : MiniExpr 24) (pP pF : ℕ) (fP fF : ℕ → ℕ)
    (pPrev pFin : ProbeTuple) (hfF5W : fF 5 < 2 ^ cfg.W) (hfP5W : fP 5 < 2 ^ cfg.W)
    (hdF : decodeProbeTuple fF 0 = some pFin) (hdP : decodeProbeTuple fP 0 = some pPrev)
    (Δ0 ΔOut : ℕ) (hMem : s0.mem.length + Δ0 + diagSortedMemStepMem + 114 ≤ cfg.maxMem)
    (hΔ : Δ0 + diagSortedMemStepMem + 108 ≤ ΔOut)
    (hPvM : pPrevValE.memCost ≤ 14) (hPvT : pPrevValE.timeCost ≤ 7)
    (hPvE : ∀ (s : MiniState) x17 x19 x22,
      (isSecond = true → x22 = pP ∧ ArrOk cfg s.mem pP ((List.range 6).map fP)) →
      let env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd r okCur L x17 nl x19
        pF 1 x22 x23
      pPrevValE.safe cfg witBits s.mem env ∧
      pPrevValE.eval cfg witBits s.mem env = (if isSecond then fP 5 else 0) ∧
      env pPrevReg = (if isSecond then pP else pF)) :
    let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
    let pPUse := if isSecond then pPrev else pFin; let pvUse := if isSecond then fP 5 else 0
    let srtVal := if sortedMemStepOk w isSecond pPUse pvUse pFin (fF 5) then 1 else 0
    let resV := if okCur = 1 ∧ srtVal = 1 then 1 else 0
    Mk lib cfg dataBits witBits
      (dgSeqs [dgCall offSorted (23 : Fin 24) [.var 5, .const (if isSecond then 1 else 0),
          .var pPrevReg, pPrevValE, .var 20, .load (.bin .add (.var 20) (.const 5))],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])
      (fun s => ∃ x17 x19 x22, ArrOk cfg s.mem pF ((List.range 6).map fF) ∧
        (isSecond = true → x22 = pP ∧ ArrOk cfg s.mem pP ((List.range 6).map fP)) ∧
        MF cfg dataBits witBits Mut fp 24 s0 (Env r okCur L x17 nl x19 pF 1 x22 x23) vs cs Δ0 s)
      (fun s => ∃ x17 x19 x22, MF cfg dataBits witBits Mut fp 24 s0
        (Env r resV L x17 nl x19 pF 1 x22 srtVal) vs cs ΔOut s)
      (diagSortedMemStepTime + 55) := by
  intro Env pPUse pvUse srtVal resV; let ΔSrt := Δ0 + diagSortedMemStepMem + 80
  let Mf := fun env Δ' s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ' s
  let argEs : List (MiniExpr 24) := [.var 5, .const (if isSecond then 1 else 0), .var pPrevReg,
    pPrevValE, .var 20, .load (.bin .add (.var 20) (.const 5))]
  have hSrt : Mk lib cfg dataBits witBits (dgCall offSorted (23 : Fin 24) argEs)
      (fun s => ∃ x17 x19 x22, ArrOk cfg s.mem pF ((List.range 6).map fF) ∧
        (isSecond = true → x22 = pP ∧ ArrOk cfg s.mem pP ((List.range 6).map fP)) ∧
        Mf (Env r okCur L x17 nl x19 pF 1 x22 x23) Δ0 s)
      (fun s => ∃ x17 x19 x22, Mf (Env r okCur L x17 nl x19 pF 1 x22 srtVal) ΔSrt s)
      (diagSortedMemStepTime + 35) :=
    dgCallSortedMemStep_ok hSorted (Δ := Δ0) (maxΔ := diagSortedMemStepMem + 80)
      (maxT := diagSortedMemStepTime + 35)
      (by dsimp only [argEs, argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argEs, argsTimeCost, MiniExpr.timeCost]; omega)
    (fun s ⟨x17, x19, x22, haF, haPH, hmf⟩ => by
      obtain ⟨hpmF, hgtF⟩ := diagCLS_arrProbe_ok (by decide) haF hdF
      obtain ⟨hgF5', hlenF5, hwF5⟩ := hgtF (by decide)
      obtain ⟨hPvSf, hPvEv, hRegP⟩ := hPvE s x17 x19 x22 haPH
      have hpmP : ProbeMemOk cfg s.mem (if isSecond then pP else pF) pPUse := by
        cases isSecond
        · exact hpmF
        · exact (diagCLS_arrProbe_ok (by decide) (haPH rfl).2 hdP).1
      have hargs : evalArgs cfg witBits s.mem (Env r okCur L x17 nl x19 pF 1 x22 x23) argEs =
          [w, (if isSecond then 1 else 0), (if isSecond then pP else pF), pvUse, pF, fF 5] := by
        dsimp only [argEs, evalArgs, List.map, MiniExpr.eval, miniBinEval]
        rw [show Env r okCur L x17 nl x19 pF 1 x22 x23 pPrevReg = if isSecond then pP else pF
          from hRegP,
          show MiniExpr.eval cfg witBits s.mem (Env r okCur L x17 nl x19 pF 1 x22 x23) pPrevValE =
            if isSecond then fP 5 else 0 from hPvEv]
        change [w, if isSecond then 1 else 0, if isSecond then pP else pF, pvUse, pF,
          s.mem.getD (pF + 5) 0] = _
        rw [hgF5']
      have hAm : argsMemCost argEs ≤ 60 := by
        dsimp only [argEs, argsMemCost,
        MiniExpr.memCost]; omega
      have has : argsSafe cfg witBits s.mem (Env r okCur L x17 nl x19 pF 1 x22 x23) argEs :=
        ⟨trivial, by cases isSecond <;> [exact cW0; exact cW1], trivial, hPvSf, trivial,
          ⟨⟨oAd, trivial, cW (by decide), hwF5⟩, hlenF5, (haF.2.2 5 (by simp)).1⟩, trivial⟩
      have hpvW : pvUse < 2 ^ cfg.W := by cases isSecond <;> [exact cW0; exact hfP5W]
      have hwLtW : w < cfg.W := (Nat.pow_lt_pow_iff_right (by decide)).mp hwPowW
      have := hmf.2.2
      refine ⟨_, hmf, has, ⟨w, if isSecond then 1 else 0, if isSecond then pP else pF, pvUse, pF,
          fF 5, pPUse, pFin, hargs, hw1, hwLtW, by cases isSecond <;> decide, hpvW, hfF5W, hpmP,
          hpmF⟩, by omega, fun s' rv hf' _ ⟨_, _, _, _, _, _, hEqA, _, hfn⟩ => ?_⟩
      rw [hargs] at hEqA; cases hEqA; have hRes := hfn pPUse pFin hpmP hpmF
      have hEqB : ((if isSecond then 1 else 0) == 1) = isSecond := by cases isSecond <;> decide
      rw [hEqB] at hRes; simp only [List.cons.injEq, and_true] at hRes; subst hRes
      have heq : Function.update (Env r okCur L x17 nl x19 pF 1 x22 x23) 23 srtVal =
          Env r okCur L x17 nl x19 pF 1 x22 srtVal := by funext x; fin_cases x <;> rfl
      rw [heq] at hf'; exact ⟨x17, x19, x22, hf'⟩)
  have hM : Mk lib cfg dataBits witBits (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)))
      (fun s => ∃ x17 x19 x22, Mf (Env r okCur L x17 nl x19 pF 1 x22 srtVal) ΔSrt s)
      (fun s => ∃ x17 x19 x22, Mf (Env r resV L x17 nl x19 pF 1 x22 srtVal) ΔOut s) 16 :=
    dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) (i := 15)
    (e := .bin .mul (.var 15) (.var 23)) (Δ := ΔSrt) (Δ' := 28) (maxT := 16) (by decide)
    (by decide) (fun s ⟨x17, x19, x22, hmf⟩ => by
      have hsf : (MiniExpr.bin .mul (.var 15) (.var 23)).safe cfg witBits s.mem
          (Env r okCur L x17 nl x19 pF 1 x22 srtVal) :=
        ⟨oMl, trivial, trivial, by
          change okCur * srtVal < 2 ^ cfg.W
          rcases (by omega : okCur = 0 ∨ okCur = 1) with h | h <;> dsimp only [srtVal] <;>
            [rw [h]; rw [h]] <;> split_ifs <;> exact cW (by decide)⟩
      have := hmf.2.2
      refine ⟨_, hmf, hsf, by dsimp only [ΔSrt, MiniExpr.memCost]; omega, fun s' hf' _ => ?_⟩
      have hMul : okCur * srtVal = resV := by
        rcases (by omega : okCur = 0 ∨ okCur = 1) with h | h <;>
          dsimp only [resV, srtVal] <;> rw [h] <;>
          by_cases hs : sortedMemStepOk w isSecond pPUse pvUse pFin (fF 5) <;> simp [hs]
      have heq : Function.update (Env r okCur L x17 nl x19 pF 1 x22 srtVal) 15
          ((MiniExpr.bin .mul (.var 15) (.var 23) : MiniExpr 24).eval cfg witBits s.mem
            (Env r okCur L x17 nl x19 pF 1 x22 srtVal)) =
          Env r resV L x17 nl x19 pF 1 x22 srtVal :=
            by funext x; fin_cases x <;> first | exact hMul | rfl
      rw [heq] at hf'; exact ⟨x17, x19, x22,
        mutFrameInv_mono_delta (by dsimp only [ΔSrt]; omega) hf'⟩)
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by omega : (diagSortedMemStepTime + 35) + 16 ≤ diagSortedMemStepTime + 55)
    (miniStateOk_seq hSrt hM)
private structure DiagCLSCtx (lib : List MiniInstr) (cfg : MiniCfg) (Mut : ℕ → Prop)
    (dataBits witBits : ℕ → Bool) where
  offReadBEData : ℕ
  offMask : ℕ
  offDecP : ℕ
  offKeyCmp : ℕ
  offProbeCE : ℕ
  offSorted : ℕ
  offAlloc : ℕ
  prmPtr : ℕ
  j : ℕ
  n : ℕ
  db : ℕ
  hdr : ℕ
  w : ℕ
  R : ℕ
  A : ℕ
  u : ℕ
  i : ℕ
  L : ℕ
  nl : ℕ
  rw : ℕ
  simEnd : ℕ
  r : ℕ
  fp : ℕ
  s0 : MiniState
  vs : List ℕ
  cs : List ℕ
  hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
    (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
    (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0))
  hDecP : MiniSubSpec diagDecodeProbeCode lib offDecP cfg dataBits witBits
    (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
    (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime)
  hProbeCE : MiniSubSpec (diagProbeCompareExchangeCode offKeyCmp) lib offProbeCE cfg
    dataBits witBits (fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
    (fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
    (fun _ => diagProbeCompareExchangeMem) (fun _ => diagProbeCompareExchangeTime)
  hSorted : MiniSubSpec (diagSortedMemStepOkCode offKeyCmp) lib offSorted cfg dataBits
    witBits (fun m0 a => DiagSortedMemStepPre cfg m0 a)
    (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
    (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime)
  hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg dataBits witBits
    (fun _ a => DiagAllocSlotPre cfg a) (fun m0 a m1 res =>
      DiagAllocSlotPost cfg dataBits m0 a m1 res)
    (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
    (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))
  hAllocPre : ∀ sl sO cnt, sl < 4 * L → sO + cnt ≤ rw →
    DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, sO, cnt]
  hfpMin : cfg.minAddr ≤ fp
  hfpK : fp + 24 ≤ s0.mem.length
  hw1 : 1 ≤ w
  hwPowW : 2 ^ w < 2 ^ cfg.W
  hL1 : 1 ≤ L
  hLW : L + 2 < cfg.W
  h4LW : 4 * L < 2 ^ cfg.W
  hrwW : rw < 2 ^ cfg.W
  hRuW : R * u < 2 ^ w
open Classical in
private theorem diagCLS_decCore_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} (C : DiagCLSCtx lib cfg Mut dataBits witBits)
    {span step lIdx okCur okNext mSlot ΔA3 ΔS3 : ℕ} (PPrev : Prop) [Decidable PPrev]
    (fSelf fMate fOut : ℕ → ℕ)
    (hrLt : C.r < C.R * C.u) (hsp : span < C.L) (hst : step < span + 1)
    (hLW : C.L + 2 < cfg.W)
    (hokCur : okCur = if PPrev then 1 else 0)
    (hokNext : okNext = if PPrev ∧
      diagCLSLayerPred dataBits C.n C.db C.hdr C.w C.L C.rw C.j C.r lIdx then 1 else 0)
    (hS3Max : C.s0.mem.length + ΔS3 + 58 ≤ cfg.maxMem)
    (hΔA3 : ΔA3 + 3 * diagDecodeProbeMem + diagProbeCompareExchangeMem + 340 ≤ ΔS3)
    (hLP : diagCLSLayerPred dataBits C.n C.db C.hdr C.w C.L C.rw C.j C.r lIdx ↔
      ∃ pS pM pO, decodeProbeTuple fSelf 0 = some pS ∧ decodeProbeTuple fMate 0 = some pM ∧
        decodeProbeTuple fOut 0 = some pO ∧
        pO = probeCompareExchange C.w span (span - step) C.r pS pM) :
    let Env := diagUnpackEnv C.prmPtr C.j C.n C.db C.hdr C.w C.R C.A C.u C.i C.L C.nl C.rw C.simEnd
    let EI := Env C.r okCur span step lIdx (span + 1)
    let EN := Env C.r okNext span step lIdx (span + 1)
    let CoreArr (pS pM pO : ℕ) (s : MiniState) : Prop :=
      ArrOk cfg s.mem pS ((List.range 5).map fSelf) ∧
      ArrOk cfg s.mem pM ((List.range 5).map fMate) ∧
      ArrOk cfg s.mem pO ((List.range 5).map fOut) ∧
      C.s0.mem.length ≤ pS ∧ C.s0.mem.length ≤ pM ∧ C.s0.mem.length ≤ pO
    let b0 : List MiniInstr := dgSeqs [dgCall (K := 24) C.offProbeCE 23
        [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22],
      dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))]
    let b1 : List MiniInstr := dgSeqs [dgCall (K := 24) C.offDecP 23 [.var 22],
      dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b0]
    let b2 : List MiniInstr := dgSeqs [dgCall (K := 24) C.offDecP 23 [.var 21],
      dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b1]
    Mk lib cfg dataBits witBits (dgSeqs [dgCall (K := 24) C.offDecP 23 [.var 20],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b2])
      (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧
        MF cfg dataBits witBits Mut C.fp 24 C.s0 (EI pS pM pO mSlot) C.vs C.cs ΔA3 s)
      (fun s => ∃ x20 x21 x22 x23,
        MF cfg dataBits witBits Mut C.fp 24 C.s0 (EN x20 x21 x22 x23) C.vs C.cs ΔS3 s)
      ((2 * diagDecodeProbeTime + diagProbeCompareExchangeTime + 132) +
        diagDecodeProbeTime + 38) := by
  intro Env EI EN CoreArr _ _ _
  rcases C with ⟨_, _, offDecP, _, offProbeCE, _, _, prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl,
    rw, simEnd, r, fp, s0, vs, cs, _, hDecP, hProbeCE, _, _, _, _, hfpK, hw1, hwPowW, _, _, _, _,
    hRuW⟩
  dsimp only [Env, EI, EN, CoreArr] at *
  let layerPred := diagCLSLayerPred dataBits n db hdr w L rw j r
  let strideBit := span - step
  change layerPred lIdx ↔ ∃ pS pM pO, decodeProbeTuple fSelf 0 = some pS ∧
    decodeProbeTuple fMate 0 = some pM ∧ decodeProbeTuple fOut 0 = some pO ∧
    pO = probeCompareExchange w span strideBit r pS pM at hLP
  let dpm := diagDecodeProbeMem; let dpt := diagDecodeProbeTime
  let cem := diagProbeCompareExchangeMem; let cet := diagProbeCompareExchangeTime
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  let Mk := Mk lib cfg dataBits witBits
  let PostCore (s : MiniState) : Prop := ∃ x20 x21 x22 x23, Mf (EN x20 x21 x22 x23) ΔS3 s
  have hFr24 : ∀ {s s' : MiniState}, MemFrame cfg.M (fun _ => False) s s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' :=
    fun hfr => ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
  have hCoreArrFr : ∀ pS pM pO s s', CoreArr pS pM pO s →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → CoreArr pS pM pO s' :=
    fun _ _ _ _ _ ⟨h1, h2, h3, p1, p2, p3⟩ hfr =>
      ⟨arrOk_frame_above hfpK p1 hfr h1, arrOk_frame_above hfpK p2 hfr h2,
        arrOk_frame_above hfpK p3 hfr h3, p1, p2, p3⟩
  let dBit (f : ℕ → ℕ) := if (decodeProbeTuple f 0).isSome then 1 else 0
  let okBit (f : ℕ → ℕ) := if okCur = 1 ∧ (decodeProbeTuple f 0).isSome then 1 else 0
  have hDecG : ∀ (pReg : Fin 24) (f : ℕ → ℕ) (body : List MiniInstr) (Δ x23 bTime : ℕ),
      pReg ≠ 15 → pReg ≠ 23 → s0.mem.length + (Δ + dpm + 58) ≤ cfg.maxMem → Δ + dpm + 70 ≤ ΔS3 →
      (∀ s pS pM pO,
        CoreArr pS pM pO s → ArrOk cfg s.mem (EI pS pM pO x23 pReg) ((List.range 5).map f)) →
      (decodeProbeTuple f 0 = none → ¬ layerPred lIdx) →
      (∀ p, decodeProbeTuple f 0 = some p → Mk body (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧
        Mf (EI pS pM pO 1) (Δ + dpm + 66) s) PostCore bTime) →
      Mk (dgSeqs [dgCall offDecP 23 [.var pReg],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
        dgGuardNz (K := 24) (.var 23) body]) (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧
        Mf (EI pS pM pO x23) Δ s) PostCore (bTime + dpt + 38) := by
    intro pReg f body Δ x23 bTime hp15 hp23 _hΔM hΔS hArr hFail hBody; let Δ' := Δ + dpm + 58
    have hDS : Mk (seqMini (dgCall offDecP 23 [.var pReg])
          (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))))
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧ Mf (EI pS pM pO x23) Δ s)
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧
          Mf (Env r (okBit f) span step lIdx (span + 1) pS pM pO (dBit f)) Δ' s)
        (dpt + 31) :=
      diagCLS_decProbeSet_ok hDecP (α := ℕ × ℕ × ℕ) pReg 23 5 f Δ
      (fun (pS, pM, pO) => EI pS pM pO x23)
      (fun (pS, pM, pO) => Env r (okBit f) span step lIdx (span + 1) pS pM pO (dBit f))
      (fun (pS, pM, pO) s => CoreArr pS pM pO s) (by decide) (by decide)
      (by omega)
      (fun s s' (pS, pM, pO) hca hfr => hCoreArrFr pS pM pO s s' hca hfr)
      (fun s ⟨pS, pM, pO, hca, hmf⟩ => ⟨(pS, pM, pO), hca, hmf, hArr s pS pM pO hca,
        by change okCur < 2; rw [hokCur]; split_ifs <;> decide⟩)
      (fun (pS, pM, pO) => by
        funext x
        by_cases h15 : x = 15
        · subst h15; simp only [Function.update_self, EI, Env, diagUnpackEnv, okBit]
          exact ite_congr_dec Iff.rfl
        · by_cases h23 : x = 23
          · subst h23
            simp only [Function.update_of_ne (by decide : (23 : Fin 24) ≠ 15),
              Function.update_self, EI, Env, diagUnpackEnv, dBit]
          · rw [Function.update_of_ne h15, Function.update_of_ne h23]
            fin_cases x <;> first | exact absurd rfl h15 | exact absurd rfl h23 | rfl)
      (fun _ (pS, pM, pO) hca hf' => ⟨pS, pM, pO, hca, hf'⟩)
    have hG : Mk (dgGuardNz (K := 24) (.var 23) body)
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧
          Mf (Env r (okBit f) span step lIdx (span + 1) pS pM pO (dBit f)) Δ' s)
        PostCore (bTime + 7) :=
      dgGuardNz_ok (condE := .var 23) (body := body)
      (BodyPre := fun s => (decodeProbeTuple f 0).isSome ∧ ∃ pS pM pO, CoreArr pS pM pO s ∧
        Mf (EI pS pM pO 1) (Δ + dpm + 66) s) (BBody := bTime) (maxT := bTime + 7)
      (by dsimp only [MiniExpr.timeCost]; omega) (fun s ⟨pS, pM, pO, hca, hmf⟩ => by
        have := hmf.2.2
        refine ⟨_, Δ', hmf, trivial,
          by dsimp only [MiniExpr.memCost, Δ'] at *; omega,
          fun s' hf' hfr => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
        · have hz' : dBit f = 0 := hz
          have hdNone : decodeProbeTuple f 0 = none := by
            dsimp only [dBit] at hz'; cases h' : decodeProbeTuple f 0
            · rfl
            · rw [h'] at hz'; simp at hz'
          have hkN : okNext = 0 := by rw [hokNext, if_neg (fun h => hFail hdNone h.2)]
          have hEnvZ : Env r (okBit f) span step lIdx (span + 1) pS pM pO (dBit f) = EN pS pM pO
            0 := by
            funext x; fin_cases x <;> dsimp only <;>
              simp [EN, Env, diagUnpackEnv, okBit, dBit, hdNone, hkN]
          rw [hEnvZ] at hf'; exact ⟨pS, pM, pO, 0,
            mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost, Δ']; omega) hf'⟩
        · have hnz' : dBit f ≠ 0 := hnz
          have hdSo : (decodeProbeTuple f 0).isSome := by
            dsimp only [dBit] at hnz'
            by_cases h : (decodeProbeTuple f 0).isSome
            · exact h
            · simp [h] at hnz'
          have hd1 : dBit f = 1 := by simp [dBit, hdSo]
          have hkEq : okBit f = okCur := by
            by_cases hP : PPrev <;> simp [okBit, hdSo, hokCur, hP]
          refine ⟨hdSo, pS, pM, pO, hCoreArrFr pS pM pO s s' hca (hFr24 hfr), ?_⟩
          rw [hd1, hkEq] at hf'
          exact mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost, Δ']; omega) hf')
      (fun {code'} he' {off' ms' b' rem'} hc' hr' hl' hp' hP' hct' => by
        by_cases hfS : (decodeProbeTuple f 0).isSome
        · rcases Option.isSome_iff_exists.mp hfS with ⟨p, hp⟩
          exact hBody p hp he' hc' hr' hl' hp' hP'.2 hct'
        · exact absurd hP'.1 hfS)
      (by rintro _ ⟨_, _, _, _, hmf⟩
          exact ⟨hmf.1.1.hLen,
            by have := hmf.2.2; linarith only [this, hS3Max]⟩)
      (by rintro p _ ⟨x20, x21, x22, x23, hmf⟩
          exact ⟨x20, x21, x22, x23, mutFrameInv_with_pc p hmf⟩)
    intro code'
    have hSeq : Mk (seqMini (dgCall offDecP 23 [.var pReg])
        (seqMini (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)))
          (dgGuardNz (K := 24) (.var 23) body)))
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧ Mf (EI pS pM pO x23) Δ s)
        PostCore ((dpt + 31) + (bTime + 7)) := by
      have hs : Mk (seqMini (seqMini (dgCall offDecP 23 [.var pReg])
          (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))))
          (dgGuardNz (K := 24) (.var 23) body)) _ _ ((dpt + 31) + (bTime + 7)) :=
        miniStateOk_seq hDS hG
      rwa [dgSeqMini_assoc] at hs
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by omega : (dpt + 31) + (bTime + 7) ≤ bTime + dpt + 38) hSeq
  let ΔD12 := ΔA3 + dpm + 66; let ΔD23 := ΔD12 + dpm + 66; let ΔD34 := ΔD23 + dpm + 66
  let ΔCE := ΔD34 + cem + 86
  have hCE_M4 : ∀ {pS pM pO},
    decodeProbeTuple fSelf 0 = some pS → decodeProbeTuple fMate 0 = some pM →
      decodeProbeTuple fOut 0 = some pO → Mk (dgSeqs [dgCall (K := 24) offProbeCE 23
        [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22],
        dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))])
      (fun s => ∃ pS' pM' pO', CoreArr pS' pM' pO' s ∧ Mf (EI pS' pM' pO' 1) ΔD34 s)
      PostCore (cet + 56) := by
    intro pS pM pO hpS hpM hpO'
    let ceVal := if pO = probeCompareExchange w span strideBit r pS pM then 1 else 0
    let MidP (s : MiniState) : Prop := ∃ pS' pM' pO', Mf (EI pS' pM' pO' ceVal) ΔCE s
    have hCE : Mk (dgCall (K := 24) offProbeCE 23 [.var 5, .var 16,
          .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22])
        (fun s => ∃ pS' pM' pO', CoreArr pS' pM' pO' s ∧ Mf (EI pS' pM' pO' 1) ΔD34 s)
        MidP (cet + 40) :=
      dgCallProbeCE_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) hProbeCE
      (iOut := 23) (argEs := [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14,
        .var 20, .var 21, .var 22]) (Δ := ΔD34) (maxΔ := cem + 86) (maxT := cet + 40)
      (by dsimp only [argsMemCost, MiniExpr.memCost, cem]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost, cet]; omega)
      (P := fun s => ∃ pS' pM' pO', CoreArr pS' pM' pO' s ∧ Mf (EI pS' pM' pO' 1) ΔD34 s)
      (Q := MidP)
      (fun s ⟨pS', pM', pO', ⟨haS, haM, haO', _, _, _⟩, hmf⟩ => by
        have hargs : evalArgs cfg witBits s.mem (EI pS' pM' pO' 1) [.var 5, .var 16,
            .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22] =
            [w, span, strideBit, r, pS', pM', pO'] := rfl
        have hpmS := (diagCLS_arrProbe_ok (le_refl 5) haS hpS).1
        have hpmM := (diagCLS_arrProbe_ok (le_refl 5) haM hpM).1
        have hpmO := (diagCLS_arrProbe_ok (le_refl 5) haO' hpO').1; have := hmf.2.2
        refine ⟨_, hmf, ⟨trivial, trivial, ⟨oSb, trivial, trivial, trivial⟩, trivial, trivial,
          trivial, trivial, trivial⟩,
          ⟨w, span, strideBit, r, pS', pM', pO', pS, pM, pO, hargs, hw1,
            (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hwPowW, by omega,
            by omega, lt_trans hrLt hRuW |>.trans hwPowW, hpmS, hpmM, hpmO⟩,
          by have hAm : argsMemCost ([.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14,
               .var 20, .var 21, .var 22] : List (MiniExpr 24)) = 66 := rfl
             rw [hAm]
             dsimp only [ΔD34, ΔD23, ΔD12] at this ⊢; omega,
          fun _ rv hf' _ ⟨_, _, _, _, _, _, _, hEqA, _, hfn⟩ => ?_⟩
        rw [hargs] at hEqA; cases hEqA; have hRes := hfn pS pM pO hpmS hpmM hpmO
        simp only [List.cons.injEq, and_true] at hRes; subst hRes
        have heq : Function.update (EI pS' pM' pO' 1) 23 ceVal = EI pS' pM' pO' ceVal := by
          funext x; fin_cases x <;> rfl
        rw [heq] at hf'
        exact ⟨pS', pM', pO', mutFrameInv_mono_delta (by dsimp only [ΔCE]; omega) hf'⟩)
    have hM4 : Mk (dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))) MidP PostCore 16 :=
      dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) (i := 15)
      (e := .bin .mul (.var 15) (.var 23)) (Δ := ΔCE) (Δ' := 28) (maxT := 16) (by decide)
      (by decide) (P := MidP) (Q := PostCore) (fun s ⟨pS', pM', pO', hmf⟩ => by
        have hsf : (MiniExpr.bin .mul (.var 15) (.var 23)).safe cfg witBits s.mem
            (EI pS' pM' pO' ceVal) :=
          ⟨oMl, trivial, trivial, by
            change okCur * ceVal < 2 ^ cfg.W
            rw [hokCur]; dsimp only [ceVal]; split_ifs <;> exact cW (by decide)⟩
        have hs := hmf.2.2
        refine ⟨_, hmf, hsf, by
          dsimp only [MiniExpr.memCost, ΔCE, ΔD34, ΔD23, ΔD12] at hs ⊢; omega, fun _ hf' _ => ?_⟩
        have hLPEq : layerPred lIdx ↔ pO = probeCompareExchange w span strideBit r pS pM := by
          rw [hLP]; refine ⟨?_, fun he => ⟨pS, pM, pO, hpS, hpM, hpO', he⟩⟩
          rintro ⟨p1, p2, p3, e1, e2, e3, he⟩
          rw [hpS] at e1; cases e1; rw [hpM] at e2; cases e2; rw [hpO'] at e3; cases e3; exact he
        have hOkN : (if okCur = 1 ∧ ceVal = 1 then 1 else 0) = okNext := by
          dsimp only [layerPred] at hLPEq; rw [hokNext, hLPEq]
          by_cases ha : PPrev <;> by_cases hb : pO = probeCompareExchange w span strideBit r pS
            pM <;> simp [hokCur, ceVal, ha, hb]
        have hMul : okCur * ceVal = okNext := by
          by_cases ha : PPrev <;> by_cases hb : pO = probeCompareExchange w span strideBit r pS
            pM <;> simp [← hOkN, hokCur, ceVal, ha, hb]
        have heq : Function.update (EI pS' pM' pO' ceVal) 15
            ((MiniExpr.bin .mul (.var 15) (.var 23) : MiniExpr 24).eval cfg witBits s.mem
              (EI pS' pM' pO' ceVal)) = EN pS' pM' pO'
              ceVal := by funext x; fin_cases x <;> first | exact hMul | rfl
        rw [heq] at hf'; exact ⟨pS', pM', pO', ceVal,
          mutFrameInv_mono_delta
            (by dsimp only [ΔCE, ΔD34, ΔD23, ΔD12]; omega) hf'⟩)
    dsimp only [dgSeqs]
    intro code'
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (show (cet + 40) + 16 ≤ cet + 56 by omega) (miniStateOk_seq hCE hM4)
  let b0 : List MiniInstr := dgSeqs [dgCall (K := 24) offProbeCE 23
      [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22],
    dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))]
  let b1 : List MiniInstr := dgSeqs [dgCall (K := 24) offDecP 23 [.var 22],
    dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b0]
  let b2 : List MiniInstr := dgSeqs [dgCall (K := 24) offDecP 23 [.var 21],
    dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b1]
  have hCallDG : Mk (dgSeqs [dgCall (K := 24) offDecP 23 [.var 20],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b2])
      (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧ Mf (EI pS pM pO mSlot) ΔA3 s)
      PostCore ((2 * dpt + cet + 132) + dpt + 38) := by
    intro code'
    exact hDecG 20 fSelf b2 ΔA3 mSlot (2 * dpt + cet + 132) (by decide) (by decide)
      (by omega)
      (by omega)
      (fun _ _ _ _ ⟨haS, _⟩ => haS) (fun h => by
        rw [hLP]; rintro ⟨_, _, _, e, _⟩; rw [h] at e; cases e)
      (fun pS hpS => by
        intro c1
        exact hDecG 21 fMate b1 ΔD12 1 (dpt + cet + 94) (by decide) (by decide)
          (by dsimp only [ΔD12]; omega)
          (by dsimp only [ΔD12]; omega)
          (fun _ _ _ _ ⟨_, haM, _⟩ => haM) (fun h => by
            rw [hLP]; rintro ⟨_, _, _, _, e, _⟩; rw [h] at e; cases e)
          (fun pM hpM => by
            intro c2
            exact hDecG 22 fOut b0 ΔD23 1 (cet + 56) (by decide) (by decide)
              (by dsimp only [ΔD23, ΔD12]; omega)
              (by dsimp only [ΔD23, ΔD12]; omega)
              (fun _ _ _ _ ⟨_, _, haO', _⟩ => haO')
              (fun h => by rw [hLP]; rintro ⟨_, _, _, _, _, e, _⟩; rw [h] at e; cases e)
              (fun pO hpO' => hCE_M4 hpS hpM hpO')))
  intro code'; exact hCallDG
open Classical in
private theorem diagCLS_innerStep_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} (C : DiagCLSCtx lib cfg Mut dataBits witBits)
    {span step lIdx okCur okNext ΔS0 ΔOut : ℕ} (PPrev : Prop) [Decidable PPrev]
    (hrLt : C.r < C.R * C.u) (hsp : span < C.L) (hst : step < span + 1)
    (hlIdx5 : 25 + 5 * (lIdx + 1) + 5 ≤ C.rw)
    (hSched : (bitonicSchedule C.L).getD lIdx (0, 0) = (span, span - step))
    (hokCur : okCur = if PPrev then 1 else 0) (hokNext : okNext = if PPrev ∧
      diagCLSLayerPred dataBits C.n C.db C.hdr C.w C.L C.rw C.j C.r lIdx then 1 else 0)
    (hMem : C.s0.mem.length + ΔS0 + diagLayerStepMem C.w C.L ≤ cfg.maxMem)
    (hΔ : ΔS0 + diagLayerStepMem C.w C.L - 18 ≤ ΔOut) :
    let Env := diagUnpackEnv C.prmPtr C.j C.n C.db C.hdr C.w C.R C.A C.u C.i C.L C.nl C.rw C.simEnd
    Mk lib cfg dataBits witBits (diagCLSInnerBody C.offMask C.offDecP C.offProbeCE C.offAlloc)
      (fun s => ∃ x20 x21 x22 x23, MF cfg dataBits witBits Mut C.fp 24 C.s0
        (Env C.r okCur span step lIdx (span + 1) x20 x21 x22 x23) C.vs C.cs ΔS0 s)
      (fun s => ∃ x20 x21 x22 x23, MF cfg dataBits witBits Mut C.fp 24 C.s0
        (Env C.r okNext span (step + 1) (lIdx + 1) (span + 1) x20 x21 x22 x23) C.vs C.cs ΔOut s)
      (diagMaskTime C.L + 3 * diagAllocSlotTime C.w 5 + 3 * diagDecodeProbeTime +
        diagProbeCompareExchangeTime + 450) := by
  intro Env
  rcases C with ⟨offReadBEData, offMask, offDecP, offKeyCmp, offProbeCE, offSorted, offAlloc,
    prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, simEnd, r, fp, s0, vs, cs,
    hMask, hDecP, hProbeCE, hSorted, hAlloc, hAllocPre, hfpMin, hfpK, hw1, hwPowW, hL1,
    hLW, h4LW, hrwW, hRuW⟩
  dsimp only [Env] at *; let sw := diagCLSSw dataBits n db hdr w L rw j
  let rcvVec := diagCLSRcv dataBits n db hdr w L rw j
  let layerPred := diagCLSLayerPred dataBits n db hdr w L rw j r
  let strideBit := span - step; let mask := 2 ^ strideBit; let mSlot := diagMaskSlotCodeVal L mask
  let asm := diagAllocSlotMem w 5; let ast := diagAllocSlotTime w 5
  let dpm := diagDecodeProbeMem; let dpt := diagDecodeProbeTime
  let cem := diagProbeCompareExchangeMem; let cet := diagProbeCompareExchangeTime
  let ΔS1 := ΔS0 + diagMaskMem L + 50; let ΔS2 := ΔS1 + 30
  let ΔS3 := ΔS2 + 3 * asm + 3 * dpm + cem + 670
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  let Mk := Mk lib cfg dataBits witBits
  let EI := Env r okCur span step lIdx (span + 1); let EN := Env r okNext span step lIdx (span + 1)
  have hFr24 : ∀ {s s' : MiniState}, MemFrame cfg.M (fun _ => False) s s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' :=
    fun hfr => ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
  have h2LW : 2 * L < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h4LW
  have hOffBd : (25 + 5 * lIdx) + 5 ≤ rw ∧ (25 + 5 * (lIdx + 1)) + 5 ≤ rw := by omega
  have hMemBd : ΔS3 + 44 ≤ ΔS0 + diagLayerStepMem w L - 18 := by
    dsimp only [ΔS3, ΔS2, ΔS1, asm, dpm, cem, diagLayerStepMem]; omega
  have hS3Max : s0.mem.length + ΔS3 + 58 ≤ cfg.maxMem := by
    have h18 : 18 ≤ ΔS0 + diagLayerStepMem w L := by dsimp only [diagLayerStepMem]; omega
    have h44 : ΔS3 + 44 + 18 ≤ ΔS0 + diagLayerStepMem w L := Nat.add_le_of_le_sub h18 hMemBd
    linarith only [hMem, h44]
  have hMaskC : Mk (dgCall offMask 23 [.var 10,
    .bin .shl (.const 1) (.bin .sub (.var 16) (.var 17))])
      (fun s => ∃ x20 x21 x22 x23, Mf (EI x20 x21 x22 x23) ΔS0 s)
      (fun s => ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS1 s) (diagMaskTime L + 35) :=
    dgCallMaskSlot_ok hMask (maxExtra := diagMaskMem L) (maxTime := diagMaskTime L)
      (maxΔ := diagMaskMem L + 50) (maxT := diagMaskTime L + 35)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega) (fun s ⟨x20, x21, x22, x23,
        hmf⟩ => by
        have hshlW : 1 <<< strideBit < 2 ^ cfg.W := by
          rw [Nat.one_shiftLeft]; exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide)
            (by omega : strideBit < L)) (Nat.pow_le_pow_right (by decide) (by omega : L ≤ cfg.W))
        have has : argsSafe cfg witBits s.mem (EI x20 x21 x22 x23)
            [.var 10, .bin .shl (.const 1) (.bin .sub (.var 16) (.var 17))] := ⟨trivial,
          ⟨oSl, cW (by decide), ⟨oSb, trivial, trivial, trivial⟩,
            Or.inr (by simp only [EI, Env]; exact hshlW)⟩, trivial⟩
        have hargs : evalArgs cfg witBits s.mem (EI x20 x21 x22 x23)
            [.var 10, .bin .shl (.const 1) (.bin .sub (.var 16) (.var 17))] = [L, mask] := by
          change [L, 1 <<< (span - step)] = [L, 2 ^ (span - step)]; rw [Nat.one_shiftLeft]
        have := hmf.2.2
        refine ⟨_, hmf, has, ⟨L, mask, hargs, hL1, hLW⟩, by rw [hargs]; exact le_rfl,
          by rw [hargs]; exact le_rfl,
          by rw [hargs]; change s.mem.length + argsMemCost _ + diagMaskMem L + 20 ≤ cfg.maxMem
             dsimp only [argsMemCost, MiniExpr.memCost, diagLayerStepMem] at *; omega,
          fun _ _ hf' _ ⟨_, _, hEqA, hRes⟩ => ?_⟩
        rw [hargs] at hEqA; cases hEqA; simp only [List.cons.injEq, and_true] at hRes; subst hRes
        have heq : Function.update (EI x20 x21 x22 x23) 23 mSlot = EI x20 x21 x22 mSlot := by
          funext x; fin_cases x <;> rfl
        rw [heq] at hf'; exact ⟨x20, x21, x22, hf'⟩)
  let PostCore (s : MiniState) : Prop := ∃ x20 x21 x22 x23, Mf (EN x20 x21 x22 x23) ΔS3 s
  have hElseZ : Mk (dgSet 15 (.const 0)) (fun s => ¬ mSlot < 2 * L - 1 ∧
      ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s) PostCore 10 :=
    dgSet_ok (K := 24) (Δ := ΔS2) (Δ' := 20) (maxT := 10) (by decide) (by decide)
      (fun _ ⟨hnlt, x20, x21, x22, hmf⟩ => by
      have := hmf.2.2
      refine ⟨_, hmf, cW (by decide),
        by dsimp only [ΔS2, ΔS1, MiniExpr.memCost, diagLayerStepMem] at *; omega, fun _ hf' _ => ?_⟩
      have hdmNone : diagMaskSlot L mask = none := by
        cases hd : diagMaskSlot L mask with
        | none => rfl
        | some _ => exact False.elim (hnlt ((diagMaskSlotCodeVal_lt_iff.1).mpr (by simp [hd])))
      have hF : ¬ layerPred lIdx := by
        dsimp only [layerPred, diagCLSLayerPred]; rw [hSched]
        rintro ⟨m, _, _, _, hm, _⟩; rw [hm] at hdmNone; cases hdmNone
      have hokN : okNext = 0 := by rw [hokNext, if_neg (fun h => hF h.2)]
      have heq : Function.update (EI x20 x21 x22 mSlot) 15 0 = EN x20 x21 x22 mSlot := by
        funext x; fin_cases x <;> simp [Function.update, EI, EN, Env, diagUnpackEnv, hokN]
      dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
      exact ⟨x20, x21, x22, mSlot, mutFrameInv_mono_delta (by dsimp only [ΔS3]; omega) hf'⟩)
  have hCore : Mk (diagCLSInnerCore offDecP offProbeCE offAlloc)
      (fun s => mSlot < 2 * L - 1 ∧ ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s)
      PostCore (3 * ast + 3 * dpt + cet + 320) := by
    by_cases hmsN : ¬ mSlot < 2 * L - 1
    · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
      intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hmsN
    have hms : mSlot < 2 * L - 1 := by omega
    let mFin : Fin (2 * L - 1) := ⟨mSlot, hms⟩
    have hmFin : diagMaskSlot L mask = some mFin := diagMaskSlotCodeVal_lt_iff.2 hms
    let fSelf : ℕ → ℕ := fun o => sw 0 (25 + 5 * lIdx + o)
    let fMate : ℕ → ℕ := fun o => sw (3 + 2 * mSlot) (25 + 5 * lIdx + o)
    let fOut : ℕ → ℕ := fun o => sw 0 (25 + 5 * (lIdx + 1) + o)
    let aSelf := (List.range 5).map fSelf; let aMate := (List.range 5).map fMate
    let aOut := (List.range 5).map fOut; let slM := 3 + 2 * mSlot
    have hslM : slM < 4 * L := by omega
    have hslMW : slM < 2 ^ cfg.W := lt_trans hslM h4LW
    have hMateEq : ∀ o, o < 5 → rcvVec mask (25 + 5 * lIdx + o) = fMate o := fun o ho => by
      dsimp only [rcvVec, diagCLSRcv, fMate, sw]; rw [hmFin]; dsimp only
      rw [if_pos (by omega)]
    have hLP : layerPred lIdx ↔ ∃ pS pM pO, decodeProbeTuple fSelf 0 = some pS ∧
        decodeProbeTuple fMate 0 = some pM ∧ decodeProbeTuple fOut 0 = some pO ∧
        pO = probeCompareExchange w span strideBit r pS pM := by
      dsimp only [layerPred, diagCLSLayerPred]; rw [hSched, show (2 ^ strideBit : ℕ) = mask by rfl,
        hmFin]
      have e1 : decodeProbeTuple (sw 0) (25 + 5 * lIdx) = decodeProbeTuple fSelf 0 :=
        decodeProbeTuple_congr fun o _ => by simp [fSelf, sw, Nat.add_assoc]
      have e2 : decodeProbeTuple (rcvVec mask) (25 + 5 * lIdx) = decodeProbeTuple fMate 0 :=
        decodeProbeTuple_congr fun o ho => by rw [Nat.zero_add]; exact hMateEq o ho
      have e3 : decodeProbeTuple (sw 0) (25 + 5 * (lIdx + 1)) = decodeProbeTuple fOut 0 :=
        decodeProbeTuple_congr fun o _ => by simp [fOut, sw, Nat.add_assoc]
      rw [e1, e2, e3]; constructor
      · rintro ⟨_, pS, pM, pO, _, h1, h2, h3⟩; exact ⟨pS, pM, pO, h1, h2, h3⟩
      · rintro ⟨pS, pM, pO, h1, h2, h3⟩; exact ⟨mFin, pS, pM, pO, rfl, h1, h2, h3⟩
    have h5L1 : 5 * (lIdx + 1) < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
    have hl1W : lIdx + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h5L1
    have h25_1 : 25 + 5 * lIdx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
    have h25_2 : 25 + 5 * (lIdx + 1) < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
    have h5lW : 5 * lIdx < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h5L1
    have hOS : ∀ (s : MiniState) x20' x21' x22' x23',
      diagCLSOffSelf.safe cfg witBits s.mem (EI x20' x21' x22' x23') ∧
        diagCLSOffOut.safe cfg witBits s.mem (EI x20' x21' x22' x23') := fun _ _ _ _ _ =>
      ⟨⟨oAd, cW (by decide), ⟨oMl, cW (by decide), trivial, h5lW⟩, h25_1⟩,
        ⟨oAd, cW (by decide), ⟨oMl, cW (by decide), ⟨oAd, trivial, cW (by decide), hl1W⟩, h5L1⟩,
          h25_2⟩⟩
    let ΔA1 := ΔS2 + asm + 110; let ΔA2 := ΔA1 + asm + 110; let ΔA3 := ΔA2 + asm + 110
    let CoreArr (pS pM pO : ℕ) (s : MiniState) : Prop := ArrOk cfg s.mem pS aSelf ∧
      ArrOk cfg s.mem pM aMate ∧ ArrOk cfg s.mem pO aOut ∧ s0.mem.length ≤ pS ∧
      s0.mem.length ≤ pM ∧ s0.mem.length ≤ pO
    have hCoreArrFr : ∀ pS pM pO s s', CoreArr pS pM pO s →
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' → CoreArr pS pM pO s' :=
      fun _ _ _ _ _ ⟨h1, h2, h3, l1, l2, l3⟩ hfr => ⟨arrOk_frame_above hfpK l1 hfr h1,
        arrOk_frame_above hfpK l2 hfr h2, arrOk_frame_above hfpK l3 hfr h3, l1, l2, l3⟩
    have hA1 : Mk (dgCall offAlloc 20 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
          .var 1, .const 0, diagCLSOffSelf, .const 5])
        (fun s => mSlot < 2 * L - 1 ∧ ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s)
        (fun s => ∃ pS x21 x22, ArrOk cfg s.mem pS aSelf ∧ s0.mem.length ≤ pS ∧
          Mf (EI pS x21 x22 mSlot) ΔA1 s) (ast + 45) :=
      diagCLS_allocStep_ok hAlloc hAllocPre (α := ℕ × ℕ × ℕ) 20 (.const 0) diagCLSOffSelf
      5 0 (25 + 5 * lIdx) ΔS2 ΔA1 (ast + 45) (fun (x20, x21, x22) => EI x20 x21 x22 mSlot)
      (by dsimp only [argsMemCost, MiniExpr.memCost, diagCLSOffSelf]; omega) (by omega)
      (by dsimp only [ΔA1, ΔS2, ΔS1, ΔS3, asm, dpm, cem] at hS3Max ⊢; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagCLSOffSelf]; omega) (by omega) hOffBd.1
      (fun s ⟨_, x20, x21, x22, hmf⟩ => ⟨(x20, x21, x22), hmf, rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, cW (by decide),
          (hOS s _ _ _ _).1, cW (by decide), trivial⟩, fun _ ptr hf' _ hp0 harr => by
          have heq : Function.update (EI x20 x21 x22 mSlot) 20 ptr = EI ptr x21 x22 mSlot := by
            funext x; fin_cases x <;> rfl
          rw [heq] at hf'; exact ⟨ptr, x21, x22, harr, hp0, hf'⟩⟩)
    have hA2 : Mk (dgCall offAlloc 21 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
          .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 23)), diagCLSOffSelf,
          .const 5])
        (fun s => ∃ pS x21 x22, ArrOk cfg s.mem pS aSelf ∧ s0.mem.length ≤ pS ∧
          Mf (EI pS x21 x22 mSlot) ΔA1 s)
        (fun s => ∃ pS pM x22, ArrOk cfg s.mem pS aSelf ∧ ArrOk cfg s.mem pM aMate ∧
          s0.mem.length ≤ pS ∧ s0.mem.length ≤ pM ∧ Mf (EI pS pM x22 mSlot) ΔA2 s) (ast + 52) :=
      diagCLS_allocStep_ok hAlloc hAllocPre (α := ℕ × ℕ × ℕ) 21
      (.bin .add (.const 3) (.bin .mul (.const 2) (.var 23))) diagCLSOffSelf 5 slM (25 + 5 * lIdx)
      ΔA1 ΔA2 (ast + 52) (fun (pS, x21, x22) => EI pS x21 x22 mSlot)
      (by dsimp only [argsMemCost, MiniExpr.memCost, diagCLSOffSelf]; omega) (by omega)
      (by dsimp only [ΔA2, ΔA1, ΔS2, ΔS1, asm, diagLayerStepMem] at *; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagCLSOffSelf]; omega) hslM hOffBd.1
      (fun s ⟨pS, x21, x22, haS, hpS0, hmf⟩ => ⟨(pS, x21, x22), hmf, rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ⟨oAd, cW (by decide),
          ⟨oMl, cW (by decide), trivial, lt_of_le_of_lt (by omega : 2 * mSlot ≤ slM) hslMW⟩,
            hslMW⟩,
          (hOS s _ _ _ _).1, cW (by decide), trivial⟩, fun _ ptr hf' hfr hp0 harr => by
          have heq : Function.update (EI pS x21 x22 mSlot) 21 ptr = EI pS ptr x22 mSlot := by
            funext x; fin_cases x <;> rfl
          rw [heq] at hf'; exact ⟨pS, ptr, x22, arrOk_frame_above hfpK hpS0 hfr haS, harr, hpS0,
            hp0, hf'⟩⟩)
    have hA3 : Mk (dgCall offAlloc 22 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
          .var 1, .const 0, diagCLSOffOut, .const 5])
        (fun s => ∃ pS pM x22, ArrOk cfg s.mem pS aSelf ∧ ArrOk cfg s.mem pM aMate ∧
          s0.mem.length ≤ pS ∧ s0.mem.length ≤ pM ∧ Mf (EI pS pM x22 mSlot) ΔA2 s)
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧ Mf (EI pS pM pO mSlot) ΔA3 s) (ast + 50) :=
      diagCLS_allocStep_ok hAlloc hAllocPre (α := ℕ × ℕ × ℕ) 22 (.const 0) diagCLSOffOut
      5 0 (25 + 5 * (lIdx + 1)) ΔA2 ΔA3 (ast + 50) (fun (pS, pM, x22) => EI pS pM x22 mSlot)
      (by dsimp only [argsMemCost, MiniExpr.memCost, diagCLSOffOut]; omega) (by omega)
      (by dsimp only [ΔA3, ΔA2, ΔA1, ΔS2, ΔS1, ΔS3, asm, dpm, cem] at hS3Max ⊢; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagCLSOffOut]; omega) (by omega) hOffBd.2
      (fun s ⟨pS, pM, x22, haS, haM, hpS0, hpM0, hmf⟩ => ⟨(pS, pM, x22), hmf, rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, cW (by decide),
          (hOS s _ _ _ _).2, cW (by decide), trivial⟩, fun _ ptr hf' hfr hp0 harr => by
          have heq : Function.update (EI pS pM x22 mSlot) 22 ptr = EI pS pM ptr mSlot := by
            funext x; fin_cases x <;> rfl
          rw [heq] at hf'
          exact ⟨pS, pM, ptr, ⟨arrOk_frame_above hfpK hpS0 hfr haS,
            arrOk_frame_above hfpK hpM0 hfr haM, harr, hpS0, hpM0, hp0⟩, hf'⟩⟩)
    let b0 : List MiniInstr := dgSeqs [dgCall (K := 24) offProbeCE 23
        [.var 5, .var 16, .bin .sub (.var 16) (.var 17), .var 14, .var 20, .var 21, .var 22],
      dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))]
    let b1 : List MiniInstr := dgSeqs [dgCall (K := 24) offDecP 23 [.var 22],
      dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b0]
    let b2 : List MiniInstr := dgSeqs [dgCall (K := 24) offDecP 23 [.var 21],
      dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b1]
    have hCallDG : Mk (dgSeqs [dgCall (K := 24) offDecP 23 [.var 20],
          dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)), dgGuardNz (K := 24) (.var 23) b2])
        (fun s => ∃ pS pM pO, CoreArr pS pM pO s ∧ Mf (EI pS pM pO mSlot) ΔA3 s)
        PostCore ((2 * dpt + cet + 132) + dpt + 38) :=
      diagCLS_decCore_ok ⟨offReadBEData, offMask, offDecP, offKeyCmp, offProbeCE, offSorted,
        offAlloc, prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, simEnd, r, fp, s0, vs, cs,
        hMask, hDecP, hProbeCE, hSorted, hAlloc, hAllocPre, hfpMin, hfpK, hw1, hwPowW, hL1,
        hLW, h4LW, hrwW, hRuW⟩ (mSlot := mSlot) (ΔA3 := ΔA3) (ΔS3 := ΔS3) PPrev fSelf fMate fOut
        hrLt hsp hst hLW hokCur hokNext hS3Max
        (by dsimp only [ΔA3, ΔA2, ΔA1, ΔS3]; linarith) hLP
    have hCore : Mk (seqMini
          (dgCall offAlloc 20 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
            .var 1, .const 0, diagCLSOffSelf, .const 5])
          (seqMini (dgCall offAlloc 21 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
              .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 23)), diagCLSOffSelf,
              .const 5])
            (seqMini (dgCall offAlloc 22 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
                .var 1, .const 0, diagCLSOffOut, .const 5])
              (dgSeqs [dgCall (K := 24) offDecP 23 [.var 20],
                dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23)),
                dgGuardNz (K := 24) (.var 23) b2]))))
        (fun s => mSlot < 2 * L - 1 ∧ ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s)
        PostCore ((ast + 45) + ((ast + 52) + ((ast + 50) + ((2 * dpt + cet + 132) + dpt + 38)))) :=
      miniStateOk_seq hA1 (miniStateOk_seq hA2 (miniStateOk_seq hA3 hCallDG))
    intro he'
    dsimp only [diagCLSInnerCore, dgSeqs]
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega) hCore he'
  have hIfIn : Mk (seqMini ((MiniExpr.bin .lt (.var 23)
        (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).compile 0)
        (ifJzMini (dgSet (15 : Fin 24) (.const 0)) (diagCLSInnerCore offDecP offProbeCE offAlloc)))
      (fun s => ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS1 s) PostCore
      (3 * ast + 3 * dpt + cet + 340) :=
    dgIf_ok (fp := fp) (K := 24) (Mut := Mut) (vs := vs) (cs := cs)
      (condE := (.bin .lt (.var 23)
        (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24))
      (ThenPre := fun s => ¬ mSlot < 2 * L - 1 ∧ ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s)
      (ElsePre := fun s => mSlot < 2 * L - 1 ∧ ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS2 s)
      (BThen := 10) (BElse := 3 * ast + 3 * dpt + cet + 320)
      (by have ht : (MiniExpr.bin .lt (.var 23) (.bin .sub (.bin .mul (.const 2) (.var 10))
            (.const 1)) : MiniExpr 24).timeCost = 13 := rfl
          have hm : 10 ≤ 3 * ast + 3 * dpt + cet + 320 :=
            le_trans (by decide : 10 ≤ 320) (Nat.le_add_left _ _)
          rw [ht, Nat.max_eq_right hm]; linarith) (fun _ ⟨x20, x21, x22, hmf⟩ => by
      rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
      refine ⟨hmf.1, ⟨oLt, trivial, ⟨oSb, ⟨oMl, cW (by decide), trivial,
          by dsimp only [MiniExpr.eval, EI, Env, diagUnpackEnv]; exact h2LW⟩,
          cW (by decide), trivial⟩, trivial⟩,
        by dsimp only [ΔS1, diagLayerStepMem, MiniExpr.memCost] at *; omega,
        fun _ hfr hml hf' => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
      · have hn : ¬ mSlot < 2 * L - 1 := by
          dsimp only [MiniExpr.eval, miniBinEval, EI, Env, diagUnpackEnv] at hz
          by_cases h : mSlot < 2 * L - 1
          · simp [h] at hz
          · exact h
        exact ⟨hn, x20, x21, x22, mutFrameInv_mono_delta
          (by dsimp only [ΔS2, MiniExpr.memCost]; omega)
          (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩
      · have hl : mSlot < 2 * L - 1 := by
          dsimp only [MiniExpr.eval, miniBinEval, EI, Env, diagUnpackEnv] at hnz
          by_cases h : mSlot < 2 * L - 1
          · exact h
          · simp [h] at hnz
        exact ⟨hl, x20, x21, x22, mutFrameInv_mono_delta
          (by dsimp only [ΔS2, MiniExpr.memCost]; omega)
          (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩)
    hElseZ hCore (by rintro _ ⟨_, _, _, _, hmf⟩
                     exact ⟨by have := hmf.1.2.2.1; omega,
                       by have := hmf.2.2; linarith only [this, hS3Max]⟩)
    (by rintro p _ ⟨x20, x21, x22, x23, hmf⟩
        exact ⟨x20, x21, x22, x23, mutFrameInv_with_pc p hmf⟩)
  have hIncIn : Mk (dgSets [(18, .bin .add (.var 18) (.const 1)), (17,
    .bin .add (.var 17) (.const 1))]) PostCore (fun s => ∃ x20 x21 x22 x23,
        Mf (Env r okNext span (step + 1) (lIdx + 1) (span + 1) x20 x21 x22 x23) ΔOut s) 22 :=
    fun {_ he _ _ _ _ hc hr hl hp} ⟨x20, x21, x22, x23, hmf⟩ hct =>
      miniStateOk_mono (fun _ h => h) (fun _ h => ⟨x20, x21, x22, x23, h⟩) le_rfl
        (diagCLS_sets_ok [(18, .bin .add (.var 18) (.const 1)), (17,
          .bin .add (.var 17) (.const 1))]
          (EN x20 x21 x22 x23) (Env r okNext span (step + 1) (lIdx + 1) (span + 1) x20 x21 x22 x23)
          ΔS3 ΔOut 22 (fun _ hmf' => by
            have := hmf'.2.2; have hdm : dgSetsMem ([(18, .bin .add (.var 18) (.const 1)),
              (17, .bin .add (.var 17) (.const 1))] : List (Fin 24 × MiniExpr 24)) = 44 := rfl
            refine ⟨⟨⟨oAd, trivial, cW (by decide),
                lt_of_le_of_lt (by omega : lIdx + 1 ≤ rw) hrwW⟩,
              ⟨oAd, trivial, cW (by decide), lt_of_le_of_lt (by omega : step + 1 ≤ 4 * L) h4LW⟩,
                trivial⟩,
              by rw [hdm]; linarith only [this, hS3Max]⟩)
            (fun _ => by dsimp only [EN]; generalize okNext = on; funext x; fin_cases x <;> rfl)
            (by have hdm : dgSetsMem ([(18, .bin .add (.var 18) (.const 1)),
                  (17, .bin .add (.var 17) (.const 1))] : List (Fin 24 × MiniExpr 24)) = 44 := rfl
                rw [hdm]; linarith only [hMemBd, hΔ])
            (show dgSetsTime ([(18, .bin .add (.var 18) (.const 1)),
              (17, .bin .add (.var 17) (.const 1))] : List (Fin 24 × MiniExpr 24)) ≤ 22 by
              decide)) he hc hr hl hp hmf hct
  have hIfInc : Mk (seqMini (seqMini ((MiniExpr.bin .lt (.var 23)
          (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).compile 0)
          (ifJzMini (dgSet (15 : Fin 24) (.const 0))
            (diagCLSInnerCore offDecP offProbeCE offAlloc)))
        (dgSets [(18, .bin .add (.var 18) (.const 1)), (17, .bin .add (.var 17) (.const 1))]))
      (fun s => ∃ x20 x21 x22, Mf (EI x20 x21 x22 mSlot) ΔS1 s)
      (fun s => ∃ x20 x21 x22 x23,
        Mf (Env r okNext span (step + 1) (lIdx + 1) (span + 1) x20 x21 x22 x23) ΔOut s)
      ((3 * ast + 3 * dpt + cet + 340) + 22) := miniStateOk_seq hIfIn hIncIn
  dsimp only [diagCLSInnerBody, dgSeqs]
  intro code
  exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by linarith : (diagMaskTime L + 35) + ((3 * ast + 3 * dpt + cet + 340) + 22) ≤
      diagMaskTime L + 3 * ast + 3 * dpt + cet + 450)
    (miniStateOk_seq hMaskC hIfInc)
open Classical in
private theorem diagCLS_sortTail_ok {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} (C : DiagCLSCtx lib cfg Mut dataBits witBits)
    {ΔF3 ΔEnd : ℕ} (hrEq : C.r = C.i + C.R * C.j) (hnlBd : 25 + 5 * C.nl + 6 ≤ C.rw)
    (hMem : C.s0.mem.length + ΔF3 + diagMaskMem C.L + diagAllocSlotMem C.w 6 +
      diagDecodeProbeMem + diagSortedMemStepMem + 410 ≤ cfg.maxMem)
    (hΔ : ΔF3 + diagMaskMem C.L + diagAllocSlotMem C.w 6 + diagDecodeProbeMem +
      diagSortedMemStepMem + 400 ≤ ΔEnd)
    (hEndBd : C.s0.mem.length + ΔEnd + 4 ≤ cfg.maxMem) :
    let sw := diagCLSSw dataBits C.n C.db C.hdr C.w C.L C.rw C.j
    let fFin : ℕ → ℕ := fun o => sw 0 (25 + 5 * C.nl + o)
    let decFin := if (decodeProbeTuple fFin 0).isSome then 1 else 0
    let okLayer := if ∀ l,
      l < C.nl → diagCLSLayerPred dataBits C.n C.db C.hdr C.w C.L C.rw C.j C.r l then 1 else 0
    let okFin0 := if okLayer = 1 ∧ (decodeProbeTuple fFin 0).isSome then 1 else 0
    let resVal :=
      if diagLayersSortedBool dataBits C.n C.db C.hdr C.w C.R C.u C.i C.L C.nl C.rw C.j then 1 else
      0
    let Env := diagUnpackEnv C.prmPtr C.j C.n C.db C.hdr C.w C.R C.A C.u C.i C.L C.nl C.rw C.simEnd
    Mk lib cfg dataBits witBits (seqMini ((MiniExpr.var 14 : MiniExpr 24).compile 0)
        (ifJzMini (diagCLSSortZero C.offSorted) (diagCLSSortNz C.offMask C.offDecP C.offSorted
          C.offAlloc)))
      (fun s => ∃ pF x17 x19 x22 x23,
        ArrOk cfg s.mem pF ((List.range 6).map fFin) ∧ C.s0.mem.length ≤ pF ∧
        MF cfg dataBits witBits Mut C.fp 24 C.s0
          (Env C.r okFin0 C.L x17 C.nl x19 pF decFin x22 x23) C.vs C.cs ΔF3 s)
      (fun s => ∃ x16 x17 x18 x19 x20 x21 x22 x23, MF cfg dataBits witBits Mut C.fp 24 C.s0
          (Env C.r resVal x16 x17 x18 x19 x20 x21 x22 x23) C.vs C.cs ΔEnd s)
      (diagMaskTime C.L + diagAllocSlotTime C.w 6 + diagDecodeProbeTime + diagSortedMemStepTime +
        200) := by
  intro sw fFin decFin okLayer okFin0 resVal Env
  rcases C with ⟨offReadBEData, offMask, offDecP, offKeyCmp, offProbeCE, offSorted, offAlloc,
    prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, simEnd, r, fp, s0, vs, cs,
    hMask, hDecP, hProbeCE, hSorted, hAlloc, hAllocPre, hfpMin, hfpK, hw1, hwPowW, hL1,
    hLW, h4LW, hrwW, hRuW⟩
  dsimp only [sw, fFin, decFin, okLayer, okFin0, resVal, Env] at *
  let rcvVec := diagCLSRcv dataBits n db hdr w L rw j; let aFin := (List.range 6).map fFin
  let mlm := diagMaskMem L; let mlt := diagMaskTime L
  let asm := diagAllocSlotMem w 6; let ast := diagAllocSlotTime w 6
  let dpm := diagDecodeProbeMem; let dpt := diagDecodeProbeTime
  let smm := diagSortedMemStepMem; let smt := diagSortedMemStepTime
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  let Mk := Mk lib cfg dataBits witBits
  let SortPost (s : MiniState) : Prop := ∃ x16 x17 x18 x19 x20 x21 x22 x23,
    Mf (Env r resVal x16 x17 x18 x19 x20 x21 x22 x23) ΔEnd s
  have hFr24 : ∀ {s s' : MiniState}, MemFrame cfg.M (fun _ => False) s s' →
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s s' :=
    fun hfr => ⟨hfr.1, fun a ha _ hne => hfr.2 a ha (fun h => h) hne⟩
  have h2LW : 2 * L < 2 ^ cfg.W := lt_of_le_of_lt (by omega) h4LW
  have hFinEq : decodeProbeTuple (sw 0) (25 + 5 * nl) = decodeProbeTuple fFin 0 :=
    decodeProbeTuple_congr fun o _ => by simp [fFin, sw, Nat.add_assoc]
  have hfFin5W : fFin 5 < 2 ^ cfg.W :=
    lt_trans (CoreSubroutines.readBigEndian_lt_two_pow _ _ _) hwPowW
  have hLayerBool : (∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l) ↔
      ((List.finRange nl).all fun lIdx =>
        let (spanBit, strideBit) := (bitonicSchedule L).getD lIdx.val (0,
          0); let mask := 2 ^ strideBit
        match diagMaskSlot L mask, decodeProbeTuple (sw 0) (25 + 5 * lIdx.val),
              decodeProbeTuple (rcvVec mask) (25 + 5 * lIdx.val),
              decodeProbeTuple (sw 0) (25 + 5 * (lIdx.val + 1)) with
        | some _, some pSelf, some pMate, some pOut =>
          decide (pOut = probeCompareExchange w spanBit strideBit r pSelf pMate)
        | _, _, _, _ => false) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]; refine ⟨fun h ⟨l, hl⟩ => ?_,
      fun h l hl => ?_⟩
    · rcases h l hl with ⟨m, pS, pM, pO, hm, h1, h2, h3, heq⟩
      dsimp only [sw, rcvVec, diagCLSSw, diagCLSRcv, List.getD, Option.getD] at hm h1 h2 h3 heq ⊢
      rw [hm, h1, h2, h3, heq]; exact decide_eq_true rfl
    · have h' := h ⟨l, hl⟩
      match hm : diagMaskSlot L (2 ^ ((bitonicSchedule L).getD l (0, 0)).2),
            h1 : decodeProbeTuple (sw 0) (25 + 5 * l),
            h2 : decodeProbeTuple (rcvVec (2 ^ ((bitonicSchedule L).getD l (0,
              0)).2)) (25 + 5 * l),
            h3 : decodeProbeTuple (sw 0) (25 + 5 * (l + 1)) with
      | some m, some pS, some pM, some pO =>
        simp only [hm, h1, h2, h3] at h'
        exact ⟨m, pS, pM, pO, hm, h1, h2, h3,
          by simp only [decide_eq_true_eq] at h'
             simpa only [List.getD, Option.getD] using h'⟩
      | none, _, _, _ => simp only [hm] at h'; exact absurd h' (by decide)
      | some _, none, _, _ => simp only [hm, h1] at h'; exact absurd h' (by decide)
      | some _, some _, none, _ => simp only [hm, h1, h2] at h'; exact absurd h' (by decide)
      | some _, some _, some _, none =>
        simp only [hm, h1, h2, h3] at h'; exact absurd h' (by decide)
  have hSortZero : Mk (diagCLSSortZero offSorted)
      (fun s => r = 0 ∧ ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) (ΔF3 + 10) s) SortPost (smt + 62) := by
    by_cases hr0N : ¬ r = 0
    · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
      intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hr0N
    have hr0 : r = 0 := by omega
    refine (dgGuardNz_ok (BBody := smt + 55) (BodyPre := fun s => decFin = 1 ∧ ∃ pF x17 x19 x22 x23,
        ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
          Mf (Env r okLayer L x17 nl x19 pF 1 x22 x23) (ΔF3 + 20) s)
      (by dsimp only [MiniExpr.timeCost]; omega) (fun _ ⟨_, pF, x17, x19, x22, x23, haF, hpF0,
        hmf⟩ => by
        have := hmf.2.2; refine ⟨_, ΔF3 + 10, hmf, trivial,
          by dsimp only [MiniExpr.memCost]; omega, fun _ hf' hfr => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
        · have hz' : decFin = 0 := hz
          have hdNone : decodeProbeTuple fFin 0 = none := by
            dsimp only [decFin] at hz'
            cases h' : decodeProbeTuple fFin 0
            · rfl
            · rw [h'] at hz'; simp at hz'
          have hrz : resVal = 0 := by
            dsimp only [resVal, diagLayersSortedBool]
            have hfn' : decodeProbeTuple (fun off => readFinBE
                (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + off) * w)) (25 + 5 * nl) = none :=
              hFinEq.trans hdNone
            simp only [hfn', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hok0 : okFin0 = 0 := by simp [okFin0, hdNone]
          rw [hz'] at hf'; refine ⟨L, x17, nl, x19, pF, 0, x22, x23,
            mutFrameInv_mono_delta
              (by dsimp only [MiniExpr.memCost]; omega :
                ΔF3 + 10 + (MiniExpr.var 21).memCost ≤ ΔEnd)
              (by simpa [hok0, hrz] using hf')⟩
        · have hnz' : decFin ≠ 0 := hnz
          have hdF : (decodeProbeTuple fFin 0).isSome := by
            dsimp only [decFin] at hnz'
            by_cases h : (decodeProbeTuple fFin 0).isSome
            · exact h
            · simp [h] at hnz'
          have h11 : decFin = 1 := by simp [decFin, hdF]
          have hk : okFin0 = okLayer := by
            dsimp only [okFin0]; simp [hdF]
            by_cases hl : ∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l <;>
              simp [okLayer, hl]
          refine ⟨h11, pF, x17, x19, x22, x23, arrOk_frameFalse hfr haF, hpF0, ?_⟩
          rw [h11, hk] at hf'
          exact mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega) hf')
      (?_) (fun _ ⟨_, _, _, _, _, _, _, _, hmf⟩ =>
        ⟨hmf.1.1.hLen, by have := hmf.2.2; omega⟩)
      (fun p _ ⟨_, _, _, _, _, _, _, _, hmf⟩ => ⟨_, _, _, _, _, _, _, _,
        mutFrameInv_with_pc p hmf⟩))
    by_cases hdfN : ¬ decFin = 1
    · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
      intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hdfN
    have hdf : decFin = 1 := by omega
    rcases Option.isSome_iff_exists.mp (by
      dsimp only [decFin] at hdf; by_cases h : (decodeProbeTuple fFin 0).isSome
      · exact h
      · simp [h] at hdf : (decodeProbeTuple fFin 0).isSome) with ⟨pFin, hpFin⟩
    intro he1 o1 ms1 b1 rm1 hc1 hr1 hl1 hp1 ⟨_, pF, x17, x19, x22, x23, haF, hpF0, hmf⟩ hct1
    let srtV0 := if sortedMemStepOk w false pFin 0 pFin (fFin 5) then 1 else 0
    have hSS : Mk (dgSeqs [dgCall offSorted (23 : Fin 24) [.var 5, .const 0, .var 20, .const 0,
          .var 20, .load (.bin .add (.var 20) (.const 5))],
        dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])
      (fun s => ∃ x17' x19' x22', ArrOk cfg s.mem pF ((List.range 6).map fFin) ∧
        (false = true → x22' = pF ∧ ArrOk cfg s.mem pF ((List.range 6).map fFin)) ∧
        Mf (Env r okLayer L x17' nl x19' pF 1 x22' x23) (ΔF3 + 20) s)
      (fun s => ∃ x17' x19' x22',
        Mf (Env r (if okLayer = 1 ∧ srtV0 = 1 then 1 else 0) L x17' nl x19' pF 1 x22' srtV0) ΔEnd s)
      (diagSortedMemStepTime + 55) :=
      diagCLS_sortedStep_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
        (witBits := witBits) (fp := fp) (prmPtr := prmPtr) (j := j) (n := n) (db := db) (hdr := hdr)
        (R := R) (A := A) (u := u) (i := i) (L := L) (nl := nl) (rw := rw) (simEnd := simEnd)
        (okCur := okLayer) (r := r) (s0 := s0) (vs := vs) (cs := cs) hSorted hw1 hwPowW
        (by dsimp only [okLayer]; split_ifs <;> decide) false 20 (.const 0) pF pF fFin fFin pFin
        pFin hfFin5W hfFin5W hpFin hpFin (ΔF3 + 20) ΔEnd (by omega) (by omega) (by decide)
        (by decide) (fun _ _ _ _ _ => ⟨cW (by decide), rfl, rfl⟩)
    have heqRes : (if okLayer = 1 ∧ srtV0 = 1 then 1 else 0) = resVal := by
      have hf5' : fFin 5 = sw 0 (30 + 5 * nl) := by dsimp only [fFin, sw]; congr 1; omega
      have hb : diagLayersSortedBool dataBits n db hdr w R u i L nl rw j =
          (decide (∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l) &&
            sortedMemStepOk w false pFin 0 pFin (sw 0 (30 + 5 * nl))) := by
        dsimp only [diagLayersSortedBool]
        have h1 : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
            (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = sw 0 := rfl
        have h2 : readFinBE (fun x : Fin n => dataBits (db + x.val)) w
            (hdr + ((j * (4 * L) + 0) * rw + (30 + 5 * nl)) * w) = sw 0 (30 + 5 * nl) := rfl
        congr 1
        · rw [Bool.eq_iff_iff, decide_eq_true_eq]
          have hl := hLayerBool; rw [hrEq] at hl ⊢
          dsimp only [sw, rcvVec, diagCLSSw, diagCLSRcv] at hl ⊢; exact hl.symm
        · rw [h1, hFinEq, hpFin, h2]; dsimp only; rw [if_pos (hrEq.symm.trans hr0)]
      simp only [resVal, srtV0, hb, hf5']
      by_cases hL' : ∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l <;>
        by_cases hS' : sortedMemStepOk w false pFin 0 pFin (sw 0 (30 + 5 * nl)) = true <;>
        simp [okLayer, hL', hS']
    exact hSS he1 hc1 hr1 hl1 hp1 ⟨x17, x19, x22, haF, (fun h => by cases h), hmf⟩
      fun ms' hpc' ⟨x17', x19', x22', hmf'⟩ =>
        hct1 ms' hpc' (by rw [heqRes] at hmf'; exact ⟨L, x17', nl, x19', pF, 1, x22', srtV0, hmf'⟩)
  have hSortNz : Mk (diagCLSSortNz offMask offDecP offSorted offAlloc)
      (fun s => r ≠ 0 ∧ ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) (ΔF3 + 10) s)
      SortPost (mlt + ast + dpt + smt + 194) := by
    by_cases hrnN : ¬ r ≠ 0
    · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
      intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hrnN
    have hrnz : r ≠ 0 := not_not.mp hrnN
    let maskS := (r - 1) ^^^ r; let mSlotS := diagMaskSlotCodeVal L maskS
    let ΔN1 := ΔF3 + 10 + mlm + 50; let ΔN2 := ΔN1 + 30
    have hMaskS : Mk (dgCall (K := 24) offMask 22 [.var 10,
          .bin .bxor (.bin .sub (.var 14) (.const 1)) (.var 14)])
        (fun s => r ≠ 0 ∧ ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
          Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) (ΔF3 + 10) s)
        (fun s => ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
          Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN1 s) (mlt + 30) :=
      dgCallMaskSlot_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) hMask (iOut := 22)
      (argEs := [.var 10, .bin .bxor (.bin .sub (.var 14) (.const 1)) (.var 14)]) (Δ := ΔF3 + 10)
      (maxExtra := mlm) (maxTime := mlt) (maxΔ := mlm + 50) (maxT := mlt + 30)
      (by dsimp only [argsMemCost, MiniExpr.memCost]; omega)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost]; omega)
      (P := fun s => r ≠ 0 ∧ ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) (ΔF3 + 10) s)
      (Q := fun s => ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN1 s)
      (fun s ⟨_, pF, x17, x19, x22, x23, haF, hpF0, hmf⟩ => by
        have hargs : evalArgs cfg witBits s.mem (Env r okFin0 L x17 nl x19 pF decFin x22 x23)
            [.var 10, .bin .bxor (.bin .sub (.var 14) (.const 1)) (.var 14)] = [L, maskS] := rfl
        have := hmf.2.2
        refine ⟨_, hmf, ⟨trivial, ⟨oBx, ⟨oSb, trivial, cW (by decide), trivial⟩, trivial,
          trivial⟩, trivial⟩,
          ⟨L, maskS, hargs, hL1, hLW⟩, by rw [hargs]; exact le_rfl, by rw [hargs]; exact le_rfl,
          by rw [hargs]; change s.mem.length + argsMemCost _ + mlm + 20 ≤ cfg.maxMem
             dsimp only [argsMemCost, MiniExpr.memCost, mlm] at *; omega,
          fun _ _ hf' hfr ⟨_, _, hEqA, hRes⟩ => ?_⟩
        rw [hargs] at hEqA; cases hEqA; simp only [List.cons.injEq, and_true] at hRes; subst hRes
        have heq : Function.update (Env r okFin0 L x17 nl x19 pF decFin x22 x23) 22 mSlotS =
            Env r okFin0 L x17 nl x19 pF decFin mSlotS x23 := by funext x; fin_cases x <;> rfl
        rw [heq] at hf'; exact ⟨pF, x17, x19, x23, arrOk_frame_above hfpK hpF0 hfr haF, hpF0, hf'⟩)
    have hEZ : Mk (dgSet (K := 24) 15 (.const 0))
        (fun s => ¬ mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
          s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
        SortPost 10 :=
      dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) (i := 15)
      (e := .const 0) (Δ := ΔN2) (Δ' := 20) (maxT := 10) (by decide) (by decide)
      (P := fun s => ¬ mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
        s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
      (Q := SortPost) (fun _ ⟨hnlt, pF, x17, x19, x23, _, _, hmf⟩ => by
        have := hmf.2.2
        refine ⟨_, hmf, cW (by decide),
          by dsimp only [MiniExpr.memCost, ΔN2, ΔN1, mlm] at *; omega, fun _ hf' _ => ?_⟩
        have hdmNone : diagMaskSlot L maskS = none := by
          cases hd : diagMaskSlot L maskS with
          | none => rfl | some _ =>
            exact False.elim (hnlt ((diagMaskSlotCodeVal_lt_iff.1).mpr (by simp [hd])))
        have hrz : resVal = 0 := by
          have hb : diagLayersSortedBool dataBits n db hdr w R u i L nl rw j = false := by
            dsimp only [diagLayersSortedBool]
            apply Bool.and_eq_false_iff.mpr; right
            have h1 : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = sw 0 := rfl
            rw [h1, hFinEq]
            cases decodeProbeTuple fFin 0 with
            | none => rfl
            | some _ =>
              dsimp only; rw [if_neg (hrEq ▸ hrnz)]
              have hm : diagMaskSlot L (((i + R * j) - 1) ^^^ (i + R * j)) = none :=
                hrEq ▸ (show diagMaskSlot L ((r - 1) ^^^ r) = none from hdmNone)
              rw [hm]
          change (if diagLayersSortedBool dataBits n db hdr w R u i L nl rw j then 1 else 0) = 0
          rw [hb]; rfl
        have heq : Function.update (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) 15 0 =
            Env r resVal L x17 nl x19 pF decFin mSlotS x23 := by
          funext x; fin_cases x <;> simp [Function.update, Env, diagUnpackEnv, hrz]
        dsimp only [MiniExpr.eval] at hf'; rw [heq] at hf'
        exact ⟨L, x17, nl, x19, pF, decFin, mSlotS, x23,
          mutFrameInv_mono_delta (by dsimp only [ΔN2, ΔN1, mlm] at hΔ ⊢; omega) hf'⟩)
    have hTB : Mk (dgSeqs [dgCall (K := 24) offAlloc 22 [.var 2, .var 3, .var 4, .var 5, .var 10,
          .var 12, .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), diagCLSOffFin,
          .const 6],
        dgCall (K := 24) offDecP 23 [.var 22], dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23)),
        dgGuardNz (K := 24) (.bin .mul (.var 21) (.var 23)) (dgSeqs [dgCall (K := 24) offSorted 23
          [.var 5, .const 1, .var 22, .load (.bin .add (.var 22) (.const 5)), .var 20,
            .load (.bin .add (.var 20) (.const 5))],
          dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))])])
        (fun s => mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
          s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
        SortPost (ast + dpt + smt + 149) := by
      by_cases hmsN : ¬ mSlotS < 2 * L - 1
      · dsimp only [Mk, MiniStateOk, MiniExecBlockOk, MiniBlockOkFor]
        intro _ _ _ _ _ _ _ _ _ hP _; exact absurd hP.1 hmsN
      have hmsS : mSlotS < 2 * L - 1 := by omega
      let mFinS : Fin (2 * L - 1) := ⟨mSlotS, hmsS⟩
      have hmFinS : diagMaskSlot L maskS = some mFinS := diagMaskSlotCodeVal_lt_iff.2 hmsS
      let slS := 3 + 2 * mSlotS; have hslS : slS < 4 * L := by omega
      have hslSW : slS < 2 ^ cfg.W := lt_trans hslS h4LW
      let fPrev : ℕ → ℕ := fun o => sw slS (25 + 5 * nl + o); let aPrev := (List.range 6).map fPrev
      have hfPrev5W : fPrev 5 < 2 ^ cfg.W :=
        lt_trans (CoreSubroutines.readBigEndian_lt_two_pow _ _ _) hwPowW
      let decPrev := if (decodeProbeTuple fPrev 0).isSome then 1 else 0
      let okBoth := if okFin0 = 1 ∧ (decodeProbeTuple fPrev 0).isSome then 1 else 0
      let ΔN3 := ΔN2 + asm + 120; let ΔN5 := ΔN3 + dpm + 58
      have h5nlW : 5 * nl < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
      have h25nlW : 25 + 5 * nl < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
      have hAlP : Mk (dgCall (K := 24) offAlloc 22 [.var 2, .var 3, .var 4, .var 5, .var 10,
            .var 12, .var 1, .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), diagCLSOffFin,
            .const 6])
          (fun s => mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
            s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
          (fun s => ∃ pF pP x17 x19 x23, ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧
            s0.mem.length ≤ pF ∧ s0.mem.length ≤ pP ∧
            Mf (Env r okFin0 L x17 nl x19 pF decFin pP x23) ΔN3 s) (ast + 52) :=
        diagCLS_allocStep_ok hAlloc hAllocPre (α := ℕ × ℕ × ℕ × ℕ × ℕ) 22
        (.bin .add (.const 3) (.bin .mul (.const 2) (.var 22))) diagCLSOffFin 6 slS (25 + 5 * nl)
        ΔN2 ΔN3 (ast + 52) (fun (pF, x17, x19, x23,
          _) => Env r okFin0 L x17 nl x19 pF decFin mSlotS x23)
        (by dsimp only [argsMemCost, MiniExpr.memCost, diagCLSOffFin]; omega) (by omega)
        (by dsimp only [ΔN3, ΔN2, ΔN1]; omega)
        (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagCLSOffFin]; omega) hslS (by omega)
        (fun _ ⟨_, pF, x17, x19, x23, haF, hpF0, hmf⟩ => ⟨(pF, x17, x19, x23, 0), hmf, rfl,
          ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ⟨oAd, cW (by decide),
            ⟨oMl, cW (by decide), trivial, lt_of_le_of_lt (by omega : 2 * mSlotS ≤ slS) hslSW⟩,
              hslSW⟩,
            ⟨oAd, cW (by decide), ⟨oMl, cW (by decide), trivial, h5nlW⟩, h25nlW⟩, cW (by decide),
        trivial⟩,
          fun _ ptr hf' hfr hp0 harr => by
            have heq : Function.update (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) 22 ptr =
                Env r okFin0 L x17 nl x19 pF decFin ptr x23 := by funext x; fin_cases x <;> rfl
            rw [heq] at hf'
            exact ⟨pF, ptr, x17, x19, x23, arrOk_frame_above hfpK hpF0 hfr haF, harr, hpF0, hp0,
              hf'⟩⟩)
      have hDecMulP : Mk (seqMini (dgCall (K := 24) offDecP 23 [.var 22])
            (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))))
          (fun s => ∃ pF pP x17 x19 x23, ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧
            s0.mem.length ≤ pF ∧ s0.mem.length ≤ pP ∧
            Mf (Env r okFin0 L x17 nl x19 pF decFin pP x23) ΔN3 s)
          (fun s => ∃ pF pP x17 x19, ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧
            s0.mem.length ≤ pF ∧ s0.mem.length ≤ pP ∧
            Mf (Env r okBoth L x17 nl x19 pF decFin pP decPrev) ΔN5 s) (dpt + 31) :=
        diagCLS_decProbeSet_ok hDecP (α := ℕ × ℕ × ℕ × ℕ × ℕ) 22 23 6 fPrev ΔN3
        (fun (pF, pP, x17, x19, x23) => Env r okFin0 L x17 nl x19 pF decFin pP x23)
        (fun (pF, pP, x17, x19, _) => Env r okBoth L x17 nl x19 pF decFin pP decPrev)
        (fun (pF, pP, _, _, _) s =>
          ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧ s0.mem.length ≤ pF ∧
            s0.mem.length ≤ pP) (by decide) (by decide) (by dsimp only [ΔN3, ΔN2, ΔN1]; omega)
        (fun _ _ (pF, pP, _) ⟨haF, haP, hpF0, hpP0⟩ hfr =>
          ⟨arrOk_frame_above hfpK hpF0 hfr haF, arrOk_frame_above hfpK hpP0 hfr haP, hpF0, hpP0⟩)
        (fun _ ⟨pF, pP, x17, x19, x23, haF, haP, hpF0, hpP0, hmf⟩ =>
          ⟨(pF, pP, x17, x19, x23), ⟨haF, haP, hpF0, hpP0⟩, hmf, haP,
            by change okFin0 < 2; dsimp only [okFin0]
               exact lt_of_le_of_lt (ite01_le1 _) (by decide)⟩)
        (fun _ => by funext x; fin_cases x <;> rfl)
        (fun _ (pF, pP, x17, x19, _) ⟨haF, haP, hpF0, hpP0⟩ hf' => ⟨pF, pP, x17, x19, haF, haP,
          hpF0, hpP0, hf'⟩)
      have hPrEq : decodeProbeTuple (rcvVec maskS) (25 + 5 * nl) = decodeProbeTuple fPrev 0 :=
        decodeProbeTuple_congr fun o ho => by
          dsimp only [rcvVec, diagCLSRcv, fPrev, sw]; rw [hmFinS]; dsimp only
          rw [if_pos (by omega), Nat.zero_add]
      have hGP : Mk (dgGuardNz (K := 24) (.bin .mul (.var 21) (.var 23)) (dgSeqs [dgCall (K := 24)
        offSorted 23 [.var
        5, .const 1, .var 22, .load (.bin .add (.var 22) (.const 5)), .var 20,
              .load (.bin .add (.var 20) (.const 5))],
        dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))]))
          (fun s => ∃ pF pP x17 x19, ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧
            s0.mem.length ≤ pF ∧ s0.mem.length ≤ pP ∧
              Mf (Env r okBoth L x17 nl x19 pF decFin pP decPrev) ΔN5 s)
          SortPost (smt + 66) := by
        refine dgGuardNz_ok (BBody := smt + 55)
          (BodyPre := fun s => decFin = 1 ∧ decPrev = 1 ∧ ∃ pF pP x17 x19,
            ArrOk cfg s.mem pF aFin ∧ ArrOk cfg s.mem pP aPrev ∧ s0.mem.length ≤ pF ∧
              s0.mem.length ≤ pP ∧ Mf (Env r okLayer L x17 nl x19 pF 1 pP 1) (ΔN5 + 20) s)
          (by dsimp only [MiniExpr.timeCost]; omega) (fun s ⟨pF, pP, x17, x19, haF, haP, hpF0,
            hpP0, hmf⟩ => by
            have hsf : (MiniExpr.bin .mul (.var 21) (.var 23)).safe cfg witBits s.mem
                (Env r okBoth L x17 nl x19 pF decFin pP decPrev) :=
              ⟨oMl, trivial, trivial, by
                change decFin * decPrev < 2 ^ cfg.W
                dsimp only [decFin, decPrev]
                exact cW_le1 (mul_le1 (ite01_le1 _) (ite01_le1 _))⟩
            have := hmf.2.2; refine ⟨_, ΔN5, hmf, hsf, by dsimp only [MiniExpr.memCost]; omega,
              fun _ hf' hfr => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
            · have h0' : decodeProbeTuple fFin 0 = none ∨ decodeProbeTuple fPrev 0 = none := by
                dsimp only [MiniExpr.eval, miniBinEval, Env, diagUnpackEnv, decFin, decPrev] at hz
                cases h1 : decodeProbeTuple fFin 0 <;> cases h2 : decodeProbeTuple fPrev 0 <;>
                  simp only [h1, h2, Option.isSome_none, Option.isSome_some, ↓reduceIte,
                    Nat.mul_one, Nat.one_mul] at hz <;>
                  first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hz (by decide)
              have hok0 : okBoth = 0 := by rcases h0' with h | h <;> simp [okBoth, okFin0, h]
              have hrz : resVal = 0 := by
                have hrzB : diagLayersSortedBool dataBits n db hdr w R u i L nl rw j = false := by
                  dsimp only [diagLayersSortedBool]
                  apply Bool.and_eq_false_iff.mpr; right
                  have h1 : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                      (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = sw 0 := rfl
                  rw [h1, hFinEq]
                  rcases h0' with h | h
                  · rw [h]
                  · cases decodeProbeTuple fFin 0 with
                    | none => rfl
                    | some _ =>
                      dsimp only; rw [if_neg (hrEq ▸ hrnz)]
                      rw [show (i + R * j - 1) ^^^ (i + R * j) = maskS from hrEq ▸ rfl]
                      have hr' : decodeProbeTuple (fun off =>
                          match diagMaskSlot L maskS with
                          | none => 0
                          | some m => if off < rw then
                              readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                                (hdr + ((j * (4 * L) + (3 + 2 * m.val)) * rw + off) * w)
                            else 0) (25 + 5 * nl) = none := by
                        change decodeProbeTuple (rcvVec maskS) (25 + 5 * nl) = none
                        rw [hPrEq, h]
                      rw [hmFinS]; dsimp only
                      have hr'' : decodeProbeTuple (fun off => if off < rw then
                          readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                            (hdr + ((j * (4 * L) + (3 + 2 * mFinS.val)) * rw + off) * w)
                          else 0) (25 + 5 * nl) = none := by simpa only [hmFinS] using hr'
                      rw [hr'']
                dsimp only [resVal]; rw [hrzB]; rfl
              refine ⟨L, x17, nl, x19, pF, decFin, pP, decPrev, mutFrameInv_mono_delta
                (show ΔN5 + (MiniExpr.bin .mul (.var 21) (.var 23) : MiniExpr 24).memCost ≤ ΔEnd by
                  dsimp only [ΔN5, ΔN3, ΔN2, ΔN1, MiniExpr.memCost]; omega) ?_⟩
              simpa [hok0, hrz] using hf'
            · have h12 : (decodeProbeTuple fFin 0).isSome ∧ (decodeProbeTuple fPrev 0).isSome := by
                dsimp only [MiniExpr.eval, miniBinEval, Env, diagUnpackEnv, decFin, decPrev] at hnz
                split_ifs at hnz with q1 q2 <;> first
                  | exact ⟨q1, q2⟩
                  | exact absurd (by decide) hnz
              have hd12 : decFin = 1 ∧ decPrev = 1 := by simp [decFin, decPrev, h12.1, h12.2]
              have hk : okBoth = okLayer := by
                dsimp only [okBoth, okFin0, okLayer]; simp only [h12.1, h12.2, and_true]
                by_cases h : ∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l <;>
                  simp [h]
              refine ⟨hd12.1, hd12.2, pF, pP, x17, x19, arrOk_frameFalse hfr haF,
                arrOk_frameFalse hfr haP, hpF0, hpP0, ?_⟩
              rw [hd12.1, hd12.2,
                hk] at hf'; exact mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega)
                hf')
          (?_) (fun _ ⟨_, _, _, _, _, _, _, _,
            hmf⟩ => ⟨le_trans (le_trans hfpMin (by omega)) hmf.2.1.1, by have := hmf.2.2; omega⟩)
          (fun p _ ⟨_, _, _, _, _, _, _, _, hmf⟩ => ⟨_, _, _, _, _, _, _, _,
            mutFrameInv_with_pc p hmf⟩)
        intro code'; by_cases hbothN : ¬ (decFin = 1 ∧ decPrev = 1)
        · intro _ _ _ _ _ _ _ _ _ ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hbothN
        have hboth : decFin = 1 ∧ decPrev = 1 := by omega
        rcases Option.isSome_iff_exists.mp (by
          have := hboth.1; dsimp only [decFin] at this
          split_ifs at this with q; exact q : (decodeProbeTuple fFin 0).isSome) with ⟨pFin,
            hpFin⟩
        rcases Option.isSome_iff_exists.mp (by
          have := hboth.2; dsimp only [decPrev] at this
          split_ifs at this with q; exact q : (decodeProbeTuple fPrev 0).isSome) with
            ⟨pPrev, hpPrev⟩
        intro he1 o1 ms1 b1 rm1 hc1 hr1 hl1 hp1 ⟨_, _, pF, pP, x17, x19, haF, haP, _, _,
          hmf⟩ hct1
        let srtVal := if sortedMemStepOk w true pPrev (fPrev 5) pFin (fFin 5) then 1 else 0
        have hSS : Mk (dgSeqs [dgCall (K := 24) offSorted (23 : Fin 24) [.var 5, .const 1,
              .var 22, .load (.bin .add (.var 22) (.const 5)), .var 20,
              .load (.bin .add (.var 20) (.const 5))],
            dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 23))])
          (fun s => ∃ x17 x19 x22, ArrOk cfg s.mem pF ((List.range 6).map fFin) ∧
            (true = true → x22 = pP ∧ ArrOk cfg s.mem pP ((List.range 6).map fPrev)) ∧
            Mf (Env r okLayer L x17 nl x19 pF 1 x22 1) (ΔN5 + 20) s)
          (fun s => ∃ x17 x19 x22,
            Mf (Env r (if okLayer = 1 ∧ srtVal = 1 then 1 else 0) L x17 nl x19 pF 1 x22 srtVal)
              ΔEnd s) (diagSortedMemStepTime + 55) :=
          diagCLS_sortedStep_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (prmPtr := prmPtr) (j := j) (n := n) (db := db) (hdr :=
            hdr)
          (R := R) (A := A) (u := u) (i := i) (L := L) (nl := nl) (rw := rw) (simEnd := simEnd)
          (okCur := okLayer) (r := r) (x23 := 1) (s0 := s0) (vs := vs) (cs := cs) hSorted hw1 hwPowW
          (by dsimp only [okLayer]
              exact lt_of_le_of_lt (ite01_le1 _) (by decide)) true 22 (.load (.bin .add (.var 22)
            (.const 5)))
          pP pF fPrev fFin pPrev pFin hfFin5W hfPrev5W hpFin hpPrev (ΔN5 + 20) ΔEnd
          (by dsimp only [ΔN5, ΔN3, ΔN2, ΔN1]; omega) (by dsimp only [ΔN5, ΔN3, ΔN2, ΔN1]; omega)
          (by decide) (by decide) (fun _ _ _ _ hPH => by
            obtain ⟨rfl, haP'⟩ := hPH rfl; obtain ⟨_,
              hgtP⟩ := diagCLS_arrProbe_ok (by decide) haP' hpPrev
            obtain ⟨h5P, h5Len, hwP⟩ := hgtP (by decide)
            exact ⟨⟨⟨oAd, trivial, cW (by decide), hwP⟩, h5Len, (haP'.2.2 5 (by simp)).1⟩,
              h5P, rfl⟩)
        have heqRes : (if okLayer = 1 ∧ srtVal = 1 then 1 else 0) = resVal := by
          have hf5' : fFin 5 = sw 0 (30 + 5 * nl) := by dsimp only [fFin]; congr 1; omega
          have hp5' : rcvVec maskS (30 + 5 * nl) = fPrev 5 := by
            dsimp only [rcvVec, diagCLSRcv, fPrev, sw]; rw [hmFinS]; dsimp only
            rw [if_pos (by omega)]; congr 1; omega
          have h2 : (fun off => if off < rw then
              readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + (3 + 2 * mFinS.val)) * rw + off) * w)
              else 0) = rcvVec maskS := by
            funext off; simp only [rcvVec, diagCLSRcv, hmFinS]; rfl
          have hp5'' : (if 30 + 5 * nl < rw then
              readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + (3 + 2 * mFinS.val)) * rw + (30 + 5 * nl)) * w)
              else 0) = fPrev 5 := (congrFun h2 (30 + 5 * nl)).trans hp5'
          have hb : diagLayersSortedBool dataBits n db hdr w R u i L nl rw j =
              (decide (∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l) &&
                sortedMemStepOk w true pPrev (fPrev 5) pFin (sw 0 (30 + 5 * nl))) := by
            dsimp only [diagLayersSortedBool]
            have h1 : (fun off => readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + off) * w)) = sw 0 := rfl
            have hsw30 : readFinBE (fun x : Fin n => dataBits (db + x.val)) w
                (hdr + ((j * (4 * L) + 0) * rw + (30 + 5 * nl)) * w) = sw 0 (30 + 5 * nl) := rfl
            congr 1
            · rw [Bool.eq_iff_iff, decide_eq_true_eq]
              have hl := hLayerBool; rw [hrEq] at hl ⊢
              dsimp only [sw, rcvVec, diagCLSSw, diagCLSRcv] at hl ⊢; exact hl.symm
            · have hrnz' : ¬ i + R * j = 0 := hrEq ▸ hrnz
              have hmEq : (i + R * j - 1) ^^^ (i + R * j) = maskS := by rw [← hrEq]
              rw [h1, hFinEq, hpFin]; dsimp only
              rw [if_neg hrnz', hmEq, hmFinS]; dsimp only
              rw [h2, hPrEq, hpPrev, hp5'', hsw30]
          simp only [resVal, srtVal, hb, hf5']
          by_cases hL' : ∀ l, l < nl → diagCLSLayerPred dataBits n db hdr w L rw j r l <;>
            by_cases hS' : sortedMemStepOk w true pPrev (fPrev 5) pFin (sw 0 (30 + 5 * nl)) =
              true <;>
            simp [okLayer, hL', hS']
        exact hSS he1 hc1 hr1 hl1 hp1 ⟨x17, x19, pP, haF, fun _ => ⟨rfl, haP⟩, hmf⟩
          fun ms' hpc' ⟨x17', x19', x22', hmf'⟩ =>
            hct1 ms' hpc' (by rw [heqRes] at hmf'; exact ⟨L, x17', nl, x19', pF, 1, x22', srtVal,
              hmf'⟩)
      exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by linarith only [] : (ast + 52) + ((dpt + 31) + (smt + 66)) ≤ ast + dpt + smt + 149)
        (miniStateOk_seq hAlP (dgSeq2_seq hDecMulP hGP))
    have hIfS : Mk (seqMini ((MiniExpr.bin .lt (.var 22)
          (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24).compile 0)
        (ifJzMini (dgSet (K := 24) 15 (.const 0)) (dgSeqs [
          dgCall (K := 24) offAlloc 22 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12, .var 1,
            .bin .add (.const 3) (.bin .mul (.const 2) (.var 22)), diagCLSOffFin, .const 6],
          dgCall (K := 24) offDecP 23 [.var 22],
          dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23)),
          dgGuardNz (K := 24) (.bin .mul (.var 21) (.var 23)) (dgSeqs [
            dgCall (K := 24) offSorted 23 [.var 5, .const 1, .var 22,
              .load (.bin .add (.var 22) (.const 5)), .var 20,
              .load (.bin .add (.var 20) (.const 5))],
            dgSet (K := 24) 15 (.bin .mul (.var 15) (.var 23))])])))
      (fun s => ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
        s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN1 s)
      SortPost (ast + dpt + smt + 164) :=
      dgIf_ok (fp := fp) (K := 24) (Mut := Mut) (vs := vs) (cs := cs)
      (condE := (.bin .lt (.var 22)
        (.bin .sub (.bin .mul (.const 2) (.var 10)) (.const 1)) : MiniExpr 24))
      (Pre := fun s => ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
        s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN1 s)
      (ThenPre := fun s => ¬ mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
        s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
      (ElsePre := fun s => mSlotS < 2 * L - 1 ∧ ∃ pF x17 x19 x23, ArrOk cfg s.mem pF aFin ∧
        s0.mem.length ≤ pF ∧ Mf (Env r okFin0 L x17 nl x19 pF decFin mSlotS x23) ΔN2 s)
      (Post := SortPost)
      (BThen := 10) (BElse := ast + dpt + smt + 149) (maxT := ast + dpt + smt + 164)
      (by dsimp only [MiniExpr.timeCost]; omega) (fun _ ⟨pF, x17, x19, x23, haF, hpF0, hmf⟩ => by
        rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
        refine ⟨hmf.1, ⟨oLt, trivial, ⟨oSb, ⟨oMl, cW (by decide), trivial,
            by dsimp only [MiniExpr.eval, Env, diagUnpackEnv]; exact h2LW⟩,
          cW (by decide), trivial⟩, trivial⟩, by dsimp only [MiniExpr.memCost]; omega,
          fun _ hfr hml hf' => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
        · have hn : ¬ mSlotS < 2 * L - 1 := by
            dsimp only [MiniExpr.eval, miniBinEval, Env, diagUnpackEnv] at hz
            by_cases h : mSlotS < 2 * L - 1
            · simp [h] at hz
            · exact h
          exact ⟨hn, pF, x17, x19, x23, arrOk_frameFalse hfr haF, hpF0,
            mutFrameInv_mono_delta (by dsimp only [ΔN2, MiniExpr.memCost]; omega)
              (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩
        · have hl : mSlotS < 2 * L - 1 := by
            dsimp only [MiniExpr.eval, miniBinEval, Env, diagUnpackEnv] at hnz
            by_cases h : mSlotS < 2 * L - 1
            · exact h
            · simp [h] at hnz
          exact ⟨hl, pF, x17, x19, x23, arrOk_frameFalse hfr haF, hpF0,
            mutFrameInv_mono_delta (by dsimp only [ΔN2, MiniExpr.memCost]; omega)
              (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩)
      hEZ hTB (fun _ ⟨_, _, _, _, _, _, _, _, hmf⟩ =>
        ⟨hmf.1.1.hLen, by have := hmf.2.2; omega⟩)
      (fun p _ ⟨_, _, _, _, _, _, _, _, hmf⟩ => ⟨_, _, _, _, _, _, _, _,
        mutFrameInv_with_pc p hmf⟩)
    exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by omega : (mlt + 30) + (ast + dpt + smt + 164) ≤ mlt + ast + dpt + smt + 194)
      (miniStateOk_seq hMaskS hIfS)
  intro code
  exact dgIf_ok (fp := fp) (K := 24) (Mut := Mut) (vs := vs) (cs := cs)
    (BThen := smt + 62) (BElse := mlt + ast + dpt + smt + 194)
    (by dsimp only [MiniExpr.timeCost, mlt, ast, dpt, smt] at *; omega)
    (fun s ⟨pF, x17, x19, x22, x23, haF, hpF0, hmf⟩ => by
      rw [miniFrameOk_readEnv_eq hmf.1]; have := hmf.2.2
      refine ⟨hmf.1, trivial, by dsimp only [MiniExpr.memCost]; omega,
        fun _ hfr hml hf' => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
      · exact ⟨hz, pF, x17, x19, x22, x23, arrOk_frameFalse hfr haF, hpF0,
          mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega)
            (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩
      · exact ⟨hnz, pF, x17, x19, x22, x23, arrOk_frameFalse hfr haF, hpF0,
          mutFrameInv_mono_delta (by dsimp only [MiniExpr.memCost]; omega)
            (mutFrameInv_cond_step hmf (hFr24 hfr) hml hf')⟩)
    hSortZero hSortNz (fun _ ⟨_, _, _, _, _, _, _, _, hmf⟩ =>
      ⟨hmf.1.1.hLen, by have := hmf.2.2; omega⟩)
    (fun p _ ⟨_, _, _, _, _, _, _, _, hmf⟩ => ⟨_, _, _, _, _, _, _, _, mutFrameInv_with_pc p hmf⟩)
private theorem diagCLS_bodyTime_le (b s a m d p : ℕ) :
    150 + (40 + (b * s + ((a + 45) + ((d + 31) + ((m + a + d + p + 200) + 6))))) ≤
      (b + 1) * s + 2 * a + m + 2 * d + p + 800 := by rw [Nat.succ_mul]; omega
theorem diagCheckLayersSorted_execOk {lib : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool}
    {offReadBEData offMask offDecP offKeyCmp offProbeCE offSorted offAlloc : ℕ}
    (hMask : MiniSubSpec diagMaskSlotCode lib offMask cfg dataBits witBits
      (fun _ a => DiagMaskPre cfg a) (fun _ a _ res => DiagMaskSlotPost a res)
      (fun a => diagMaskMem (a.getD 0 0)) (fun a => diagMaskTime (a.getD 0 0)))
    (hDecP : MiniSubSpec diagDecodeProbeCode lib offDecP cfg dataBits witBits
      (fun m0 a => DiagDecodeProbePre cfg m0 a) (fun m0 a _ res => DiagDecodeProbePost m0 a res)
      (fun _ => diagDecodeProbeMem) (fun _ => diagDecodeProbeTime))
    (hProbeCE : MiniSubSpec (diagProbeCompareExchangeCode offKeyCmp) lib offProbeCE cfg
      dataBits witBits (fun m0 a => DiagProbeCompareExchangePre cfg m0 a)
      (fun m0 a _ res => DiagProbeCompareExchangePost cfg m0 a res)
      (fun _ => diagProbeCompareExchangeMem) (fun _ => diagProbeCompareExchangeTime))
    (hSorted : MiniSubSpec (diagSortedMemStepOkCode offKeyCmp) lib offSorted cfg dataBits
      witBits (fun m0 a => DiagSortedMemStepPre cfg m0 a)
      (fun m0 a _ res => DiagSortedMemStepPost cfg m0 a res)
      (fun _ => diagSortedMemStepMem) (fun _ => diagSortedMemStepTime))
    (hAlloc : MiniSubSpec (diagAllocSlotSliceCode offReadBEData) lib offAlloc cfg
      dataBits witBits (fun _ a => DiagAllocSlotPre cfg a)
      (fun m0 a m1 res => DiagAllocSlotPost cfg dataBits m0 a m1 res)
      (fun a => diagAllocSlotMem (a.getD 3 0) (a.getD 9 0))
      (fun a => diagAllocSlotTime (a.getD 3 0) (a.getD 9 0))) :
    ∀ {Mut : ℕ → Prop} {args vs : List ℕ} {r : ℕ} {cs : List ℕ},
      MiniExecBlockOk lib (diagCheckLayersSortedCode offMask offDecP offProbeCE offSorted offAlloc)
        cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          DiagCheckLayersSortedPre cfg s.mem args ∧
          s.mem.length + diagCheckLayersSortedMem (args.getD 2 0) (args.getD 3 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + diagCheckLayersSortedMem (args.getD 2 0) (args.getD 3 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ DiagCheckLayersSortedPost cfg dataBits s.mem args res)
        (fun _ => diagCheckLayersSortedTime (args.getD 2 0) (args.getD 3 0)) := by
  refine dgSub_execOk (PreMem := fun m0 a => DiagCheckLayersSortedPre cfg m0 a)
    (PostMem := fun m0 a _ res => DiagCheckLayersSortedPost cfg dataBits m0 a res)
    (fun _ a ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) (by decide)
    (fun _ _ _ hfr ⟨p, j', n', db', hdr', w', R', A', u', i', L', nl', rw', U', sE', ha, hj',
      hp⟩ =>
      ⟨p, j', n', db', hdr', w', R', A', u', i', L', nl', rw', U', sE', ha, hj',
        arrOk_frameFalse hfr hp.1, hp.2⟩)
    (fun _ m0 _ _ res h0 _ _ ⟨p, j', w', L', ha, hfn⟩ => ⟨p, j', w', L', ha,
      fun n' db' hdr' R' A' u' i' nl' rw' U' sE' hpO hj' =>
        hfn n' db' hdr' R' A' u' i' nl' rw' U' sE' ⟨arrOk_frameFalse h0 hpO.1, hpO.2⟩ hj'⟩)
    (fun a => diagCheckLayersSortedBodyMem (a.getD 2 0) (a.getD 3 0))
    (fun a => diagCheckLayersSortedBodyTime (a.getD 2 0) (a.getD 3 0)) ?_
  intro Mut args vs cs fp s0 _ hfpMin hfpK hMutB code hext off ms0 b rem hc hrel hlen hpc
    ⟨hsEq, hf0, ⟨orig, hOrigFp, _, pO, jO, _, _, _, _, _, _, _, _, _, _, _, _, _, haO, _, hpO⟩,
      ⟨prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, U, simEnd, hArgs, hj, hPrm0⟩, hs0Max⟩
    hcont
  have hEqA := hArgs.symm.trans haO; injection hEqA with hpEq _
  subst ms0; subst hArgs; subst hpEq
  change s0.mem.length + diagCheckLayersSortedBodyMem w L ≤ cfg.maxMem at hs0Max
  have hPrmBd : prmPtr + 13 ≤ fp := by
    have := hpO.1.1; simp only [List.length_cons, List.length_nil] at this; omega
  have ⟨hArrPrm, hw1, hwW, hdbM, hL1, hLW, h4LW, hnl, hrw, _, _, hAu, h16u, hR1, hiR, hRuW,
    hhdr, hBit⟩ := hPrm0
  have hwPowW : 2 ^ w < 2 ^ cfg.W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hrLt : i + R * j < R * u := by
    have h1 : i + R * j ≤ (R - 1) + R * (u - 1) := by
      have := Nat.mul_le_mul_left R (by omega : j ≤ u - 1); omega
    have h2 : R - 1 + R * (u - 1) + 1 = R * u := by
      calc R - 1 + R * (u - 1) + 1 = R + R * (u - 1) := by omega
        _ = R * (1 + (u - 1)) := by ring
        _ = R * u := by congr 1; omega
    omega
  have hrWcfg : i + R * j < 2 ^ cfg.W := lt_trans (lt_trans hrLt hRuW) hwPowW
  have hrwW : rw < 2 ^ cfg.W := by
    have h1 : rw ≤ u * rw := Nat.le_mul_of_pos_left rw (by omega)
    have h2 : u * rw ≤ 4 * L * u * rw := by
      calc u * rw ≤ (4 * L) * (u * rw) := Nat.le_mul_of_pos_left _ (by omega)
        _ = 4 * L * u * rw := by ring
    have h3 : 4 * L * u * rw ≤ 4 * L * u * rw * w := Nat.le_mul_of_pos_right _ hw1
    exact lt_of_le_of_lt (by omega : rw ≤ n) (lt_of_le_of_lt (by omega) cfg.hMW)
  have hAllocPre : ∀ sl sO cnt, sl < 4 * L → sO + cnt ≤ rw →
      DiagAllocSlotPre cfg [n, db, hdr, w, L, rw, j, sl, sO, cnt] := fun sl sO cnt hsl hc => by
    refine ⟨n, db, hdr, w, L, rw, j, sl, sO, cnt, rfl, hw1, hwPowW, hdbM, hL1, h4LW, by omega, ?_⟩
    have h1 : (j * (4 * L) + sl) * rw + (sO + cnt) ≤ (j + 1) * (4 * L) * rw := by
      have ha : j * (4 * L) + sl + 1 ≤ (j + 1) * (4 * L) := by rw [Nat.add_mul, Nat.one_mul]; omega
      calc (j * (4 * L) + sl) * rw + (sO + cnt) ≤ (j * (4 * L) + sl) * rw + rw := by omega
        _ = (j * (4 * L) + sl + 1) * rw := by ring
        _ ≤ (j + 1) * (4 * L) * rw := Nat.mul_le_mul_right rw ha
    have h2 : (j + 1) * (4 * L) ≤ 4 * L * u := by
      rw [Nat.mul_comm (j + 1)]; exact Nat.mul_le_mul_left _ hj
    have h4 := Nat.mul_le_mul_right w (le_trans h1 (Nat.mul_le_mul_right rw h2)); omega
  let sw := diagCLSSw dataBits n db hdr w L rw j; let r := i + R * j
  let layerPred := diagCLSLayerPred dataBits n db hdr w L rw j r
  let Env := diagUnpackEnv prmPtr j n db hdr w R A u i L nl rw simEnd
  let Mf := fun env Δ s => MF cfg dataBits witBits Mut fp 24 s0 env vs cs Δ s
  let Mk := Mk lib cfg dataBits witBits
  let blc := Compression.bitonicLayerCount L; let innerΔ := diagLayerStepMem w L
  let outerΔ := L * innerΔ + 100; let BMem := diagCheckLayersSortedBodyMem w L
  have hL2 := diagCLS_sq_le_bitonic L
  have hMemOuter : s0.mem.length + 380 + L * outerΔ + 30 ≤ cfg.maxMem := by
    have hm1 : L * outerΔ = (L * L) * innerΔ + L * 100 := by dsimp only [outerΔ]; ring
    have hm2 : (L * L) * innerΔ ≤ 2 * blc * innerΔ := Nat.mul_le_mul_right _ hL2
    have h410 : 410 ≤ innerΔ := by dsimp only [innerΔ, diagLayerStepMem]; omega
    have hm3 : L * 100 ≤ L * innerΔ := Nat.mul_le_mul_left L (by omega)
    dsimp only [diagCheckLayersSortedBodyMem] at hs0Max
    have hm4 : 380 + 30 ≤ innerΔ := by omega
    have hm5 : (2 * blc + L + 1) * innerΔ = 2 * blc * innerΔ + L * innerΔ + innerΔ := by ring
    dsimp only [blc, innerΔ] at *; omega
  have hUp : Mk diagUnpackPrmCode (fun s => s = s0 ∧
        Mf (fun idx : Fin 24 => [prmPtr, j, w, L].getD idx.1 0) 0 s)
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        Mf (Env 0 0 0 0 0 0 0 0 0 0) 284 s) 150 :=
    diagUnpackPrm_ok (args0 := [prmPtr, j, w, L]) rfl rfl (by dsimp; omega) hPrmBd hs0Max
      (by dsimp only [diagCheckLayersSortedBodyMem]; omega) hPrm0
  have hSets0 : Mk (dgSets [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
        (15, .const 1), (16, .const 0), (18, .const 0)])
      (fun s => DiagPrmOk cfg s.mem prmPtr n db hdr w R A u i L nl rw U simEnd ∧
        Mf (Env 0 0 0 0 0 0 0 0 0 0) 284 s) (fun s => Mf (Env r 1 0 0 0 0 0 0 0 0) 380 s) 40 :=
    fun {_ he _ _ _ _ hc hr hl hp} ⟨_, hmf⟩ hct =>
      diagCLS_sets_ok [(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
        (15, .const 1), (16, .const 0), (18, .const 0)]
        (Env 0 0 0 0 0 0 0 0 0 0) (Env r 1 0 0 0 0 0 0 0 0) 284 380 40 (fun _ hmf' => by
          have := hmf'.2.2; dsimp only [diagCheckLayersSortedBodyMem] at hs0Max
          have hdm : dgSetsMem ([(14, .bin .add (.var 9) (.bin .mul (.var 6) (.var 1))),
            (15, .const 1), (16, .const 0), (18,
              .const 0)] : List (Fin 24 × MiniExpr 24)) ≤ 96 := by decide
          refine ⟨⟨⟨oAd, trivial, ⟨oMl, trivial, trivial, lt_of_le_of_lt (by
                have := Nat.mul_le_mul_left R (le_of_lt hj); omega : R * j ≤ i + R * j) hrWcfg⟩,
              hrWcfg⟩, cW (by decide), cW (by decide), cW (by decide), trivial⟩, by omega⟩)
        (fun _ => by funext x; fin_cases x <;> rfl) (by decide) (by decide) he hc hr hl hp hmf hct
  let stepTimeInner := diagMaskTime L + 3 * diagAllocSlotTime w 5 + 3 * diagDecodeProbeTime +
    diagProbeCompareExchangeTime + 450
  let stepTimeOuter := (L + 1) * (stepTimeInner + 11) + 50
  have hOuterTime : (L + 1) * (9 + stepTimeOuter + 2) ≤
      (2 * blc + L + 1) * diagLayerStepTime w L := by
    have h1 : 9 + stepTimeOuter + 2 ≤ (L + 1) * diagLayerStepTime w L := by
      have ha : stepTimeInner + 80 ≤ diagLayerStepTime w L := by
        dsimp only [stepTimeInner, diagLayerStepTime]; omega
      have hb : 61 ≤ (L + 1) * 69 := by
        have := Nat.mul_le_mul_right 69 (Nat.succ_pos L); omega
      have hc := Nat.mul_le_mul_left (L + 1) ha
      dsimp only [stepTimeOuter]; rw [Nat.mul_add, Nat.mul_add] at hc ⊢; omega
    have h2 : (L + 1) * (9 + stepTimeOuter + 2) ≤ (L + 1) * ((L + 1) * diagLayerStepTime w L) :=
      Nat.mul_le_mul_left _ h1
    have h3 : (L + 1) * (L + 1) = 2 * blc + L + 1 := by
      have hm : 2 * (L * (L + 1) / 2) = L * (L + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self L).two_dvd
      have hr : (L + 1) * (L + 1) = L * (L + 1) + L + 1 := by ring
      dsimp only [blc, Compression.bitonicLayerCount]; omega
    rw [← Nat.mul_assoc, h3] at h2; exact h2
  open Classical in
  have hOuterLoop : Mk (whileMini ((MiniExpr.bin .lt (.var 16) (.var 10) : MiniExpr 24).compile 0)
        (diagCLSOuterBody offMask offDecP offProbeCE offAlloc)) (fun s =>
          Mf (Env r 1 0 0 0 0 0 0 0 0) 380 s) (fun s => ∃ x17 x19 x20 x21 x22 x23,
        Mf (Env r (if ∀ l, l < nl → layerPred l then 1 else 0) L x17 nl x19 x20 x21 x22 x23)
          (380 + L * outerΔ + 18) s) ((2 * blc + L + 1) * diagLayerStepTime w L) := by
    let POut : ℕ → (Fin 24 → ℕ) → List ℕ → Prop := fun span env _ => ∃ x17 x19 x20 x21 x22 x23,
      env = Env r (if ∀ l, l < span * (span + 1) / 2 → layerPred l then 1 else 0)
        span x17 (span * (span + 1) / 2) x19 x20 x21 x22 x23
    have hOut : Mk (whileMini ((MiniExpr.bin .lt (.var 16) (.var 10) : MiniExpr 24).compile 0)
          (diagCLSOuterBody offMask offDecP offProbeCE offAlloc))
        (fun s => ∃ env0, POut 0 env0 s.mem ∧ env0 10 = L ∧ env0 16 = 0 ∧ Mf env0 380 s)
        (fun s => ∃ env1, POut L env1 s.mem ∧ env1 10 = L ∧ env1 16 = L ∧
          Mf env1 (380 + (L - 0) * outerΔ + 18) s)
        ((2 * blc + L + 1) * diagLayerStepTime w L) :=
      dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
      (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) POut (idx := 16)
      (lim := 10) (body := diagCLSOuterBody offMask offDecP offProbeCE offAlloc) (startVal := 0)
      (limVal := L) (baseΔ := 380) (iterΔ := outerΔ) (stepTime := stepTimeOuter) (maxIter := L)
      (maxTotalTime := (2 * blc + L + 1) * diagLayerStepTime w L) (Nat.zero_le _) le_rfl hMemOuter
      hOuterTime (fun _ _ _ _ hp _ => hp) (fun span env hsp _ hidx => by
        let okSpan := if ∀ l, l < span * (span + 1) / 2 → layerPred l then 1 else 0
        let baseIn := 380 + span * outerΔ + 18; let ΔIn0 := baseIn + 36
        have hTri : ∀ t, t < span + 1 → span * (span + 1) / 2 + t < nl := fun t ht => by
          have hdiv : (span + 1) * (span + 2) / 2 = span * (span + 1) / 2 + (span + 1) := by
            rw [show (span + 1) * (span + 2) = span * (span + 1) + 2 * (span + 1) by ring,
              Nat.add_mul_div_left _ _ (by decide)]
          have hle : (span + 1) * (span + 2) / 2 ≤ L * (L + 1) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
          rw [hnl, bitonicLayerCount_eq]; omega
        have hSpanMem : s0.mem.length + ΔIn0 + (span + 1) * innerΔ + 30 ≤ cfg.maxMem := by
          have h1 : span * outerΔ + (span + 1) * innerΔ + 100 ≤ (span + 1) * outerΔ := by
            have ha := Nat.mul_le_mul_right innerΔ (by omega : span + 1 ≤ L)
            have hb : (span + 1) * outerΔ = span * outerΔ + outerΔ := by ring
            dsimp only [outerΔ] at hb ⊢; omega
          have h2 : (span + 1) * outerΔ ≤ L * outerΔ := Nat.mul_le_mul_right _ (by omega)
          dsimp only [ΔIn0, baseIn] at *; omega
        have hsp1W : span + 1 < 2 ^ cfg.W := lt_of_le_of_lt (by omega : span + 1 ≤ 4 * L) h4LW
        have hPreIn : Mk (dgSets [(17, .const 0), (19, .bin .add (.var 16) (.const 1))])
            (fun s => POut span env s.mem ∧ Mf env baseIn s) (fun s => ∃ x20 x21 x22 x23,
              Mf (Env r okSpan span 0 (span * (span + 1) / 2) (span + 1) x20 x21 x22 x23) ΔIn0 s)
            18 :=
          fun {_ he _ _ _ _ hc hr hl hp} ⟨⟨_, _, x20, x21, x22, x23, heEnv⟩, hmf⟩ hct =>
            miniStateOk_mono (fun _ h => h) (fun _ h => ⟨x20, x21, x22, x23, h⟩) le_rfl
              (diagCLS_sets_ok [(17, .const 0), (19, .bin .add (.var 16) (.const 1))] env
                (Env r okSpan span 0 (span * (span + 1) / 2) (span + 1) x20 x21 x22 x23) baseIn
                ΔIn0 18 (fun _ hmf' => by
                  have := hmf'.2.2
                  have hdm : dgSetsMem ([(17, .const 0), (19, .bin .add (.var 16) (.const 1))] :
                    List (Fin 24 × MiniExpr 24)) ≤ 36 := by decide
                  refine ⟨⟨cW (by decide),
                    ⟨oAd, trivial, cW (by decide),
                      by change env 16 + 1 < 2 ^ cfg.W; rw [hidx, Nat.zero_add]
                         exact hsp1W⟩, trivial⟩,
                    by dsimp only [baseIn, ΔIn0] at *; omega⟩)
                (fun _ => by rw [heEnv]; funext x; fin_cases x <;> rfl)
                (by have hdm : dgSetsMem ([(17, .const 0), (19, .bin .add (.var 16) (.const 1))] :
                      List (Fin 24 × MiniExpr 24)) ≤ 36 := by decide
                    dsimp only [ΔIn0]; omega)
                (by decide)) he hc hr hl hp hmf hct
        let PIn : ℕ → (Fin 24 → ℕ) → List ℕ → Prop := fun step env' _ => ∃ x20 x21 x22 x23,
          env' = Env r (if ∀ l, l < span * (span + 1) / 2 + step → layerPred l then 1 else 0)
            span step (span * (span + 1) / 2 + step) (span + 1) x20 x21 x22 x23
        have hIn : Mk (whileMini ((MiniExpr.bin .lt (.var 17) (.var 19) : MiniExpr 24).compile 0)
              (diagCLSInnerBody offMask offDecP offProbeCE offAlloc))
            (fun s => ∃ env0, PIn 0 env0 s.mem ∧ env0 19 = span + 1 ∧ env0 17 = 0 ∧
              Mf env0 ΔIn0 s)
            (fun s => ∃ env1, PIn (span + 1) env1 s.mem ∧ env1 19 = span + 1 ∧
              env1 17 = span + 1 ∧ Mf env1 (ΔIn0 + (span + 1 - 0) * innerΔ + 18) s)
            ((span + 2) * (stepTimeInner + 11)) :=
          dgCountedLoop_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) PIn (idx :=
            17)
          (lim := 19) (body := diagCLSInnerBody offMask offDecP offProbeCE offAlloc) (startVal :=
            0) (limVal := span + 1) (baseΔ := ΔIn0) (iterΔ := innerΔ) (stepTime := stepTimeInner)
          (maxIter := span + 1) (maxTotalTime := (span + 2) * (stepTimeInner + 11))
          (Nat.zero_le _) le_rfl hSpanMem (le_of_eq (by ring))
          (fun _ _ _ _ hp _ => hp)
          (fun step env' hst _ _ => by
            let lIdx := span * (span + 1) / 2 + step; let ΔS0 := ΔIn0 + step * innerΔ + 18
            have hlIdxBd : lIdx < nl := hTri step hst
            have hlIdx5 : 25 + 5 * (lIdx + 1) + 5 ≤ rw := by omega
            have hInMemS : s0.mem.length + ΔS0 + innerΔ ≤ cfg.maxMem := by
              have h1 : (step + 1) * innerΔ ≤ (span + 1) * innerΔ :=
                Nat.mul_le_mul_right innerΔ (by omega)
              have h2 : (step + 1) * innerΔ = step * innerΔ + innerΔ := by ring
              dsimp only [ΔS0, innerΔ] at *; omega
            have hStepΔ : ΔS0 + innerΔ - 18 ≤ ΔIn0 + (step + 1) * innerΔ := by
              have : (step + 1) * innerΔ = step * innerΔ + innerΔ := by ring
              dsimp only [ΔS0]; omega
            intro code'
            exact miniStateOk_mono (fun _ ⟨⟨x20, x21, x22, x23, he'⟩, hmf⟩ =>
                ⟨x20, x21, x22, x23, by rwa [he'] at hmf⟩)
              (fun _ ⟨x20, x21, x22, x23, hmf⟩ =>
                ⟨_, ⟨x20, x21, x22, x23, by dsimp only [lIdx]; rw [Nat.add_assoc]⟩,
                  rfl, (Nat.zero_add _).symm, hmf⟩)
              le_rfl
              (diagCLS_innerStep_ok (Mut := Mut) ⟨offReadBEData, offMask, offDecP,
                  offKeyCmp, offProbeCE, offSorted, offAlloc, prmPtr, j, n, db, hdr, w, R, A, u, i,
                  L, nl, rw, simEnd, r, fp, s0, vs, cs, hMask, hDecP, hProbeCE, hSorted, hAlloc,
                  hAllocPre, hfpMin, hfpK, hw1, hwPowW, hL1, hLW, h4LW, hrwW, hRuW⟩
                (okCur := if ∀ l, l < lIdx → layerPred l then 1 else 0)
                (okNext := if ∀ l, l < lIdx + 1 → layerPred l then 1 else 0) (ΔS0 := ΔS0)
                (ΔOut := ΔIn0 + (step + 1) * innerΔ) (∀ l, l < lIdx → layerPred l)
                hrLt hsp (by omega) hlIdx5 (bitonicSchedule_getD_eq L span step hsp (by omega))
                rfl (by
                  have hiff : (∀ l, l < lIdx + 1 → layerPred l) ↔ (∀ l,
                    l < lIdx → layerPred l) ∧ layerPred lIdx :=
                    ⟨fun h => ⟨fun l hl => h l (by omega), h lIdx (by omega)⟩, fun ⟨h1,
                        h2⟩ l hl => (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (h1 l) (fun q => q ▸ h2)⟩
                  dsimp only [layerPred] at hiff ⊢; exact if_congr hiff rfl rfl)
                hInMemS hStepΔ))
        have hPostOut : Mk (dgSet (K := 24) 16 (.bin .add (.var 16) (.const 1)))
            (fun s => ∃ env', PIn (span + 1) env' s.mem ∧ env' 19 = span + 1 ∧
              env' 17 = span + 1 ∧ Mf env' (ΔIn0 + (span + 1) * innerΔ + 18) s)
            (fun s => ∃ env', POut (span + 1) env' s.mem ∧ env' 10 = L ∧
              env' 16 = 0 + (span + 1) ∧ Mf env' (380 + (span + 1) * outerΔ) s) 12 :=
          dgSet_ok (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
          (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs) (cs := cs) (i := 16)
          (e := .bin .add (.var 16) (.const 1)) (Δ := ΔIn0 + (span + 1) * innerΔ + 18) (Δ' := 22)
          (maxT := 12) (by decide) (by decide) (P := fun s => ∃ env', PIn (span + 1) env' s.mem ∧
            env' 19 = span + 1 ∧ env' 17 = span + 1 ∧ Mf env' (ΔIn0 + (span + 1) * innerΔ + 18) s)
          (Q := fun s => ∃ env', POut (span + 1) env' s.mem ∧ env' 10 = L ∧
            env' 16 = 0 + (span + 1) ∧ Mf env' (380 + (span + 1) * outerΔ) s)
          (fun s ⟨env', ⟨x20, x21, x22, x23, heEnv'⟩, _, _, hmf⟩ => by
            have hsf : (MiniExpr.bin .add (.var 16) (.const 1)).safe cfg witBits s.mem env' :=
              ⟨oAd, trivial, cW (by decide), by rw [heEnv']; exact hsp1W⟩
            have h1 : span * outerΔ + (span + 1) * innerΔ + 100 ≤ (span + 1) * outerΔ := by
              have hm := Nat.mul_le_mul_right innerΔ (by omega : span + 1 ≤ L)
              dsimp only [outerΔ]
              have hs := Nat.succ_mul span (L * innerΔ + 100)
              linarith only [hm, hs]
            have h2 : (span + 1) * outerΔ ≤ L * outerΔ := Nat.mul_le_mul_right _ (by omega)
            have := hmf.2.2; dsimp only [diagCheckLayersSortedBodyMem] at hs0Max
            refine ⟨env', hmf, hsf, by dsimp only [ΔIn0, baseIn, MiniExpr.memCost] at *; omega,
              fun _ hf' _ => ?_⟩
            let eOut := Env r (if ∀ l, l < (span + 1) * (span + 2) / 2 → layerPred l then 1 else 0)
              (span + 1) (span + 1) ((span + 1) * (span + 2) / 2) (span + 1) x20 x21 x22 x23
            have hdiv : (span + 1) * (span + 2) / 2 = span * (span + 1) / 2 + (span + 1) := by
              rw [show (span + 1) * (span + 2) = span * (span + 1) + 2 * (span + 1) by ring,
                Nat.add_mul_div_left _ _ (by decide)]
            have heq : Function.update env' 16 ((MiniExpr.bin .add (.var 16) (.const 1)).eval cfg
                witBits s.mem env') = eOut := by
              rw [heEnv']; funext x; fin_cases x <;>
                simp [MiniExpr.eval, miniBinEval, Function.update, Env, diagUnpackEnv, eOut, hdiv]
            rw [heq] at hf'; exact ⟨eOut, ⟨span + 1, span + 1, x20, x21, x22, x23, rfl⟩, rfl,
              (Nat.zero_add _).symm,
              mutFrameInv_mono_delta (by dsimp only [ΔIn0, baseIn]; omega) hf'⟩)
        dsimp only [diagCLSOuterBody, dgSeqs]
        intro code'
        exact miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (show 18 + ((span + 2) * (stepTimeInner + 11) + 12) ≤ stepTimeOuter by
            have := Nat.mul_le_mul_right (stepTimeInner + 11) (by omega : span + 2 ≤ L + 1)
            dsimp only [stepTimeOuter]; omega)
          (miniStateOk_seq hPreIn (miniStateOk_seq (miniStateOk_mono
            (fun _ ⟨x20, x21, x22, x23, hmf⟩ =>
              ⟨_, ⟨x20, x21, x22, x23, congrArg (fun b => Env r b span 0 (span * (span + 1) / 2)
                (span + 1) x20 x21 x22 x23) (ite_congr_dec Iff.rfl)⟩, rfl, rfl, hmf⟩)
            (fun _ ⟨env', hp', hl', hi', hmf⟩ => ⟨env', hp', hl', by simpa using hi', hmf⟩)
            le_rfl hIn) hPostOut)))
    intro code
    exact miniStateOk_mono (fun _ hmf => ⟨_, ⟨0, 0, 0, 0, 0, 0, rfl⟩, rfl, rfl, hmf⟩)
      (fun _ ⟨env', ⟨x17, x19, x20, x21, x22, x23, heEnv'⟩, _, _, hmf⟩ => by
        have hnlEq : nl = L * (L + 1) / 2 := hnl.trans (bitonicLayerCount_eq L)
        rw [heEnv', ← hnlEq] at hmf
        exact ⟨x17, x19, x20, x21, x22, x23, by simpa only [Nat.sub_zero] using hmf⟩)
      le_rfl hOut
  let ΔAfterOuter := 380 + L * outerΔ + 18
  have hOuterLe : ΔAfterOuter ≤ (2 * blc + L) * innerΔ + 400 := by
    have hm1 : L * outerΔ = (L * L) * innerΔ + L * 100 := by dsimp only [outerΔ]; ring
    have hm2 : (L * L) * innerΔ ≤ 2 * blc * innerΔ := Nat.mul_le_mul_right _ hL2
    have h400 : 100 ≤ innerΔ := by dsimp only [innerΔ, diagLayerStepMem]; omega
    have hm3 : L * 100 ≤ L * innerΔ := Nat.mul_le_mul_left L (by omega)
    have hm4 : (2 * blc + L) * innerΔ = 2 * blc * innerΔ + L * innerΔ := by ring
    dsimp only [ΔAfterOuter]; omega
  have hOuterStep : ΔAfterOuter ≤ (2 * blc + L + 1) * innerΔ := by
    have h400 : 400 ≤ innerΔ := by dsimp only [innerΔ, diagLayerStepMem]; omega
    have hm : (2 * blc + L + 1) * innerΔ = (2 * blc + L) * innerΔ + innerΔ := Nat.succ_mul _ _
    omega
  let okLayer := if ∀ l, l < nl → layerPred l then 1 else 0
  let fFin : ℕ → ℕ := fun o => sw 0 (25 + 5 * nl + o); let aFin := (List.range 6).map fFin
  let decFin := if (decodeProbeTuple fFin 0).isSome then 1 else 0
  let okFin0 := if okLayer = 1 ∧ (decodeProbeTuple fFin 0).isSome then 1 else 0
  let ΔF1 := ΔAfterOuter + diagAllocSlotMem w 6 + 110; let ΔF3 := ΔF1 + diagDecodeProbeMem + 58
  have hEndMem : ∀ {Δ : ℕ}, Δ ≤ (2 * blc + L + 1) * innerΔ + 2 * diagAllocSlotMem w 6 +
      diagMaskMem L + 2 * diagDecodeProbeMem + diagSortedMemStepMem + 1100 →
      s0.mem.length + Δ ≤ cfg.maxMem := fun hΔ => by
    dsimp only [diagCheckLayersSortedBodyMem] at hs0Max; dsimp only [blc, innerΔ] at hΔ; omega
  have h5nlW : 5 * nl < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
  have h25nlW : 25 + 5 * nl < 2 ^ cfg.W := lt_of_le_of_lt (by omega) hrwW
  have hAlFin : Mk (dgCall offAlloc 20 [.var 2, .var 3, .var 4, .var 5, .var 10, .var 12,
        .var 1, .const 0, diagCLSOffFin, .const 6])
      (fun s => ∃ x17 x19 x20 x21 x22 x23,
        Mf (Env r okLayer L x17 nl x19 x20 x21 x22 x23) ΔAfterOuter s)
      (fun s => ∃ ptr x17 x19 x21 x22 x23, ArrOk cfg s.mem ptr aFin ∧ s0.mem.length ≤ ptr ∧
        Mf (Env r okLayer L x17 nl x19 ptr x21 x22 x23) ΔF1 s) (diagAllocSlotTime w 6 + 45) :=
    diagCLS_allocStep_ok hAlloc hAllocPre (α := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) 20 (.const 0)
    diagCLSOffFin 6 0 (25 + 5 * nl) ΔAfterOuter ΔF1 (diagAllocSlotTime w 6 + 45)
    (fun (x17, x19, x20, x21, x22, x23) => Env r okLayer L x17 nl x19 x20 x21 x22 x23)
    (by dsimp only [argsMemCost, MiniExpr.memCost, diagCLSOffFin]; omega) (by omega)
    (hEndMem (by dsimp only [ΔF1]; omega))
    (by dsimp only [argsTimeCost, MiniExpr.timeCost, diagCLSOffFin]; omega) (by omega) (by omega)
    (fun _ ⟨x17, x19, x20, x21, x22, x23, hmf⟩ => ⟨(x17, x19, x20, x21, x22, x23), hmf, rfl,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, cW (by decide),
        ⟨oAd, cW (by decide), ⟨oMl, cW (by decide), trivial, h5nlW⟩, h25nlW⟩, cW (by decide),
        trivial⟩,
      fun _ ptr hf' _ hp0 harr => by
        have heq : Function.update (Env r okLayer L x17 nl x19 x20 x21 x22 x23) 20 ptr =
            Env r okLayer L x17 nl x19 ptr x21 x22 x23 := by funext x; fin_cases x <;> rfl
        rw [heq] at hf'; exact ⟨ptr, x17, x19, x21, x22, x23, harr, hp0, hf'⟩⟩)
  have hDecMulFin : Mk (seqMini (dgCall offDecP 21 [.var 20])
        (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 21))))
      (fun s => ∃ pF x17 x19 x21 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okLayer L x17 nl x19 pF x21 x22 x23) ΔF1 s)
      (fun s => ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) ΔF3 s) (diagDecodeProbeTime + 31) :=
    diagCLS_decProbeSet_ok hDecP (α := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) 20 21 6 fFin ΔF1
    (fun (pF, x17, x19, x21, x22, x23) => Env r okLayer L x17 nl x19 pF x21 x22 x23)
    (fun (pF, x17, x19, _, x22, x23) => Env r okFin0 L x17 nl x19 pF decFin x22 x23)
    (fun (pF, _, _, _, _, _) s => ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF)
    (by decide) (by decide) (hEndMem (by dsimp only [ΔF1]; omega))
    (fun _ _ (pF, _) ⟨haF, hpF0⟩ hfr => ⟨arrOk_frame_above hfpK hpF0 hfr haF, hpF0⟩)
    (fun _ ⟨pF, x17, x19, x21, x22, x23, haF, hpF0, hmf⟩ =>
      ⟨(pF, x17, x19, x21, x22, x23), ⟨haF, hpF0⟩, hmf, haF,
        by change okLayer < 2; dsimp only [okLayer]; split_ifs <;> decide⟩)
      (fun _ => by funext x; fin_cases x <;> rfl)
    (fun _ (pF, x17, x19, _, x22, x23) ⟨haF, hpF0⟩ hf' => ⟨pF, x17, x19, x22, x23, haF, hpF0, hf'⟩)
  let ΔEnd := (2 * blc + L + 1) * innerΔ + 2 * diagAllocSlotMem w 6 + diagMaskMem L +
    2 * diagDecodeProbeMem + diagSortedMemStepMem + 1180
  let resBool := diagLayersSortedBool dataBits n db hdr w R u i L nl rw j
  let resVal := if resBool then 1 else 0
  have hSortIf : Mk (seqMini ((MiniExpr.var 14 : MiniExpr 24).compile 0)
        (ifJzMini (diagCLSSortZero offSorted) (diagCLSSortNz offMask offDecP offSorted offAlloc)))
      (fun s => ∃ pF x17 x19 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
        Mf (Env r okFin0 L x17 nl x19 pF decFin x22 x23) ΔF3 s)
      (fun s => ∃ x16 x17 x18 x19 x20 x21 x22 x23,
        Mf (Env r resVal x16 x17 x18 x19 x20 x21 x22 x23) ΔEnd s)
      (diagMaskTime L + diagAllocSlotTime w 6 + diagDecodeProbeTime + diagSortedMemStepTime +
        200) := diagCLS_sortTail_ok (Mut := Mut) ⟨offReadBEData, offMask, offDecP, offKeyCmp,
      offProbeCE, offSorted, offAlloc, prmPtr, j, n, db, hdr, w, R, A, u, i, L, nl, rw, simEnd, r,
      fp, s0, vs, cs, hMask, hDecP, hProbeCE, hSorted, hAlloc, hAllocPre, hfpMin, hfpK, hw1, hwPowW,
      hL1, hLW, h4LW, hrwW, hRuW⟩ (ΔF3 := ΔF3) (ΔEnd := ΔEnd) rfl (by dsimp only; omega)
    (by have hΔF3_le := hEndMem (Δ := ΔF3 + diagMaskMem L + diagAllocSlotMem w 6 +
          diagDecodeProbeMem + diagSortedMemStepMem + 410)
          (by dsimp only [ΔF3, ΔF1]; linarith only [hOuterStep])
        dsimp only; linarith only [hΔF3_le])
    (by dsimp only; dsimp only [ΔEnd, ΔF3, ΔF1]; linarith only [hOuterStep])
    (by dsimp only
        have hm := hs0Max; dsimp only [diagCheckLayersSortedBodyMem] at hm
        have hle : ΔEnd + 4 ≤ (2 * blc + L + 1) * innerΔ + 2 * diagAllocSlotMem w 6 +
            diagMaskMem L + 2 * diagDecodeProbeMem + diagSortedMemStepMem + 1200 := by
          dsimp only [ΔEnd]; rw [Nat.add_assoc]
          exact Nat.add_le_add_left (by decide : 1180 + 4 ≤ 1200) _
        dsimp only [blc, innerΔ] at hle
        rw [Nat.add_assoc]
        exact le_trans (Nat.add_le_add_left hle s0.mem.length) hm)
  have hRet : Mk (seqMini ((MiniExpr.var 15 : MiniExpr 24).compile 0) freeFrameProg)
      (fun s => ∃ x16 x17 x18 x19 x20 x21 x22 x23,
        Mf (Env r resVal x16 x17 x18 x19 x20 x21 x22 x23) ΔEnd s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + ΔEnd + 12 ∧
        DiagCheckLayersSortedPost cfg dataBits s0.mem [prmPtr, j, w, L] res) 6 :=
    dgReturn_ok (lib := lib) (cfg := cfg) (Mut := Mut) (OuterMut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 24) (s0 := s0) (vs := vs)
    (cs := cs) (e := (.var 15 : MiniExpr 24)) (Δ := ΔEnd) (maxMemRet := 12) (maxT := 6)
    (args := [prmPtr, j, w, L])
    (PostMem := fun m0 a _ r => DiagCheckLayersSortedPost cfg dataBits m0 a r)
    (fun _ h => h) hMutB (by decide) (by decide)
    (P := fun s => ∃ x16 x17 x18 x19 x20 x21 x22 x23,
      Mf (Env r resVal x16 x17 x18 x19 x20 x21 x22 x23) ΔEnd s)
    (fun _ ⟨_, _, _, _, _, _, _, _, hmf⟩ => by
      have := hmf.2.2; dsimp only [diagCheckLayersSortedBodyMem] at hs0Max
      refine ⟨_, hmf, trivial,
        by dsimp only [MiniExpr.memCost, ΔEnd, blc, innerΔ] at *; linarith only [this, hs0Max],
        fun _ _ =>
          ⟨prmPtr, j, w, L, rfl, fun n' db' hdr' R' A' u' i' nl' rw' U' sE' hp' _ => ?_⟩⟩
      have ha1 := hArrPrm.2.2; have ha2 := hp'.1.2.2
      have g0 := ((ha1 0 (by simp)).2.1).symm.trans (ha2 0 (by simp)).2.1
      have g1 := ((ha1 1 (by simp)).2.1).symm.trans (ha2 1 (by simp)).2.1
      have g2 := ((ha1 2 (by simp)).2.1).symm.trans (ha2 2 (by simp)).2.1
      have g4 := ((ha1 4 (by simp)).2.1).symm.trans (ha2 4 (by simp)).2.1
      have g6 := ((ha1 6 (by simp)).2.1).symm.trans (ha2 6 (by simp)).2.1
      have g7 := ((ha1 7 (by simp)).2.1).symm.trans (ha2 7 (by simp)).2.1
      have g9 := ((ha1 9 (by simp)).2.1).symm.trans (ha2 9 (by simp)).2.1
      have g10 := ((ha1 10 (by simp)).2.1).symm.trans (ha2 10 (by simp)).2.1
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g4 g6 g7 g9 g10
      change [if resBool then 1 else 0] =
        [if diagLayersSortedBool dataBits n' db' hdr' w R' u' i' L nl' rw' j then 1 else 0]
      rw [← g0, ← g1, ← g2, ← g4, ← g6, ← g7, ← g9, ← g10])
  have hAll : Mk (diagCheckLayersSortedBody offMask offDecP offProbeCE offSorted offAlloc)
      (fun s => s = s0 ∧ Mf (fun idx : Fin 24 => [prmPtr, j, w, L].getD idx.1 0) 0 s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + diagCheckLayersSortedBodyMem w L ∧
        DiagCheckLayersSortedPost cfg dataBits s0.mem [prmPtr, j, w, L] res)
      (diagCheckLayersSortedBodyTime w L) := by
    have hTail : Mk (seqMini (dgCall offDecP 21 [.var 20])
          (seqMini (dgSet (15 : Fin 24) (.bin .mul (.var 15) (.var 21)))
            (seqMini (seqMini ((MiniExpr.var 14 : MiniExpr 24).compile 0)
                (ifJzMini (diagCLSSortZero offSorted)
                  (diagCLSSortNz offMask offDecP offSorted offAlloc)))
              (seqMini ((MiniExpr.var 15 : MiniExpr 24).compile 0) freeFrameProg))))
        (fun s => ∃ pF x17 x19 x21 x22 x23, ArrOk cfg s.mem pF aFin ∧ s0.mem.length ≤ pF ∧
          Mf (Env r okLayer L x17 nl x19 pF x21 x22 x23) ΔF1 s)
        (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 24) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + ΔEnd + 12 ∧
          DiagCheckLayersSortedPost cfg dataBits s0.mem [prmPtr, j, w, L] res)
        ((diagDecodeProbeTime + 31) +
          ((diagMaskTime L + diagAllocSlotTime w 6 + diagDecodeProbeTime +
            diagSortedMemStepTime + 200) + 6)) :=
      dgSeq2_seq hDecMulFin (miniStateOk_seq hSortIf hRet)
    have hΔ12 : ΔEnd + 12 ≤ diagCheckLayersSortedBodyMem w L := by
      dsimp only [ΔEnd, diagCheckLayersSortedBodyMem, blc, innerΔ]
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
    dsimp only [diagCheckLayersSortedBody, dgSeqs]; intro code'
    exact miniStateOk_mono (fun _ h => h)
      (fun _ ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr, by linarith only [hml, hΔ12], hp⟩)
      (diagCLS_bodyTime_le (2 * blc + L + 1) (diagLayerStepTime w L) (diagAllocSlotTime w 6)
        (diagMaskTime L) diagDecodeProbeTime diagSortedMemStepTime)
      (miniStateOk_seq hUp (miniStateOk_seq hSets0 (miniStateOk_seq hOuterLoop (miniStateOk_seq
        hAlFin hTail))))
  exact hAll hext hc hrel hlen hpc ⟨rfl, hf0⟩ hcont

end DiagCommAndJobs

end Superlinear.ComputationBridge.DiagRAMSubroutines
