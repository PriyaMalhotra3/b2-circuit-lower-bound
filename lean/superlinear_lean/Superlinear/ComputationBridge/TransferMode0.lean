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

public import Superlinear.ComputationBridge.TransferModeBase

@[expose] public section

namespace Superlinear.ComputationBridge.TransferMode

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

section Mode0

attribute [local irreducible] natRoot200 Nat.clog t5Schedule findIrredF2 readBigEndian
  readFieldElem checkT3MajorityCert findCommonRows tvAudit tvParamsValid tvMode0PayOk

def tvMode0Spec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Bool :=
  let p := tvParams cfg.M
  let x := tvDataX cfg dataBits
  let w := tvWitList cfg witBits
  let jReq := readFinBE (tvPay cfg.M x) p.jReqBits 0
  let stop := min (p.J - 1) jReq
  let ra := tvAudit cfg.M x w p stop
  let rm := tvMode0 cfg.M x w p ra.2.1 ra.2.2
  rm.1 && decide (rm.2 ≤ cfg.wLen)

def tvMode0Pre (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m args : List ℕ) : Prop :=
  ∃ auditOut okStop P schedOut, args = [auditOut, okStop, P, schedOut] ∧
    TVParamsMemOk cfg m P (tvParams cfg.M) ∧
    tvValid cfg.M (tvParams cfg.M) ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    let p := tvParams cfg.M
    let stop := min (p.J - 1) (readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) p.jReqBits 0)
    let ra := tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) p stop
    auditOut + 3 < 2 ^ cfg.W ∧
    (∀ u, u < 3 → auditOut + u < m.length ∧ auditOut + u ≠ cfg.M) ∧
    m.getD (auditOut + 1) 0 = ra.2.1 ∧
    StoredTblsMemOk cfg m (m.getD (auditOut + 2) 0) (stop + 1) p.tblEntries ra.2.2

def tvMode0Post (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (_ args _ res : List ℕ) : Prop :=
  ∃ auditOut okStop P schedOut, args = [auditOut, okStop, P, schedOut] ∧
    res = [if tvMode0Spec cfg dataBits witBits then 1 else 0]

/-- Locals (`K = 14`): `0: auditOut`, `1: okStop`, `2: P`, `3: schedOut`, `4: wCur`,
`5: tblsPtr`, `6: res`, `7: jReq`, `8: coord`, `9: xReqPtr`, `10: idx`, `11: off`,
`12: tmp`, `13: rep`. -/
def m0LoopBody : List MiniInstr :=
  seqListMini
    [tmCall (K := 14) coreOffs.offReadBEData [slotE 2 3, .var 11, .const 1, slotE 2 0] 12,
     tmStore (K := 14) (.bin .add (.var 9) (.var 10)) (.var 12),
     tmSet (K := 14) 11 (.bin .add (.var 11) (slotE 2 3)),
     tmSet (K := 14) 10 (.bin .add (.var 10) (.const 1))]

def m0Active (offs : TVMainOffsets) : List MiniInstr :=
  let twoJ : MiniExpr 14 := .bin .mul (.const 2) (.var 7)
  let offE : MiniExpr 14 := tmIdx (.var 5) twoJ
  let lenE : MiniExpr 14 := tmIdx (.var 5) (.bin .add twoJ (.const 1))
  let wOffE : MiniExpr 14 := .bin .add (.var 4) (slotE 2 3)
  let bitE : MiniExpr 14 := .bin .band (.bin .shr (.var 13) (.var 8)) (.const 1)
  seqListMini
    [tmCall (K := 14) coreOffs.offReadBEData [slotE 2 26, .const 0, .const 1, slotE 2 0] 7,
     tmCall (K := 14) coreOffs.offReadBEData [slotE 2 27, slotE 2 26, .const 1, slotE 2 0] 8,
     tmSet (K := 14) 10 (.const 0),
     tmSet (K := 14) 11 (.bin .add (slotE 2 26) (slotE 2 27)),
     tmWhile (K := 14) (.bin .lt (.var 10) (slotE 2 7)) m0LoopBody,
     tmCall (K := 14) coreOffs.offReadFEWit [slotE 2 3, .var 4] 13,
     tmCall (K := 14) offs.offCert [.var 2, .var 7, offE, lenE, .var 9, wOffE, .var 13] 12,
     tmSet (K := 14) 10 (tmStrideE 2),
     tmSet (K := 14) 11 (.bin .add wOffE (.var 10)),
     tmSet (K := 14) 6 (.bin .band (.bin .band (.var 12) bitE) (tmLeWit (.var 11)))]

def tvMode0Body (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [tmSet (K := 14) 4 (tmIdx (.var 0) (.const 1)),
     tmSet (K := 14) 5 (tmIdx (.var 0) (.const 2)),
     tmSet (K := 14) 6 (.const 0),
     tmAlloc (K := 14) 9 (slotE 2 7),
     tmCall (K := 14) offs.offM0Pay [.var 2] 12,
     tmIf (K := 14) (.var 12) [] (m0Active offs),
     tmRet (K := 14) (.var 6)]

def tvMode0Sub (offs : TVMainOffsets) : List MiniInstr :=
  seqMini (allocFrameProg 4 14) (tvMode0Body offs)

def tvMode0Mem (M : ℕ) : ℕ := 3 * (M + 2) ^ 104
def tvMode0Time (M : ℕ) : ℕ := 3 * (M + 2) ^ 104

private def M0XReqOk (cfg : MiniCfg) (dataBits : ℕ → Bool) (m : List ℕ) (xp k : ℕ) : Prop :=
  let p := tvParams cfg.M
  xp + p.b < 2 ^ cfg.W ∧
  ∀ idx, idx < k → xp + idx < m.length ∧ xp + idx ≠ cfg.M ∧
    m.getD (xp + idx) 0 =
      readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) p.m (p.jReqBits + p.coordBits + idx * p.m) ∧
    m.getD (xp + idx) 0 < 2 ^ p.m

private theorem m0XReqOk_mono {cfg : MiniCfg} {dataBits : ℕ → Bool} {fp xp k : ℕ}
    {s s' : MiniState} (hxp : fp + 14 ≤ xp)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s s')
    (h : M0XReqOk cfg dataBits s.mem xp k) : M0XReqOk cfg dataBits s'.mem xp k := by
  refine ⟨h.1, fun idx hi => ?_⟩
  obtain ⟨hlt, hne, hv, hltm⟩ := h.2 idx hi
  have hg := hfr.2 (xp + idx) hlt (by omega) hne
  have hgd : s'.mem.getD (xp + idx) 0 = s.mem.getD (xp + idx) 0 := by
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact ⟨lt_of_lt_of_le hlt hfr.1, hne, hgd.trans hv, hgd ▸ hltm⟩

private theorem m0XReqOk_monoF {cfg : MiniCfg} {dataBits : ℕ → Bool} {xp k : ℕ}
    {m m' : List ℕ} (hm : MemMono cfg.M m m') (h : M0XReqOk cfg dataBits m xp k) :
    M0XReqOk cfg dataBits m' xp k := by
  refine ⟨h.1, fun idx hi => ?_⟩
  obtain ⟨hlt, hne, hv, hltm⟩ := h.2 idx hi
  have hgd := memMono_getD hm hlt hne
  exact ⟨lt_of_lt_of_le hlt hm.1, hne, hgd.trans hv, hgd ▸ hltm⟩

private structure M0Ctx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs0 : List ℕ
  cs0 : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  auditOut : ℕ
  P : ℕ
  wCur : ℕ
  tblsPtr : ℕ
  xp : ℕ

private def M0Ctx.Mut (c : M0Ctx) : ℕ → Prop :=
  fun a => c.Mut0 a ∨ (c.xp ≤ a ∧ a < c.xp + (tvParams c.cfg.M).b)

private def M0Ctx.jReq (c : M0Ctx) : ℕ :=
  readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) (tvParams c.cfg.M).jReqBits 0

private def M0Ctx.coord (c : M0Ctx) : ℕ :=
  readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) (tvParams c.cfg.M).coordBits
    (tvParams c.cfg.M).jReqBits

private def M0Ctx.stop (c : M0Ctx) : ℕ := min ((tvParams c.cfg.M).J - 1) c.jReq

private def M0Ctx.ra (c : M0Ctx) : Bool × ℕ × Array (Array (Array Bool)) :=
  tvAudit c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits) (tvParams c.cfg.M) c.stop

private def M0Ctx.Base (c : M0Ctx) (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
  MemMono c.cfg.M c.orig.mem m ∧ c.xp + (tvParams c.cfg.M).b ≤ m.length ∧
  env 2 = c.P ∧ env 4 = c.wCur ∧ env 5 = c.tblsPtr ∧ env 9 = c.xp

private structure M0Ok (c : M0Ctx) : Prop where
  hW : TVMainWidth c.cfg
  hv : tvValid c.cfg.M (tvParams c.cfg.M)
  hpv : tvParamsValid c.cfg.M (tvDataX c.cfg c.dataBits) (tvParams c.cfg.M) = true
  horig : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 14 ≤ c.s0.mem.length
  hxp0 : c.s0.mem.length ≤ c.xp
  hxpW : c.xp + (tvParams c.cfg.M).b < 2 ^ c.cfg.W
  hMfp : c.cfg.M < c.fp
  hP : TVParamsMemOk c.cfg c.orig.mem c.P (tvParams c.cfg.M)
  hwCur : c.wCur = c.ra.2.1
  hTbls : StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr (c.stop + 1)
    (tvParams c.cfg.M).tblEntries c.ra.2.2
  hPay : tvMode0PayOk c.cfg.M (tvDataX c.cfg c.dataBits) (tvParams c.cfg.M) = true
  hMax : c.s0.mem.length + 2 * (c.cfg.M + 2) ^ 104 + 10 ^ 6 * (c.cfg.M + 2) ^ 2 + 2000 ≤
    c.cfg.maxMem

private theorem m0_add_le_aux (s a b X c m : ℕ) (h1 : a ≤ b)
    (h2 : s + 2 * X + b + c ≤ m) : s + a ≤ m := by omega

private theorem m0_h1_aux (a b n stM : ℕ) (hs : stM = 6000 * n + 400) :
    (a + b + 24) + (5900 * n + 370) ≤ a + (b + stM) + 200 := by omega

private theorem m0_hoff_aux (a b c n w : ℕ) (h1 : a + (b + c) ≤ n) (h2 : n < w) :
    a + b + c + 1 ≤ w := by omega

private theorem m0_s0_le (s a b c A B C m : ℕ) (h1 : a + b + c ≤ C)
    (h2 : s + A + B + C ≤ m) : s + a + b + c ≤ m := by omega

private theorem m0_loop_ok {lib : List MiniInstr} (c : M0Ctx) (hc : M0Ok c) {Δ0 : ℕ}
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hΔ : Δ0 ≤ 10000 * (c.cfg.M + 2)) :
    let p := tvParams c.cfg.M
    let stM := 6000 * (c.cfg.M + 2) + 400
    let Inv (i : ℕ) (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = i ∧
      env 11 = p.jReqBits + p.coordBits + i * p.m ∧ M0XReqOk c.cfg c.dataBits m c.xp i
    MiniStateOk lib (tmWhile (K := 14) (.bin .lt (.var 10) (slotE 2 7)) m0LoopBody)
      c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv 0) Δ0)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv p.b)
        (Δ0 + p.b * stM + 24))
      ((p.b + 1) * (3500 * (c.cfg.M + 2) + 200)) := by
  set p := tvParams c.cfg.M
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨-, -, -, -, -, hmLe, -, -, hbLe, -⟩ := tvB_lin hM
  obtain ⟨hJrLt, _, hFit⟩ := tvMode0PayOk_bounds hc.hPay
  have hmP : p.m ≤ 40 * N := hmLe
  have hbP : p.b ≤ 52 * N := hbLe
  have hFitP : p.jReqBits + p.coordBits + p.b * p.m ≤ p.n := hFit
  have ha := tvArithHyp_of_main hc.hW hc.hv
  have hf := tvFacts_of_hyp ha
  have hmW : 2 ^ p.m < 2 ^ c.cfg.W := hf.hq.2.2.2.2.2.2.2.2.2.2.2
  have hMW : N < 2 ^ c.cfg.W := by
    have h1 : N ≤ N ^ 17 := by simpa using tm_pow_le hN (a := 1) (b := 17) (by decide)
    exact lt_of_le_of_lt h1 (tvMainWidth_facts hc.hW).2.2.2.1
  have hcW : ∀ k, k ≤ 2 → k < 2 ^ c.cfg.W := fun k hk =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have horig : c.orig.mem.length ≤ c.fp := by have := hc.horig; omega
  have hfpX : c.fp + 14 ≤ c.xp := by have := hc.hfps0; have := hc.hxp0; omega
  set stM := 6000 * N + 400
  have hLoopB : Δ0 + p.b * stM + 200 ≤ 10 ^ 6 * N ^ 2 := by
    have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
    have h1 : p.b * stM ≤ (52 * N) * (6000 * N + 400) := Nat.mul_le_mul hbLe le_rfl
    have hexp : (52 * N) * (6000 * N + 400) = 312000 * N ^ 2 + 20800 * N := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm 52 N 6000,
        Nat.mul_assoc (52 * 6000), ← pow_two]
      omega
    omega
  have hcm : (MiniExpr.bin .lt (.var 10) (slotE 2 7) : MiniExpr 14).memCost = 24 := rfl
  have hct : (MiniExpr.bin .lt (.var 10) (slotE 2 7) : MiniExpr 14).timeCost = 12 := rfl
  let Inv (i : ℕ) (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = i ∧
    env 11 = p.jReqBits + p.coordBits + i * p.m ∧ M0XReqOk c.cfg c.dataBits m c.xp i
  dsimp only; intro _code hext; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (Nat.mul_le_mul_left _ (by rw [hct]; omega))
    (tmWhile_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut) (dataBits := c.dataBits)
      (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
      p.b Inv 10 (.bin .lt (.var 10) (slotE 2 7)) Δ0 stM (3500 * N + 180)
      (by rw [hcm]
          have hmx := hc.hMax
          have hLB : Δ0 + p.b * stM + 200 ≤ 10 ^ 6 * (c.cfg.M + 2) ^ 2 := hLoopB
          generalize (c.cfg.M + 2) ^ 104 = X at hmx
          omega)
      (fun i env m hi ⟨hBa, e7, e8, e10, e11, hX⟩ => by
        have hC0 := tmOk_lt (tmOk_congr (tmOk_var 10) e10)
          (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 7)
            (by decide))
        refine ⟨e10, hC0.1, ?_, fun m' hmm =>
          ⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩, e7, e8, e10, e11,
            m0XReqOk_monoF hmm hX⟩⟩
        rw [hC0.2]
        change (if i < p.b then 1 else 0) = 0 ↔ i = p.b
        by_cases hlt : i < p.b <;> simp [hlt] <;> omega)
      (fun i hi => by
        have hmul : (i + 1) * stM ≤ p.b * stM := Nat.mul_le_mul_right stM hi
        have hstepB : c.s0.mem.length + (Δ0 + i * stM + 24) + (5900 * N + 370) ≤ c.cfg.maxMem := by
          have h1 : (Δ0 + i * stM + 24) + (5900 * N + 370) ≤ Δ0 + (i + 1) * stM + 200 := by
            have hst : stM = 6000 * N + 400 := rfl
            have hmul' : (i + 1) * stM = i * stM + stM := by rw [Nat.add_mul, Nat.one_mul]
            linarith only [hst, hmul', hN]
          have h1b : Δ0 + (i + 1) * stM + 200 ≤ 10 ^ 6 * N ^ 2 :=
            le_trans (Nat.add_le_add_right (Nat.add_le_add_left hmul Δ0) 200) hLoopB
          rw [Nat.add_assoc]
          exact m0_add_le_aux _ _ _ _ _ _ (le_trans h1 h1b) hc.hMax
        have hoffLe : p.jReqBits + p.coordBits + (i + 1) * p.m ≤ p.n :=
          le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right p.m hi) _) hFitP
        have hnLe : p.n = c.cfg.M / 2 := rfl
        have hoffW : p.jReqBits + p.coordBits + i * p.m + p.m + 1 < 2 ^ c.cfg.W := by
          rw [Nat.succ_mul] at hoffLe
          have hmn : p.n < N := by rw [hnLe]; dsimp only [N]; omega
          exact lt_of_le_of_lt (m0_hoff_aux _ _ _ _ _ hoffLe hmn) hMW
        let v := readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) p.m
          (p.jReqBits + p.coordBits + i * p.m)
        let G1 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := Inv i env m ∧ env 12 = v
        let G2 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
          c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = i ∧
          env 11 = p.jReqBits + p.coordBits + i * p.m ∧ M0XReqOk c.cfg c.dataBits m c.xp (i + 1)
        let G3 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
          c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = i ∧
          env 11 = p.jReqBits + p.coordBits + (i + 1) * p.m ∧
          M0XReqOk c.cfg c.dataBits m c.xp (i + 1)
        let d0 := Δ0 + i * stM + 24
        let d1 := d0 + 5700 * N + 280
        let es : List (MiniExpr 14) := [slotE 2 3, .var 11, .const 1, slotE 2 0]
        have hesM : argsMemCost es = 38 := rfl
        have hesT : argsTimeCost es = 19 := rfl
        have hC1 : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
          c.s0) (vs := c.vs0) (cs := c.cs0)
          hC.specReadBEData (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
          (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
          (G := Inv i) (G' := G1) (i := 12) (es := es) (Δ := d0) (Δ' := d1)
          (maxE := 226 + 5600 * N) (maxT := 46 + (40 * N + 1) * 80)
          (by rw [hesM]; dsimp only [d0]; linarith only [hstepB])
          (by rw [hesM]; dsimp only [d1, d0]; linarith only)
          fun env m ⟨hBa, e7, e8, e10, e11, hX⟩ => by
            have hA := tmOk_args_cons
              (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
                (by decide))
              (tmOk_args_cons (tmOk_congr (tmOk_var 11) e11)
              (tmOk_args_cons (tmOk_const (hcW 1 (by decide)))
              (tmOk_args_cons (tmOk_slot (witBits := c.witBits) hBa.2.2.1
                (tvParamsMemOk_mono hBa.1 hc.hP) (i := 0) (by decide)) tmOk_args_nil)))
            refine ⟨hA.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
            · rw [hA.2]; exact ⟨p.m, p.jReqBits + p.coordBits + i * p.m, 1, p.n,
                rfl, hmW, hc.hv.pay, by omega, by omega⟩
            · rw [hA.2]; change 6 + 4 + 14 * 4 + (p.m * 140 + 160) ≤ _; omega
            · rw [hA.2]; change 2 + 6 * 4 + (20 + (p.m + 1) * 80) ≤ _; omega
            · rw [hA.2] at hp
              obtain ⟨_, _, _, _, ha', hr'⟩ := hp
              simp only [List.cons.injEq, and_true] at ha'
              rcases ha' with ⟨rfl, rfl, rfl, rfl⟩
              injection hr' with erv _
              refine ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
                le_trans (hma.symm ▸ hBa.2.1) hfr.1,
                by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
                by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
                by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
                by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
                by rw [Function.update_of_ne (by decide)]; exact e7,
                by rw [Function.update_of_ne (by decide)]; exact e8,
                by rw [Function.update_of_ne (by decide)]; exact e10,
                by rw [Function.update_of_ne (by decide)]; exact e11,
                m0XReqOk_mono hfpX hfr (hma.symm ▸ hX)⟩,
                by rw [Function.update_self, erv]; exact readBE_pay_eq c.cfg c.dataBits _ _⟩
        have hSt : MiniStateOk _ _ _ _ _ _ _ _ := tmStore_ok (lib := lib) (cfg := c.cfg) (Mut :=
          c.Mut) (dataBits := c.dataBits)
          (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
          (G := G1) (G' := G2) (aE := .bin .add (.var 9) (.var 10)) (vE := .var 12)
          (Δ := d1) (Δ' := d1 + 30)
          (by dsimp only [d1, d0, MiniExpr.memCost]; linarith only [hstepB, hN])
          (by dsimp only [MiniExpr.memCost]; linarith only)
          fun env m ⟨⟨hBa, e7, e8, e10, e11, hX⟩, e12⟩ => by
            have hxpW : c.xp + p.b < 2 ^ c.cfg.W := hc.hxpW
            have hxpL : c.xp + p.b ≤ m.length := hBa.2.1
            have hA := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
              m) (tmOk_congr (tmOk_var 9) hBa.2.2.2.2.2)
              (tmOk_congr (tmOk_var 10) e10) (by omega)
            have hV : TmOk c.cfg c.witBits m env (.var 12) v := tmOk_congr (tmOk_var 12) e12
            refine ⟨hA.1, hV.1, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
            · rw [hA.2]; exact Or.inr ⟨by omega, by have : i < (tvParams c.cfg.M).b := hi; omega⟩
            · rw [hA.2]; omega
            · rw [hA.2]; have := hc.hxp0; omega
            · rw [hA.2]; omega
            · rw [hA.2] at hpres hval; rw [hV.2] at hval
              refine ⟨⟨memMono_stepStore
                (by have := hc.hfps0; omega : c.orig.mem.length ≤ c.s0.mem.length)
                (by have := hc.hxp0; omega) hBa.1 hlen' hpres, le_trans hBa.2.1 hlen', hBa.2.2⟩,
                e7, e8, e10, e11, hc.hxpW, fun idx hidx => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hilt | hieq
              · obtain ⟨hlt, hne, hv', hltm⟩ := hX.2 idx hilt
                have hg := hpres (c.xp + idx) hlt (by omega) hne
                have hgd : m'.getD (c.xp + idx) 0 = m.getD (c.xp + idx) 0 := by
                  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
                exact ⟨lt_of_lt_of_le hlt hlen', hne, hgd.trans hv', hgd ▸ hltm⟩
              · subst hieq
                have hgd : m'.getD (c.xp + idx) 0 = v := by
                  rw [List.getD_eq_getElem?_getD, hval]; rfl
                exact ⟨lt_of_lt_of_le (by have := hBa.2.1; omega) hlen', by have := hc.hMfp; omega,
                  hgd, hgd ▸ readFinBE_lt_two_pow _ _ _⟩
        have hS11 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut :=
          c.Mut) (dataBits := c.dataBits)
          (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
          (G := G2) (G' := G3) (i := 11) (e := .bin .add (.var 11) (slotE 2 3))
          (Δ := d1 + 30) (Δ' := d1 + 66)
          (by dsimp only [slotE, MiniExpr.memCost, d1, d0]; linarith only [hstepB, hN])
          (by dsimp only [slotE, MiniExpr.memCost]; linarith only)
          fun env m ⟨hBa, e7, e8, e10, e11, hX⟩ => by
            have hA := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
              m) (tmOk_congr (tmOk_var 11) e11)
              (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
                (by decide))
              (by change p.jReqBits + p.coordBits + i * p.m + p.m < 2 ^ c.cfg.W; omega)
            refine ⟨hA.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
              le_trans (hma.symm ▸ hBa.2.1) hfr.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
              by rw [Function.update_of_ne (by decide)]; exact e7,
              by rw [Function.update_of_ne (by decide)]; exact e8,
              by rw [Function.update_of_ne (by decide)]; exact e10,
              by rw [Function.update_self, hA.2, Nat.succ_mul]
                 have hs3 : (tvParams c.cfg.M).slot 3 = p.m := rfl
                 rw [hs3, Nat.add_assoc],
              m0XReqOk_mono hfpX hfr (hma.symm ▸ hX)⟩⟩
        have hS10 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut :=
          c.Mut) (dataBits := c.dataBits)
          (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
          (G := G3) (G' := Inv (i + 1)) (i := 10) (e := .bin .add (.var 10) (.const 1))
          (Δ := d1 + 66) (Δ' := Δ0 + (i + 1) * stM)
          (by dsimp only [d1, d0, MiniExpr.memCost]; linarith only [hstepB, hN])
          (by have hst : stM = 6000 * N + 400 := rfl
              have hmul' : (i + 1) * stM = i * stM + stM := by rw [Nat.add_mul, Nat.one_mul]
              dsimp only [d1, d0, MiniExpr.memCost]; linarith only [hst, hmul', hN])
          fun env m ⟨hBa, e7, e8, e10, e11, hX⟩ => by
            have hxpW : c.xp + p.b < 2 ^ c.cfg.W := hc.hxpW
            have hA := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
              m) (tmOk_congr (tmOk_var 10) e10) (tmOk_const (hcW 1 (by decide)))
              (by omega)
            refine ⟨hA.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
              le_trans (hma.symm ▸ hBa.2.1) hfr.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
              by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
              by rw [Function.update_of_ne (by decide)]; exact e7,
              by rw [Function.update_of_ne (by decide)]; exact e8,
              by rw [Function.update_self, hA.2],
              by rw [Function.update_of_ne (by decide)]; exact e11,
              m0XReqOk_mono hfpX hfr (hma.symm ▸ hX)⟩⟩
        unfold m0LoopBody seqListMini
        intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by rw [hesT]; dsimp only [slotE, MiniExpr.timeCost]; omega)
          (miniStateOk_seq hC1 (miniStateOk_seq hSt (miniStateOk_seq hS11
            (miniStateOk_seq hS10 miniStateOk_nil))))) he))) hext

private theorem m0_active_head_ok {lib : List MiniInstr} (c : M0Ctx) (hc : M0Ok c) {Δ0 : ℕ}
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hΔ : Δ0 ≤ 1000 * (c.cfg.M + 2)) :
    let p := tvParams c.cfg.M
    let xReq : ℕ → ℕ := fun idx =>
      readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) p.m
        (p.jReqBits + p.coordBits + idx * p.m)
    let G0 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := c.Base env m
    let G5 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ XPtMemOk c.cfg m c.xp p xReq
    ∀ (tail : List MiniInstr) (Q : MiniState → Prop) (tT : ℕ),
      MiniStateOk lib tail c.cfg c.dataBits c.witBits
        (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G5
          (500000 * (c.cfg.M + 2) ^ 2)) Q tT →
      MiniStateOk lib
        (seqMini
          (tmCall (K := 14) coreOffs.offReadBEData [slotE 2 26, .const 0, .const 1, slotE 2 0] 7)
        (seqMini
          (tmCall (K := 14) coreOffs.offReadBEData [slotE 2 27, slotE 2 26, .const 1, slotE 2 0] 8)
        (seqMini (tmSet (K := 14) 10 (.const 0))
        (seqMini (tmSet (K := 14) 11 (.bin .add (slotE 2 26) (slotE 2 27)))
        (seqMini (tmWhile (K := 14) (.bin .lt (.var 10) (slotE 2 7)) m0LoopBody) tail)))))
        c.cfg c.dataBits c.witBits
        (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G0 Δ0) Q
        (250000 * (c.cfg.M + 2) ^ 2 + tT) := by
  set p := tvParams c.cfg.M
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨-, -, -, -, -, hmLe, -, -, hbLe, -⟩ := tvB_lin hM
  obtain ⟨hJrLt, hCoLt, hFit⟩ := tvMode0PayOk_bounds hc.hPay
  have hJle := tvValid_J_le hc.hv
  have hN2W : 200 * N < 2 ^ c.cfg.W := by
    have : 200 ≤ N ^ 3 := le_trans (by decide : 200 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have : 200 * N ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]; exact Nat.mul_le_mul_right _ this
    have : N ^ 4 < 2 ^ c.cfg.W := lt_of_le_of_lt (tm_pow_le hN (by decide)) hc.hW
    omega
  have hJrLe : p.jReqBits ≤ N :=
    le_trans (tvB_clog_le (p.J + 2)) (by have : p.J ≤ c.cfg.M := hJle; omega)
  have hCoLe : p.coordBits ≤ 40 * N + 2 :=
    le_trans (tvB_clog_le (p.m + 2)) (by have : p.m ≤ 40 * N := hmLe; omega)
  have hJrPow := tvParams_jReqBits_pow hM hJle
  have hCoPow := tvParams_coordBits_pow hM
  have hcW : ∀ k, k ≤ 2 → k < 2 ^ c.cfg.W := fun k hk =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have horig : c.orig.mem.length ≤ c.fp := by have := hc.horig; omega
  have hfpX : c.fp + 14 ≤ c.xp := by have := hc.hfps0; have := hc.hxp0; omega
  have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
  have hMax : c.s0.mem.length + 2 * N ^ 104 + 10 ^ 6 * N ^ 2 + 2000 ≤ c.cfg.maxMem := hc.hMax
  dsimp only; intro tail Q tT hTail
  have mkBE := fun (i : Fin 14) (es : List (MiniExpr 14)) {G G' Δ Δ' maxE maxT} =>
    tmCall_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut) (fp := c.fp) (s0 := c.s0)
      (vs := c.vs0) (cs := c.cs0)
      hC.specReadBEData (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
      (G := G) (G' := G') (i := i) (es := es) (Δ := Δ) (Δ' := Δ')
      (maxE := maxE) (maxT := maxT)
  let G1 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := c.Base env m ∧ env 7 = c.jReq
  let G2 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ env 8 = c.coord
  let G3 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ env 10 = 0
  let G4 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = 0 ∧
    env 11 = p.jReqBits + p.coordBits + 0 * p.m ∧ M0XReqOk c.cfg c.dataBits m c.xp 0
  let d1 := Δ0 + 200 * N + 320
  let d2 := d1 + 5700 * N + 600
  let d4 := d2 + 100
  have hΔ' : Δ0 ≤ 1000 * N := hΔ
  have hd4 : d4 ≤ 10000 * N := by dsimp only [d4, d2, d1]; linarith only [hΔ', hN]
  have hHeadB : c.s0.mem.length + 10000 * N ≤ c.cfg.maxMem := by
    have h1 : 10000 * N ≤ 10 ^ 6 * N ^ 2 := by
      have : 10000 * N ≤ 10000 * N ^ 2 := Nat.mul_le_mul_left _ (by linarith only [hN2, hN])
      exact le_trans this (Nat.mul_le_mul_right _ (by decide))
    exact m0_add_le_aux _ _ _ _ _ _ h1 hMax
  have hC7 : MiniStateOk _ _ _ _ _ _ _ _ := mkBE 7 [slotE 2 26, .const 0, .const 1, slotE 2 0]
    (G := c.Base) (G' := G1) (Δ := Δ0) (Δ' := d1)
    (maxE := 226 + 140 * N) (maxT := 46 + (N + 1) * 80)
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost]; linarith only [hHeadB, hΔ', hN])
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d1]; linarith only [hN])
    fun env m hBa => by
      have hA := tmOk_args_cons
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 26)
          (by decide))
        (tmOk_args_cons (tmOk_const (hcW 0 (by decide)))
        (tmOk_args_cons (tmOk_const (hcW 1 (by decide)))
        (tmOk_args_cons (tmOk_slot (witBits := c.witBits) hBa.2.2.1
          (tvParamsMemOk_mono hBa.1 hc.hP) (i := 0) (by decide)) tmOk_args_nil)))
      refine ⟨hA.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
      · rw [hA.2]; exact ⟨p.jReqBits, 0, 1, p.n, rfl,
          lt_of_le_of_lt (hJrPow : 2 ^ p.jReqBits ≤ 2 * N) (by omega), hc.hv.pay,
          by omega, by omega⟩
      · rw [hA.2]; change 6 + 4 + 14 * 4 + (p.jReqBits * 140 + 160) ≤ _; linarith only [hJrLe]
      · rw [hA.2]; change 2 + 6 * 4 + (20 + (p.jReqBits + 1) * 80) ≤ _; linarith only [hJrLe]
      · rw [hA.2] at hp; obtain ⟨_, _, _, _, ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'; rcases ha' with ⟨rfl, rfl, rfl, rfl⟩
        injection hr' with erv _
        exact ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr, le_trans (hma.symm ▸ hBa.2.1) hfr.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
          by rw [Function.update_self, erv]; exact readBE_pay_eq c.cfg c.dataBits _ 0⟩
  have hC8 : MiniStateOk _ _ _ _ _ _ _ _ := mkBE 8 [slotE 2 27, slotE 2 26, .const 1, slotE 2 0]
    (G := G1) (G' := G2) (Δ := d1) (Δ' := d2)
    (maxE := 520 + 5600 * N) (maxT := 46 + (40 * N + 3) * 80)
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d1]; linarith only [hHeadB, hΔ', hN])
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d2]; linarith only [hN])
    fun env m ⟨hBa, e7⟩ => by
      have hA := tmOk_args_cons
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 27)
          (by decide))
        (tmOk_args_cons (tmOk_slot (witBits := c.witBits) hBa.2.2.1
          (tvParamsMemOk_mono hBa.1 hc.hP) (i := 26) (by decide))
        (tmOk_args_cons (tmOk_const (hcW 1 (by decide)))
        (tmOk_args_cons (tmOk_slot (witBits := c.witBits) hBa.2.2.1
          (tvParamsMemOk_mono hBa.1 hc.hP) (i := 0) (by decide)) tmOk_args_nil)))
      refine ⟨hA.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
      · rw [hA.2]; exact ⟨p.coordBits, p.jReqBits, 1, p.n, rfl,
          lt_of_le_of_lt (hCoPow : 2 ^ p.coordBits ≤ _) (by omega), hc.hv.pay,
          by omega, by omega⟩
      · rw [hA.2]; change 6 + 4 + 14 * 4 + (p.coordBits * 140 + 160) ≤ _; linarith only [hCoLe]
      · rw [hA.2]; change 2 + 6 * 4 + (20 + (p.coordBits + 1) * 80) ≤ _; linarith only [hCoLe]
      · rw [hA.2] at hp; obtain ⟨_, _, _, _, ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'; rcases ha' with ⟨rfl, rfl, rfl, rfl⟩
        injection hr' with erv _
        exact ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
          le_trans (hma.symm ▸ hBa.2.1) hfr.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e7⟩,
          by rw [Function.update_self, erv]; exact readBE_pay_eq c.cfg c.dataBits _ _⟩
  have hS10 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G2) (G' := G3) (i := 10)
    (e := .const 0) (Δ := d2) (Δ' := d2 + 12)
      (by dsimp only [d2, d1, MiniExpr.memCost]; linarith only [hHeadB, hΔ', hN])
      (by dsimp only [MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨hBa, e7⟩, e8⟩ => ⟨hcW 0 (by decide), fun sa sb hma hfr =>
      ⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr, le_trans (hma.symm ▸ hBa.2.1) hfr.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e7⟩,
        by rw [Function.update_of_ne (by decide)]; exact e8⟩, by rw [Function.update_self]; rfl⟩⟩
  have hS11 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G3) (G' := G4) (i := 11)
    (e := .bin .add (slotE 2 26) (slotE 2 27)) (Δ := d2 + 12) (Δ' := d4)
    (by dsimp only [slotE, MiniExpr.memCost, d2, d1]; linarith only [hHeadB, hΔ', hN])
    (by dsimp only [slotE, MiniExpr.memCost, d4]; linarith only)
    fun env m ⟨⟨⟨hBa, e7⟩, e8⟩, e10⟩ => by
      have hA := tmOk_add
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 26)
          (by decide))
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 27)
          (by decide)) (by change p.jReqBits + p.coordBits < 2 ^ c.cfg.W; omega)
      refine ⟨hA.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
        le_trans (hma.symm ▸ hBa.2.1) hfr.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e7,
        by rw [Function.update_of_ne (by decide)]; exact e8,
        by rw [Function.update_of_ne (by decide)]; exact e10,
        by rw [Function.update_self, hA.2,
             show (tvParams c.cfg.M).slot 26 = p.jReqBits from rfl,
             show (tvParams c.cfg.M).slot 27 = p.coordBits from rfl,
             Nat.zero_mul, Nat.add_zero],
        hc.hxpW, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  have hLp : MiniStateOk _ _ _ _ _ _ _ _ := m0_loop_ok (lib := lib) c hc (Δ0 := d4) hC hd4
  let d5 := d4 + p.b * (6000 * N + 400) + 24
  have hd5 : d5 ≤ 500000 * N ^ 2 := by
    have hpb : p.b * (6000 * N + 400) ≤ (52 * N) * (6000 * N + 400) := Nat.mul_le_mul hbLe le_rfl
    have hexp : (52 * N) * (6000 * N + 400) = 312000 * N ^ 2 + 20800 * N := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm 52 N 6000,
        Nat.mul_assoc (52 * 6000), ← pow_two]
      omega
    dsimp only [d5]; linarith only [hd4, hpb, hexp, hN2, hN]
  let xReq : ℕ → ℕ := fun idx =>
    readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) p.m (p.jReqBits + p.coordBits + idx * p.m)
  let G5 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ XPtMemOk c.cfg m c.xp p xReq
  have hLp' : MiniStateOk lib (tmWhile (K := 14) (.bin .lt (.var 10) (slotE 2 7)) m0LoopBody)
      c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun env m => c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ env 10 = 0 ∧
          env 11 = p.jReqBits + p.coordBits + 0 * p.m ∧ M0XReqOk c.cfg c.dataBits m c.xp 0) d4)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G5 (500000 * N ^ 2))
      ((p.b + 1) * (3500 * N + 200)) := by
    intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun _ => tmInv_mono (fun (env : Fin 14 → ℕ) (m : List ℕ) ⟨hBa, e7, e8, _, _, hX⟩ =>
        ⟨hBa, e7, e8, hX.1, fun idx hi => by
          obtain ⟨a, b, e, f⟩ := hX.2 idx hi
          change m.getD (c.xp + idx) 0 = xReq idx at e
          exact ⟨a, b, e, e ▸ f⟩⟩) hd5) le_rfl hLp) he
  intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by
      have hbP : p.b ≤ 52 * N := hbLe
      have hpb : (p.b + 1) * (3500 * N + 200) ≤ (52 * N + 1) * (3500 * N + 200) :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (52 * N + 1) * (3500 * N + 200) = 182000 * N ^ 2 + 13900 * N + 200 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, ← Nat.mul_assoc,
          Nat.mul_right_comm 52 N 3500, Nat.mul_assoc (52 * 3500), ← pow_two]
        omega
      dsimp only [slotE, argsTimeCost, MiniExpr.timeCost]
      linarith only [hpb, hexp, hN2, hN])
    (miniStateOk_seq hC7 (miniStateOk_seq hC8 (miniStateOk_seq hS10 (miniStateOk_seq hS11
      (miniStateOk_seq hLp' hTail)))))) he

private theorem m0_active_ok {lib certSub : List MiniInstr} {offs : TVMainOffsets}
    (c : M0Ctx) (hc : M0Ok c) {Δ0 : ℕ}
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hCert : MiniSubSpec certSub lib offs.offCert c.cfg c.dataBits c.witBits
      (TvCertPre c.cfg c.dataBits) (TvCertPost c.cfg c.dataBits c.witBits)
      (fun _ => tvCertMem c.cfg.M) (fun _ => tvCertTime c.cfg.M))
    (hΔ : Δ0 ≤ 1000 * (c.cfg.M + 2)) :
    let G0 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := c.Base env m
    let Gf (env : Fin 14 → ℕ) (_m : List ℕ) : Prop :=
      env 6 = if tvMode0Spec c.cfg c.dataBits c.witBits then 1 else 0
    MiniStateOk lib (m0Active offs) c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G0 Δ0)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 Gf
        (2 * (c.cfg.M + 2) ^ 104 + 900000 * (c.cfg.M + 2) ^ 2))
      (2 * (c.cfg.M + 2) ^ 104 + 300000 * (c.cfg.M + 2) ^ 2) := by
  set p := tvParams c.cfg.M
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨-, -, -, -, -, hmLe, -, -, -, -⟩ := tvB_lin hM
  obtain ⟨hJrLt, _, _⟩ := tvMode0PayOk_bounds hc.hPay
  have ha := tvArithHyp_of_main hc.hW hc.hv
  have hf := tvFacts_of_hyp ha
  have hmW := hf.hq.2.2.2.2.2.2.2.2.2.2.2
  have hStopEq : c.stop = c.jReq := by
    dsimp only [M0Ctx.stop, M0Ctx.jReq] at *; exact min_eq_right (by omega)
  have hStopLt : c.stop < p.J := by rw [hStopEq]; exact hJrLt
  have hCurLe : c.wCur ≤ N ^ 125 := by
    rw [hc.hwCur]; exact tvAudit_cur_poly_le hM ha _ _ c.stop hStopLt
  have hStrLe : tvCertStride p ≤ N ^ 100 := tvCertStride_le hM ha
  have hCurW : c.wCur + p.m + N ^ 100 < 2 ^ c.cfg.W := by
    have h40 : 40 ≤ N ^ 3 := le_trans (by decide : 40 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have hm4 : p.m ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]
      exact le_trans hmLe (Nat.mul_le_mul_right _ h40)
    have h1 : N ^ 4 ≤ N ^ 125 := tm_pow_le hN (by decide)
    have h2 : N ^ 100 ≤ N ^ 125 := tm_pow_le hN (by decide)
    have h3 : 6 * N ^ 125 ≤ N ^ 126 := tm_pow_step hN 125
    have h4 : N ^ 126 ≤ N ^ 250 := tm_pow_le hN (by decide)
    have hW : N ^ 250 < 2 ^ c.cfg.W := hc.hW
    omega
  have hcW : ∀ k, k ≤ 2 → k < 2 ^ c.cfg.W := fun k hk =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have horig : c.orig.mem.length ≤ c.fp := by have := hc.horig; omega
  have hfpX : c.fp + 14 ≤ c.xp := by have := hc.hfps0; have := hc.hxp0; omega
  have hcmLe := tvCertMem_le hM
  have hctLe := tvCertTime_le hM
  have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
  have hMax : c.s0.mem.length + 2 * N ^ 104 + 10 ^ 6 * N ^ 2 + 2000 ≤ c.cfg.maxMem := hc.hMax
  let d5 := 500000 * N ^ 2
  have hd5 : d5 ≤ 500000 * N ^ 2 := le_rfl
  set rep := readFieldElem p.m (tvWf (tvWitList c.cfg c.witBits)) c.wCur
  let xReq : ℕ → ℕ := fun idx =>
    readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) p.m (p.jReqBits + p.coordBits + idx * p.m)
  let G5 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ env 7 = c.jReq ∧ env 8 = c.coord ∧ XPtMemOk c.cfg m c.xp p xReq
  let G6 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G5 env m ∧ env 13 = rep
  set cOk := (tvCert c.cfg.M p
    (tvReadStageParam c.cfg.M (tvDataX c.cfg c.dataBits) p c.jReq)
    (c.ra.2.2.getD c.jReq #[]) (tvWf (tvWitList c.cfg c.witBits)) (c.wCur + p.m)
    (fun idx : Fin p.b => xReq idx.1) rep).1
  let G7 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ env 8 = c.coord ∧ env 13 = rep ∧ env 12 = if cOk then 1 else 0
  let d6 := d5 + 5000 * N + 200
  have hFE : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
    c.s0) (vs := c.vs0) (cs := c.cs0)
    hC.specReadFEWit (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, hr⟩ => by rw [hr]; rfl)
    (G := G5) (G' := G6) (i := 13) (es := [slotE 2 3, .var 4]) (Δ := d5) (Δ' := d6)
    (maxE := 137 + 4800 * N) (maxT := 42 + (40 * N + 1) * 65)
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d5]
        have hz : 0 ≤ N ^ 104 := Nat.zero_le _; linarith only [hMax, hN2, hN, hz])
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d6]; linarith only [hN])
    fun env m ⟨hBa, e7, e8, hX⟩ => by
      have hA := tmOk_args_cons
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide))
        (tmOk_args_cons (tmOk_congr (tmOk_var 4) hBa.2.2.2.1) tmOk_args_nil)
      refine ⟨hA.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
      · rw [hA.2]; exact ⟨p.m, c.wCur, rfl, hmW, by omega⟩
      · rw [hA.2]; change 5 + 4 + 14 * 2 + (p.m * 120 + 100) ≤ _
        have hmP : p.m ≤ 40 * N := hmLe; linarith only [hmP]
      · rw [hA.2]; change 2 + 6 * 2 + (28 + (p.m + 1) * 65) ≤ _
        have hmP : p.m ≤ 40 * N := hmLe; linarith only [hmP]
      · rw [hA.2] at hp; obtain ⟨_, _, ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'; rcases ha' with ⟨rfl, rfl⟩
        injection hr' with erv _
        have hwf := tvWf_tvWitList c.cfg c.witBits
        exact ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
          le_trans (hma.symm ▸ hBa.2.1) hfr.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e7,
          by rw [Function.update_of_ne (by decide)]; exact e8,
          xPtMemOk_frameAbove (by omega) hfr (hma.symm ▸ hX)⟩,
          by rw [Function.update_self, erv, ← hwf]; rfl⟩
  let twoJ : MiniExpr 14 := .bin .mul (.const 2) (.var 7)
  let offE : MiniExpr 14 := tmIdx (.var 5) twoJ
  let lenE : MiniExpr 14 := tmIdx (.var 5) (.bin .add twoJ (.const 1))
  let wOffE : MiniExpr 14 := .bin .add (.var 4) (slotE 2 3)
  let cEs : List (MiniExpr 14) := [.var 2, .var 7, offE, lenE, .var 9, wOffE, .var 13]
  have hcEsM : argsMemCost cEs ≤ 200 := by
    dsimp only [cEs, twoJ, offE, lenE, wOffE, tmIdx, slotE, argsMemCost, MiniExpr.memCost]; omega
  have hcEsT : argsTimeCost cEs ≤ 100 := by
    dsimp only [cEs, twoJ, offE, lenE, wOffE, tmIdx, slotE, argsTimeCost, MiniExpr.timeCost]; omega
  let d7 := d6 + 2 * N ^ 104 + 300
  obtain ⟨htLt, htNe0, htNe1, hTbl⟩ := hc.hTbls.2 c.jReq (by omega)
  have hShape := (tvAudit_cur_and_shape c.cfg.M (tvDataX c.cfg c.dataBits)
    (tvWitList c.cfg c.witBits) c.stop hStopLt).2 c.jReq (by omega)
  have hRange := tvRangeOk_of_paramsValid hc.hpv hJrLt
  have hRepLt : rep < 2 ^ c.cfg.W := lt_trans (readFieldElem_lt_two_pow _ _ _) hmW
  have hCC : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
    c.s0) (vs := c.vs0) (cs := c.cs0)
    hCert (fun _ _ _ hm hp => by
      obtain ⟨P', j', o', l', xp', wo', r', tbl', xPt', ha', hh⟩ := hp
      exact ⟨P', j', o', l', xp', wo', r', tbl', xPt', ha',
        hh.hW, hh.hv, hh.hj, tvParamsMemOk_mono hm hh.hP, tblMemOk_mono hm hh.hTbl,
        ⟨hh.hX.1, fun i hi => by
          obtain ⟨a, b, e, f⟩ := hh.hX.2 i hi
          exact ⟨lt_of_lt_of_le a hm.1, b, (memMono_getD hm a b).trans e, f⟩⟩,
        hh.hRange, hh.hShape, hh.hwOff, hh.hRep⟩)
    (fun _ _ _ _ _ hm ⟨P', j', o', l', xp', wo', r', v, ha', hr', hv2, hfn⟩ =>
      ⟨P', j', o', l', xp', wo', r', v, ha', hr', hv2, fun tbl xPt hh =>
        hfn tbl xPt ⟨hh.hW, hh.hv, hh.hj, tvParamsMemOk_mono hm hh.hP, tblMemOk_mono hm hh.hTbl,
          ⟨hh.hX.1, fun i hi => by
            obtain ⟨a, b, e, f⟩ := hh.hX.2 i hi
            exact ⟨lt_of_lt_of_le a hm.1, b, (memMono_getD hm a b).trans e, f⟩⟩,
          hh.hRange, hh.hShape, hh.hwOff, hh.hRep⟩⟩)
    (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _, _⟩ => by rw [hr]; rfl)
    (G := G6) (G' := G7) (i := 12) (es := cEs) (Δ := d6) (Δ' := d7)
    (maxE := 2 * N ^ 104) (maxT := 2 * N ^ 104)
    (by dsimp only [d6, d5]; linarith only [hMax, hcEsM, hN2, hN])
    (by dsimp only [d7]; linarith only [hcEsM])
    fun env m ⟨⟨hBa, e7, e8, hX⟩, e13⟩ => by
      have htW := hc.hTbls.1
      have h2j := tmOk_mul (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_const (hcW 2 (by decide))) (tmOk_congr (tmOk_var 7) e7) (by omega)
      have hoA := tmOk_add (tmOk_congr (tmOk_var 5) hBa.2.2.2.2.1) h2j (by omega)
      have hoL := tmOk_load hoA (lt_of_lt_of_le (by omega) hBa.1.1) htNe0
      have hlA := tmOk_add (tmOk_congr (tmOk_var 5) hBa.2.2.2.2.1)
        (tmOk_add h2j (tmOk_const (hcW 1 (by decide))) (by omega)) (by omega)
      have hlL := tmOk_load hlA (lt_of_lt_of_le htLt hBa.1.1) htNe1
      have hwo := tmOk_add (tmOk_congr (tmOk_var 4) hBa.2.2.2.1)
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide)) (by change c.wCur + p.m < 2 ^ c.cfg.W; omega)
      have hA := tmOk_args_cons (tmOk_congr (tmOk_var 2) hBa.2.2.1)
        (tmOk_args_cons (tmOk_congr (tmOk_var 7) e7)
        (tmOk_args_cons hoL (tmOk_args_cons hlL
        (tmOk_args_cons (tmOk_congr (tmOk_var 9) hBa.2.2.2.2.2)
        (tmOk_args_cons hwo (tmOk_args_cons (tmOk_congr (tmOk_var 13) e13) tmOk_args_nil))))))
      have hTblM : TblMemOk c.cfg m (m.getD (c.tblsPtr + 2 * c.jReq) 0)
          (m.getD (c.tblsPtr + (2 * c.jReq + 1)) 0) p.tblEntries (c.ra.2.2.getD c.jReq #[]) := by
        rw [memMono_getD hBa.1 (by omega) htNe0,
          show c.tblsPtr + (2 * c.jReq + 1) = c.tblsPtr + 2 * c.jReq + 1 by omega,
          memMono_getD hBa.1 htLt htNe1]
        exact tblMemOk_mono hBa.1 hTbl
      have hh : TvCertHyps c.cfg c.dataBits m c.P c.jReq
          (m.getD (c.tblsPtr + 2 * c.jReq) 0) (m.getD (c.tblsPtr + (2 * c.jReq + 1)) 0)
          c.xp (c.wCur + p.m) rep (c.ra.2.2.getD c.jReq #[]) xReq :=
        ⟨ha.hW, hc.hv, hJrLt, tvParamsMemOk_mono hBa.1 hc.hP, hTblM, hX, hRange, hShape,
          by omega, hRepLt⟩
      refine ⟨hA.1, ?_, hcmLe, hctLe, fun sa sb rv hma hfr hp => ?_⟩
      · dsimp only [cEs, twoJ, offE, lenE, wOffE, tmIdx]
        rw [hA.2]; exact ⟨_, _, _, _, _, _, _, _, _, rfl, hh⟩
      · dsimp only [cEs, twoJ, offE, lenE, wOffE, tmIdx] at hp
        rw [hA.2] at hp
        obtain ⟨_, _, _, _, _, _, _, v, ha', hr', _, hfn⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'
        rcases ha' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        injection hr' with erv _
        exact ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr, le_trans (hma.symm ▸ hBa.2.1) hfr.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
          by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
          by rw [Function.update_of_ne (by decide)]; exact e8,
          by rw [Function.update_of_ne (by decide)]; exact e13,
          by rw [Function.update_self, erv]; exact hfn _ _ hh⟩
  have hStrC := tmStrideE_cost (K := 14) 2
  have hSStr : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G7)
    (G' := fun env m => G7 env m ∧ env 10 = tvCertStride p) (i := 10) (e := tmStrideE 2)
    (Δ := d7) (Δ' := d7 + 220)
    (by dsimp only [d7, d6, d5]; linarith only [hMax, hStrC.1, hN2, hN])
    (by linarith only [hStrC.1])
    fun env m ⟨hBa, e8, e13, e12⟩ => by
      have hS := tmOk_stride (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) ha
      refine ⟨hS.1, fun sa sb hma hfr => ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
        le_trans (hma.symm ▸ hBa.2.1) hfr.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e8,
        by rw [Function.update_of_ne (by decide)]; exact e13,
        by rw [Function.update_of_ne (by decide)]; exact e12⟩, by rw [Function.update_self, hS.2]⟩⟩
  have hSEnd : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
    (G := fun env m => G7 env m ∧ env 10 = tvCertStride p)
    (G' := fun env m => G7 env m ∧ env 11 = c.wCur + p.m + tvCertStride p) (i := 11)
    (e := .bin .add wOffE (.var 10)) (Δ := d7 + 220) (Δ' := d7 + 270)
    (by dsimp only [wOffE, slotE, MiniExpr.memCost, d7, d6, d5]; linarith only [hMax, hN2, hN])
    (by dsimp only [wOffE, slotE, MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨hBa, e8, e13, e12⟩, e10⟩ => by
      have hwo := tmOk_add (tmOk_congr (tmOk_var 4) hBa.2.2.2.1)
        (tmOk_slot (witBits := c.witBits) hBa.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide)) (by change c.wCur + p.m < 2 ^ c.cfg.W; omega)
      have hA := tmOk_add hwo (tmOk_congr (tmOk_var 10) e10)
        (by change c.wCur + p.m + tvCertStride p < 2 ^ c.cfg.W; omega)
      refine ⟨hA.1, fun sa sb hma hfr => ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
        le_trans (hma.symm ▸ hBa.2.1) hfr.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
        by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e8,
        by rw [Function.update_of_ne (by decide)]; exact e13,
        by rw [Function.update_of_ne (by decide)]; exact e12⟩,
        by rw [Function.update_self, hA.2]; rfl⟩⟩
  let bitE : MiniExpr 14 := .bin .band (.bin .shr (.var 13) (.var 8)) (.const 1)
  let resE : MiniExpr 14 := .bin .band (.bin .band (.var 12) bitE) (tmLeWit (.var 11))
  have hSRes : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
    (G := fun env m => G7 env m ∧ env 11 = c.wCur + p.m + tvCertStride p)
    (G' := fun env _ => env 6 = if tvMode0Spec c.cfg c.dataBits c.witBits then 1 else 0)
    (i := 6) (e := resE) (Δ := d7 + 270) (Δ' := 2 * N ^ 104 + 900000 * N ^ 2)
    (by dsimp only [resE, bitE, tmLeWit, MiniExpr.memCost, d7, d6, d5]
        linarith only [hMax, hN2, hN])
    (by dsimp only [resE, bitE, tmLeWit, MiniExpr.memCost, d7, d6, d5]
        linarith only [hN2, hN])
    fun env m ⟨⟨_, e8, e13, e12⟩, e11⟩ => by
      have hB0 := tmOk_band (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_shr (tmOk_congr (tmOk_var 13) e13) (tmOk_congr (tmOk_var 8) e8))
        (tmOk_const (hcW 1 (by decide)))
      have hR := tmOk_band (tmOk_band (tmOk_congr (tmOk_var 12) e12) hB0)
        (tmOk_leWit (tmOk_congr (tmOk_var 11) e11))
      refine ⟨hR.1, fun _ _ _ _ => ?_⟩
      rw [Function.update_self, hR.2, nat_band_one_eq_testBit, band_01,
        show (if c.wCur + p.m + tvCertStride p ≤ c.cfg.wLen then 1 else 0) =
          if decide (c.wCur + p.m + tvCertStride p ≤ c.cfg.wLen) then 1 else 0 by simp, band_01]
      congr 1
      unfold tvMode0Spec; dsimp only
      rw [show min (p.J - 1) (readFinBE (tvPay c.cfg.M (tvDataX c.cfg c.dataBits)) p.jReqBits 0) =
        c.stop from rfl]
      simp only [tvMode0, tvMode0G, M0Ctx.coord]
      have hw : (tvAudit c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
          (tvParams c.cfg.M) c.stop).2.1 = c.wCur := hc.hwCur.symm
      rw [dif_pos hJrLt, hc.hPay, Bool.true_and, hw]; dsimp only; rw [tvCert_snd]; rfl
  have hTail : MiniStateOk lib
      (seqListMini [tmCall (K := 14) coreOffs.offReadFEWit [slotE 2 3, .var 4] 13,
        tmCall (K := 14) offs.offCert cEs 12,
        tmSet (K := 14) 10 (tmStrideE 2),
        tmSet (K := 14) 11 (.bin .add wOffE (.var 10)),
        tmSet (K := 14) 6 resE])
      c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G5
        (500000 * (c.cfg.M + 2) ^ 2))
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun (env : Fin 14 → ℕ) _ =>
          env 6 = if tvMode0Spec c.cfg c.dataBits c.witBits then 1 else 0)
        (2 * N ^ 104 + 900000 * N ^ 2))
      (2 * N ^ 104 + 50000 * N ^ 2) := by
    unfold seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [resE, bitE, tmLeWit, wOffE, slotE, argsTimeCost, MiniExpr.timeCost]
          linarith only [hcEsT, hStrC.2, hN2, hN])
      (miniStateOk_seq hFE (miniStateOk_seq hCC (miniStateOk_seq hSStr
        (miniStateOk_seq hSEnd (miniStateOk_seq hSRes miniStateOk_nil)))))) he
  unfold m0Active seqListMini
  dsimp only; intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by change 250000 * N ^ 2 + (2 * N ^ 104 + 50000 * N ^ 2) ≤ 2 * N ^ 104 + 300000 * N ^ 2; omega)
    (m0_active_head_ok c hc hC hΔ _ _ _ hTail)) he

theorem tvMode0_execOk {lib certSub : List MiniInstr} {offs : TVMainOffsets}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hM0Pay : MiniSubSpec tvMode0PayOkCode lib offs.offM0Pay cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvMode0PayOkMem cfg.M) (fun _ => tvMode0PayOkTime cfg.M))
    (hCert : MiniSubSpec certSub lib offs.offCert cfg dataBits witBits
      (TvCertPre cfg dataBits) (TvCertPost cfg dataBits witBits)
      (fun _ => tvCertMem cfg.M) (fun _ => tvCertTime cfg.M))
    (hW : TVMainWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvMode0Sub offs) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          tvMode0Pre cfg dataBits witBits s.mem args ∧
          s.mem.length + tvMode0Mem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvMode0Mem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          tvMode0Post cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvMode0Time cfg.M) := by
  set N := cfg.M + 2
  have hM := cfg.hM4
  have hN : 6 ≤ N := by omega
  have hN104 : 2 * 10 ^ 6 * N ^ 2 + 1000 ≤ N ^ 104 := by
    have : 2001000 ≤ N ^ 9 :=
      le_trans (by norm_num : 2001000 ≤ 6 ^ 9) (Nat.pow_le_pow_left hN 9)
    have : 2001000 * N ^ 2 ≤ N ^ 11 := by
      rw [show N ^ 11 = N ^ 9 * N ^ 2 from pow_add N 9 2]; exact Nat.mul_le_mul_right _ this
    have : N ^ 11 ≤ N ^ 104 := tm_pow_le hN (by decide)
    have hN2 : 36 ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hN hN
    omega
  let bM := tvMode0Mem cfg.M - 80
  let bT := tvMode0Time cfg.M - 30
  intro Mut args vs r cs
  refine miniExecBlockOk_mono
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by
      have h80 : 80 ≤ (cfg.M + 2) ^ 104 := le_trans (by omega) hN104
      dsimp only [bM, tvMode0Mem] at h3 ⊢
      generalize (cfg.M + 2) ^ 104 = X at h80 h3 ⊢; omega⟩)
    (fun s s' _ ⟨res, h1, h2, h3, _, h5⟩ =>
      ⟨res, h1, h2, by
        have h80 : 80 ≤ (cfg.M + 2) ^ 104 := le_trans (by omega) hN104
        dsimp only [bM, tvMode0Mem] at h3 ⊢
        generalize (cfg.M + 2) ^ 104 = X at h80 h3 ⊢; omega, by omega, h5⟩)
    (fun _ _ => by
      have h80 : 80 ≤ (cfg.M + 2) ^ 104 := le_trans (by omega) hN104
      dsimp only [bT, tvMode0Time]
      generalize (cfg.M + 2) ^ 104 = X at h80 ⊢; omega)
    (miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 4) (K := 14)
      (fun _ => bM) (fun _ => bT)
      (body := tvMode0Body offs) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (PreMem := tvMode0Pre cfg dataBits witBits) (PostMem := tvMode0Post cfg dataBits witBits)
      (by decide) (fun _ _ ⟨_, _, _, _, ha, _⟩ => by rw [ha]; rfl) ?_ Mut args vs r cs)
  intro Mut0 a0 vs0 cs0 fp orig s0 _ hfpMin horigFp hfps0 hBound hfr0 hpre
  obtain ⟨auditOut, okStop, P, schedOut, rfl, hP, hv, hpv, haW, haU, ha1, haTbl⟩ := hpre
  have horig : orig.mem.length ≤ fp := by omega
  have hMfp : cfg.M < fp := by have := cfg.minAddr_ge; omega
  have hcW : ∀ k, k ≤ 2 → k < 2 ^ cfg.W := fun k hk =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  obtain ⟨-, -, -, -, -, -, -, -, hbLe, -⟩ := tvB_lin hM
  set wCur := orig.mem.getD (auditOut + 1) 0
  set tblsPtr := orig.mem.getD (auditOut + 2) 0
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hs0Max⟩ hcont
  have hs0B : s0.mem.length + 2 * N ^ 104 + 10 ^ 6 * N ^ 2 + 2000 ≤ cfg.maxMem := by
    have hfl := hf0.2.1.1
    have hb : bM = 3 * N ^ 104 - 80 := rfl
    have hN2 : 36 ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hN hN
    rw [hb] at hs0Max
    omega
  let G0 (env : Fin 14 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = auditOut ∧ env 2 = P
  let G1 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G0 env m ∧ env 4 = wCur
  let G2 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ env 5 = tblsPtr
  let G3 (env : Fin 14 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ env 6 = 0
  have hS4 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G0) (G' := G1) (i := 4)
    (e := tmIdx (.var 0) (.const 1)) (Δ := 0) (Δ' := 26)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    fun env m ⟨hm, e0, e2⟩ => by
      have hL := tmOk_load (cfg := cfg) (witBits := witBits) (mem :=
        m) (tmOk_add (tmOk_congr (tmOk_var 0) e0)
        (tmOk_const (hcW 1 (by decide))) (by omega))
        (lt_of_lt_of_le (haU 1 (by decide)).1 hm.1) (haU 1 (by decide)).2
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by dsimp only [tmIdx]
           rw [Function.update_self, hL.2, memMono_getD hm (haU 1 (by decide)).1
          (haU 1 (by decide)).2]⟩⟩
  have hS5 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G1) (G' := G2) (i := 5)
    (e := tmIdx (.var 0) (.const 2)) (Δ := 26) (Δ' := 52)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    fun env m ⟨⟨hm, e0, e2⟩, e4⟩ => by
      have hL := tmOk_load (cfg := cfg) (witBits := witBits) (mem :=
        m) (tmOk_add (tmOk_congr (tmOk_var 0) e0)
        (tmOk_const (hcW 2 (by decide))) (by omega))
        (lt_of_lt_of_le (haU 2 (by decide)).1 hm.1) (haU 2 (by decide)).2
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e4⟩,
        by dsimp only [tmIdx]
           rw [Function.update_self, hL.2, memMono_getD hm (haU 2 (by decide)).1
          (haU 2 (by decide)).2]⟩⟩
  have hS6 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
    Mut0) (dataBits := dataBits)
    (witBits := witBits)
    (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G2) (G' := G3) (i := 6) (e := .const 0)
    (Δ := 52) (Δ' := 64)
    (by dsimp only [MiniExpr.memCost]; exact m0_s0_le _ _ _ _ _ _ _ _ (by decide) hs0B)
    (by dsimp only [MiniExpr.memCost]; exact le_rfl)
    fun env m ⟨⟨⟨hm, e0, e2⟩, e4⟩, e5⟩ => ⟨hcW 0 (by decide), fun sa sb hma hfr =>
      ⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr,
        by rw [Function.update_of_ne (by decide)]; exact e0,
        by rw [Function.update_of_ne (by decide)]; exact e2⟩,
        by rw [Function.update_of_ne (by decide)]; exact e4⟩,
        by rw [Function.update_of_ne (by decide)]; exact e5⟩, by rw [Function.update_self]; rfl⟩⟩
  have hAfter : ∀ xp : ℕ, s0.mem.length ≤ xp → xp + (tvParams cfg.M).b < 2 ^ cfg.W →
      let c : M0Ctx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, auditOut, P, wCur,
        tblsPtr, xp⟩
      MiniStateOk lib (seqListMini [tmCall (K := 14) offs.offM0Pay [.var 2] 12,
        tmIf (K := 14) (.var 12) [] (m0Active offs), tmRet (K := 14) (.var 6)]) cfg dataBits witBits
        (TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0 (fun env m => c.Base env m ∧ env 6 = 0)
          (100 + 52 * N))
        (fun s' => ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
          MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
          s'.mem.length ≤ s0.mem.length + bM ∧
          tvMode0Post cfg dataBits witBits orig.mem [auditOut, okStop, P, schedOut] s'.mem res)
        (bT - 60) := by
    intro xp hxp0 hxpW
    let c : M0Ctx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, auditOut, P, wCur,
      tblsPtr, xp⟩
    have hCP : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := fp) (s0 := s0) (vs :=
      vs0) (cs := cs0) hM0Pay
      (fun _ _ _ hm ⟨Q, ha, hQ, hv'⟩ => ⟨Q, ha, tvParamsMemOk_mono hm hQ, hv'⟩)
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, hr⟩ => by rw [hr]; rfl)
      (G := fun env m => c.Base env m ∧ env 6 = 0)
      (G' := fun env m => c.Base env m ∧ env 6 = 0 ∧
        env 12 = if tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
      (i := 12) (es := [.var 2]) (Δ := 100 + 52 * N) (Δ' := 130 + 760 * N)
      (maxE := tvMode0PayOkMem cfg.M) (maxT := tvMode0PayOkTime cfg.M)
      (by dsimp only [argsMemCost, MiniExpr.memCost, tvMode0PayOkMem]; rw [pow_one]
          have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
          have hz : 0 ≤ N ^ 104 := Nat.zero_le _
          have hNeq : N = cfg.M + 2 := rfl
          linarith only [hs0B, hN2, hN, hz, hNeq])
      (by dsimp only [argsMemCost, MiniExpr.memCost, tvMode0PayOkMem]; rw [pow_one]
          have hNeq : N = cfg.M + 2 := rfl
          linarith only [hN, hNeq])
      fun env m ⟨hBa, e6⟩ => ⟨⟨trivial, trivial⟩,
        ⟨P, by simp [evalArgs, MiniExpr.eval, hBa.2.2.1]; rfl, tvParamsMemOk_mono hBa.1 hP, hv⟩,
        le_rfl, le_rfl, fun sa sb rv hma hfr ⟨_, _, hr⟩ => by
          injection hr with erv _
          exact ⟨⟨memMono_stepFrame horig (hma.symm ▸ hBa.1) hfr,
            le_trans (hma.symm ▸ hBa.2.1) hfr.1,
            by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.1,
            by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.1,
            by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.1,
            by rw [Function.update_of_ne (by decide)]; exact hBa.2.2.2.2.2⟩,
            by rw [Function.update_of_ne (by decide)]; exact e6,
            by rw [Function.update_self, erv]; rfl⟩⟩
    let dFin := 2 * N ^ 104 + 900000 * N ^ 2
    have hIf : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := c.cfg) (Mut :=
      c.Mut) (dataBits := dataBits)
      (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
      (G := fun env m => c.Base env m ∧ env 6 = 0 ∧
        env 12 = if tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) then 1 else 0)
      (G0 := fun env _ => env 6 = if tvMode0Spec cfg dataBits witBits then 1 else 0)
      (G1 := fun env m => c.Base env m ∧
        tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true)
      (G' := fun env _ => env 6 = if tvMode0Spec cfg dataBits witBits then 1 else 0)
      (cE := .var 12) (Δ := 130 + 760 * N) (Δ0 := 140 + 760 * N) (Δ' := dFin) (b0 := 0)
      (b1 := 2 * N ^ 104 + 300000 * N ^ 2)
      (by dsimp only [MiniExpr.memCost]
          have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
          have hz : 0 ≤ N ^ 104 := Nat.zero_le _
          linarith only [hs0B, hN2, hN, hz])
      (by dsimp only [MiniExpr.memCost]; linarith only)
      (by dsimp only [dFin, c]
          have hN2 : 36 ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hN hN
          linarith only [hs0B, hN2])
      (fun env m ⟨hBa, e6, e12⟩ => ⟨trivial, fun hev _ _ => by
        have hpf : tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = false := by
          change env 12 = 0 at hev; rw [e12] at hev
          cases h : tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;> simp [h] at hev ⊢
        rw [e6]; unfold tvMode0Spec
        simp only [tvMode0, tvMode0G]
        by_cases hlt : readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) (tvParams cfg.M).jReqBits 0 <
            (tvParams cfg.M).J <;> simp [hlt, hpf],
        fun hev m' hmm => by
          have hpt : tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true := by
            change env 12 ≠ 0 at hev; rw [e12] at hev
            cases h : tvMode0PayOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;>
              simp [h] at hev ⊢
          exact ⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩, hpt⟩⟩)
      (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h)
        (by dsimp only [dFin]
            have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
            have hz : 0 ≤ N ^ 104 := Nat.zero_le _
            linarith only [hN2, hN, hz]))
        (fun _ h => h) le_rfl miniStateOk_nil)
      (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hBa, hpt⟩ hcont' =>
        m0_active_ok (lib := lib) (offs := offs) c
          ⟨hW, hv, hpv, horigFp, hfps0, hxp0, hxpW, hMfp, hP, ha1, haTbl, hpt, hs0B⟩
          (Δ0 := 140 + 760 * N) hC hCert
          (by dsimp only [c]; have hNeq : N = cfg.M + 2 := rfl; linarith only [hN, hNeq])
          hext' hc' hrel' hlen' hpc'
          ⟨hf', hBa⟩ hcont')
    have hRet : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_returnExpr_shrink (lib := lib) (cfg :=
      cfg) (Mut := c.Mut)
      (OrigMut := Mut0) (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 14) (s0 := s0)
      (vs := vs0) (cs := cs0) (e := .var 6)
      (P := TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
        (fun env _ => env 6 = if tvMode0Spec cfg dataBits witBits then 1 else 0) dFin)
      (envOf := readEnv fp 14) (Δ := dFin) (PostMem := tvMode0Post cfg dataBits witBits)
      (args := [auditOut, okStop, P, schedOut]) (fun _ h => Or.inl h) hBound
      (fun s hs => ⟨hs.1, trivial, by
        have := hs.1.2.2; dsimp only [dFin, MiniExpr.memCost]; omega⟩)
      (fun s _ hs _ _ => ⟨auditOut, okStop, P, schedOut, rfl, congrArg (fun v => [v]) hs.2⟩)
    unfold seqListMini
    dsimp only; intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun (s' : MiniState) ⟨res, h1, h2, h3, h4⟩ => ⟨res, h1, h2, by
        dsimp only [dFin, MiniExpr.memCost] at h3
        have hb : bM = 3 * N ^ 104 - 80 := rfl; rw [hb]
        omega, h4⟩)
      (by dsimp only [argsTimeCost, MiniExpr.timeCost, tvMode0PayOkTime]
          rw [pow_one, Nat.zero_max]
          have hb : bT = 3 * N ^ 104 - 30 := rfl; rw [hb]
          have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
          omega)
      (miniStateOk_seq hCP (miniStateOk_seq hIf (miniStateOk_seq hRet miniStateOk_nil)))) he
  let PostFin (s' : MiniState) : Prop :=
    ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bM ∧
      tvMode0Post cfg dataBits witBits orig.mem [auditOut, okStop, P, schedOut] s'.mem res
  have hAl : MiniStateOk lib (seqMini (tmAlloc (K := 14) 9 (slotE 2 7))
      (seqListMini [tmCall (K := 14) offs.offM0Pay [.var 2] 12,
        tmIf (K := 14) (.var 12) [] (m0Active offs), tmRet (K := 14) (.var 6)]))
      cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G3 64) PostFin (bT - 40) := by
    intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [slotE, MiniExpr.timeCost]
          have hb : bT = 3 * N ^ 104 - 30 := rfl; rw [hb]; omega)
      (miniStateOk_seq
        (FieldSubroutines.miniStateOk_allocSet (lib := lib) (cfg := cfg) (Mut := Mut0)
          (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 14) (s0 := s0) (vs := vs0)
          (cs := cs0) (i := 9) (nE := slotE 2 7)
          (P := TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G3 64)
          (Q := fun s => ∃ xp, s0.mem.length ≤ xp ∧ xp + (tvParams cfg.M).b < 2 ^ cfg.W ∧
            TmInv cfg (fun a => Mut0 a ∨ (xp ≤ a ∧ a < xp + (tvParams cfg.M).b))
              dataBits witBits fp s0 vs0 cs0
              (fun env m => MemMono cfg.M orig.mem m ∧ xp + (tvParams cfg.M).b ≤ m.length ∧
                env 2 = P ∧ env 4 = wCur ∧ env 5 = tblsPtr ∧ env 9 = xp ∧ env 6 = 0)
              (100 + 52 * N) s)
          (envOf := readEnv fp 14) (Δ := 64)
          (fun s ⟨hf', ⟨⟨⟨hm, _, e2⟩, _⟩, _⟩, _⟩ => by
            have hB0 := tmOk_slot (witBits := witBits) e2 (tvParamsMemOk_mono hm hP) (i := 7)
              (by decide)
            refine ⟨hf', hB0.1, ?_⟩
            rw [hB0.2]; dsimp only [slotE, MiniExpr.memCost]
            change s.mem.length + (8 + 2 + 2 + 2) + (tvParams cfg.M).b + 16 ≤ cfg.maxMem
            have h1 := hf'.2.2
            have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
            have hz : 0 ≤ N ^ 104 := Nat.zero_le _
            have hNeq : N = cfg.M + 2 := rfl
            linarith only [h1, hs0B, hbLe, hN2, hN, hz, hNeq])
          (fun s s' xp ⟨hf', ⟨⟨⟨hm, _, e2⟩, e4⟩, e5⟩, e6⟩ => by
            dsimp only
            intro hxpS hs'Len hf'' _
            have hB0 := tmOk_slot (witBits := witBits) e2 (tvParamsMemOk_mono hm hP) (i := 7)
              (by decide)
            have hev : (slotE (K := 14) 2 7).eval cfg witBits s.mem (readEnv fp 14 s) =
                (tvParams cfg.M).b := hB0.2
            rw [hev] at hs'Len hf''
            have heq := miniFrameOk_readEnv_eq hf''.1
            have hxp0 : s0.mem.length ≤ xp := le_trans hf'.2.1.1 hxpS
            have hxpW : xp + (tvParams cfg.M).b < 2 ^ cfg.W := by
              have h1 := hf''.2.2; dsimp only [slotE, MiniExpr.memCost] at h1
              have hN2 : 6 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hN
              have hz : 0 ≤ N ^ 104 := Nat.zero_le _
              have hNeq : N = cfg.M + 2 := rfl
              exact lt_of_lt_of_le (by linarith only [h1, hs'Len, hs0B, hbLe, hN, hNeq, hN2, hz])
                cfg.hMaxW.le
            have hfr' : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 14) s0 s' := hf''.2.1
            have hm' : MemMono cfg.M orig.mem s'.mem :=
              memMono_stepFrame horig (memMono_of_frameFalse hfr0) hfr'
            refine ⟨xp, hxp0, hxpW,
              ⟨by rw [heq]; exact hf''.1, hf''.2.1,
                by have h1 := hf''.2.2
                   dsimp only [slotE, MiniExpr.memCost] at h1
                   have hNeq : N = cfg.M + 2 := rfl
                   linarith only [h1, hbLe, hN, hNeq]⟩,
              hm', by omega,
              by rw [heq, Function.update_of_ne (by decide)]; exact e2,
              by rw [heq, Function.update_of_ne (by decide)]; exact e4,
              by rw [heq, Function.update_of_ne (by decide)]; exact e5,
              by rw [heq, Function.update_self],
              by rw [heq, Function.update_of_ne (by decide)]; exact e6⟩))
        (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨xp, hxp0, hxpW, hs⟩ hcont' =>
          hAfter xp hxp0 hxpW hext' hc' hrel' hlen' hpc'
            ⟨hs.1, ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.1⟩, hs.2.2.2.2.2.2.2⟩ hcont'))) he
  have hAll : MiniStateOk lib (tvMode0Body offs) cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G0 0) PostFin bT := by
    unfold tvMode0Body seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [tmIdx, MiniExpr.timeCost, slotE]
          have hb : bT = 3 * N ^ 104 - 30 := rfl; rw [hb]; omega)
      (miniStateOk_seq hS4 (miniStateOk_seq hS5 (miniStateOk_seq hS6 hAl)))) he
  have heq := miniFrameOk_readEnv_eq hf0.1
  exact hAll hext hc hrel hlen hpc
    ⟨by rw [heq]; exact hf0,
      ⟨memMono_stepFrame horig (memMono_of_frameFalse hfr0) hf0.2.1,
        by rw [heq]; rfl, by rw [heq]; rfl⟩⟩ hcont

end Mode0


end Superlinear.ComputationBridge.TransferMode
