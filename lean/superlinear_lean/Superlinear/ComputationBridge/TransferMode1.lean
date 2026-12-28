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

section Mode1

attribute [local irreducible] natRoot200 Nat.clog t5Schedule findIrredF2 readBigEndian
  readFieldElem checkT3MajorityCert findCommonRows extractDiagJobs diagHWithOracle tvAudit
  tvParamsValid

def tvMode1Spec (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) : Bool :=
  let p := tvParams cfg.M
  let x := tvDataX cfg dataBits
  let w := tvWitList cfg witBits
  let ra := tvAudit cfg.M x w p (p.J - 1)
  let rm := tvMode1 cfg.M x w p ra.2.1 ra.2.2
  rm.1 && decide (rm.2 ≤ cfg.wLen)

def tvMode1Pre (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (m args : List ℕ) : Prop :=
  ∃ jobsPtr auditOut okStop P schedOut, args = [jobsPtr, auditOut, okStop, P, schedOut] ∧
    JobsMemOk cfg m jobsPtr (natRoot200 cfg.M)
      (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))) ∧
    TVParamsMemOk cfg m P (tvParams cfg.M) ∧
    tvValid cfg.M (tvParams cfg.M) ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    let p := tvParams cfg.M
    let ra := tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) p (p.J - 1)
    auditOut + 3 < 2 ^ cfg.W ∧
    (∀ u, u < 3 → auditOut + u < m.length ∧ auditOut + u ≠ cfg.M) ∧
    m.getD (auditOut + 1) 0 = ra.2.1 ∧
    StoredTblsMemOk cfg m (m.getD (auditOut + 2) 0) (p.J - 1 + 1) p.tblEntries ra.2.2

def tvMode1Post (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (_ args _ res : List ℕ) : Prop :=
  ∃ jobsPtr auditOut okStop P schedOut, args = [jobsPtr, auditOut, okStop, P, schedOut] ∧
    res = [if tvMode1Spec cfg dataBits witBits then 1 else 0]

/-- Locals (`K = 18`): `0: jobsPtr`, `1: auditOut`, `2: okStop`, `3: P`, `4: schedOut`,
`5: cur`, `6: tblsPtr`, `7: nJobs`, `8: k`, `9: xJobPtr`, `10: ansPtr`, `11: ok`,
`12: i`, `13: base`, `14: j`, `15: rep`, `16: stride`, `17: res` (and `ctx` in `14` after loop,
allocated into `14` up front — wait: keep `ctx` in local `2` overwriting unused `okStop`!). -/
def m1CopyLoop : List MiniInstr :=
  tmWhile (K := 18) (.bin .lt (.var 14) (.var 8))
    (seqListMini
      [tmStore (K := 18) (.bin .add (.var 9) (.var 14)) (tmIdx (.var 13) (.var 14)),
       tmSet (K := 18) 14 (.bin .add (.var 14) (.const 1))])

def m1JobActive (offs : TVMainOffsets) : List MiniInstr :=
  let jm1 : MiniExpr 18 := .bin .sub (slotE 3 9) (.const 1)
  let twoJ : MiniExpr 18 := .bin .mul (.const 2) jm1
  let offE : MiniExpr 18 := tmIdx (.var 6) twoJ
  let lenE : MiniExpr 18 := tmIdx (.var 6) (.bin .add twoJ (.const 1))
  let wOffE : MiniExpr 18 := .bin .add (.var 5) (slotE 3 3)
  seqListMini
    [tmSet (K := 18) 14 (.const 0),
     m1CopyLoop,
     tmCall (K := 18) coreOffs.offReadFEWit [slotE 3 3, .var 5] 15,
     tmCall (K := 18) offs.offCert [.var 3, jm1, offE, lenE, .var 9, wOffE, .var 15] 11,
     tmStore (K := 18) (.bin .add (.var 10) (.var 12)) (.bin .band (.var 15) (.const 1)),
     tmSet (K := 18) 5 (.bin .add wOffE (.var 16))]

def m1OuterBody (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [tmIf (K := 18) (.var 11) [] (m1JobActive offs),
     tmSet (K := 18) 13 (.bin .add (.var 13) (.var 8)),
     tmSet (K := 18) 12 (.bin .add (.var 12) (.const 1))]

def m1Finish (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [tmStore (K := 18) (.var 2) (.var 8),
     tmStore (K := 18) (.bin .add (.var 2) (.const 1)) (.var 0),
     tmStore (K := 18) (.bin .add (.var 2) (.const 2)) (.var 10),
     tmCall (K := 18) offs.offDiagH [.dataLen, .const 1, .var 2] 15,
     tmSet (K := 18) 17 (.bin .band (.var 15) (tmLeWit (.var 5)))]

def tvMode1Body (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [tmSet (K := 18) 5 (tmIdx (.var 1) (.const 1)),
     tmSet (K := 18) 6 (tmIdx (.var 1) (.const 2)),
     tmSet (K := 18) 7 (.load (.var 0)),
     tmSet (K := 18) 8 (slotE 3 1),
     tmSet (K := 18) 16 (tmStrideE 3),
     tmSet (K := 18) 17 (.const 0),
     tmAlloc (K := 18) 9 (.bin .add (.bin .add (slotE 3 7) (.var 7)) (.const 3)),
     tmSet (K := 18) 10 (.bin .add (.var 9) (slotE 3 7)),
     tmSet (K := 18) 2 (.bin .add (.var 10) (.var 7)),
     tmSet (K := 18) 11 (.const 1),
     tmSet (K := 18) 12 (.const 0),
     tmSet (K := 18) 13 (.bin .add (.var 0) (.const 1)),
     tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs),
     tmIf (K := 18) (.var 11) [] (m1Finish offs),
     tmRet (K := 18) (.var 17)]

def tvMode1Sub (offs : TVMainOffsets) : List MiniInstr :=
  seqMini (allocFrameProg 5 18) (tvMode1Body offs)

def tvMode1Mem (M : ℕ) : ℕ := 2 * (M + 2) ^ 500
def tvMode1Time (M : ℕ) : ℕ := 2 * (M + 2) ^ 500

private structure M1Ctx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut0 : ℕ → Prop
  vs0 : List ℕ
  cs0 : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  jobsPtr : ℕ
  P : ℕ
  w0 : ℕ
  tblsPtr : ℕ
  xp : ℕ
  ap : ℕ
  cp : ℕ

private def M1Ctx.k (c : M1Ctx) : ℕ := natRoot200 c.cfg.M

private def M1Ctx.jobs (c : M1Ctx) : List (Fin (natRoot200 c.cfg.M) → Bool) :=
  extractDiagJobs c.cfg.M (fun j => c.dataBits (1 + j.1))

private def M1Ctx.ra (c : M1Ctx) : Bool × ℕ × Array (Array (Array Bool)) :=
  tvAudit c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits) (tvParams c.cfg.M)
    ((tvParams c.cfg.M).J - 1)

private def M1Ctx.pref (c : M1Ctx) (i : ℕ) :
    Bool × ℕ × List ((Fin (natRoot200 c.cfg.M) → Bool) × Bool) :=
  (c.jobs.take i).foldl
    (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
      (tvParams c.cfg.M) c.ra.2.2)
    (true, c.w0, [])

private def M1Ctx.Mut (c : M1Ctx) : ℕ → Prop :=
  fun a => c.Mut0 a ∨ (c.xp ≤ a ∧ a < c.xp + ((tvParams c.cfg.M).b + c.jobs.length + 3))

private def M1Ctx.Base (c : M1Ctx) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
  MemMono c.cfg.M c.orig.mem m ∧ c.cp + 3 ≤ m.length ∧
  env 0 = c.jobsPtr ∧ env 2 = c.cp ∧ env 3 = c.P ∧ env 6 = c.tblsPtr ∧
  env 7 = c.jobs.length ∧ env 8 = c.k ∧ env 9 = c.xp ∧ env 10 = c.ap ∧
  env 16 = tvCertStride (tvParams c.cfg.M) ∧ env 17 = 0

private def M1Ctx.TailZero (c : M1Ctx) (m : List ℕ) : Prop :=
  ∀ idx, c.k ≤ idx → idx < (tvParams c.cfg.M).b → m.getD (c.xp + idx) 0 = 0

private def M1Ctx.AnsOk (c : M1Ctx) (m : List ℕ) (i : ℕ) : Prop :=
  (c.pref i).1 = true →
    ∀ t, t < i → m.getD (c.ap + t) 0 =
      if ((c.pref i).2.2.getD t (fun _ => false, false)).2 then 1 else 0

private structure M1Ok (c : M1Ctx) : Prop where
  hW : TVMainWidth c.cfg
  hv : tvValid c.cfg.M (tvParams c.cfg.M)
  hpv : tvParamsValid c.cfg.M (tvDataX c.cfg c.dataBits) (tvParams c.cfg.M) = true
  horig : c.orig.mem.length + 2 = c.fp
  hfps0 : c.fp + 18 ≤ c.s0.mem.length
  hMfp : c.cfg.M < c.fp
  hxp0 : c.s0.mem.length ≤ c.xp
  hxa : c.ap = c.xp + (tvParams c.cfg.M).b
  hac : c.cp = c.ap + c.jobs.length
  hcpW : c.cp + 3 < 2 ^ c.cfg.W
  hJ : JobsMemOk c.cfg c.orig.mem c.jobsPtr c.k c.jobs
  hP : TVParamsMemOk c.cfg c.orig.mem c.P (tvParams c.cfg.M)
  hw0 : c.w0 = c.ra.2.1
  hTbls : StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr ((tvParams c.cfg.M).J - 1 + 1)
    (tvParams c.cfg.M).tblEntries c.ra.2.2
  hMax : c.s0.mem.length + 2 * (c.cfg.M + 2) ^ 500 - 200 ≤ c.cfg.maxMem

private theorem m1_base_frame {c : M1Ctx} (hc : M1Ok c) {env : Fin 18 → ℕ} {sa sb : MiniState}
    (hBa : c.Base env sa.mem) (hfr : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) sa sb) :
    c.Base env sb.mem :=
  ⟨memMono_stepFrame (by have := hc.horig; omega) hBa.1 hfr, le_trans hBa.2.1 hfr.1, hBa.2.2⟩

private theorem m1_base_upd {c : M1Ctx} {env : Fin 18 → ℕ} {m : List ℕ} {i : Fin 18} {v : ℕ}
    (h : c.Base env m)
    (hi : i.1 = 5 ∨ i.1 = 11 ∨ i.1 = 12 ∨ i.1 = 13 ∨ i.1 = 14 ∨ i.1 = 15) :
    c.Base (Function.update env i v) m := by
  obtain ⟨a, b, c0, c2, c3, c6, c7, c8, c9, c10, c16, c17⟩ := h
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Function.update_of_ne (fun he => by cases he; omega)]; assumption)

private theorem m1_tail_frame {c : M1Ctx} (hc : M1Ok c) {sa sb : MiniState}
    (hlen : c.cp + 3 ≤ sa.mem.length)
    (hfr : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) sa sb)
    (ht : c.TailZero sa.mem) : c.TailZero sb.mem := by
  intro idx h1 h2
  have := hc.hfps0; have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hMfp
  have hg := hfr.2 (c.xp + idx) (by omega) (by omega) (by omega)
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact ht idx h1 h2

private theorem m1_ans_frame {c : M1Ctx} (hc : M1Ok c) {i : ℕ} (hi : i ≤ c.jobs.length)
    {sa sb : MiniState} (hlen : c.cp + 3 ≤ sa.mem.length)
    (hfr : MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 18) sa sb)
    (ha : c.AnsOk sa.mem i) : c.AnsOk sb.mem i := by
  intro hok t ht
  have := hc.hfps0; have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hMfp
  have hg := hfr.2 (c.ap + t) (by omega) (by omega) (by omega)
  rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]; exact ha hok t ht

private theorem m1_pow_aux {N : ℕ} (hN : 6 ≤ N) :
    10 ^ 6 * N ^ 2 ≤ N ^ 104 ∧ 10 * N ^ 106 + N ^ 500 ≤ 2 * N ^ 500 - 1000 ∧
    10000 ≤ N ^ 10 := by
  have h1 : 10 ^ 6 ≤ N ^ 8 := le_trans (by norm_num : 10 ^ 6 ≤ 6 ^ 8) (Nat.pow_le_pow_left hN 8)
  have h2 : 10 ^ 6 * N ^ 2 ≤ N ^ 10 := by
    rw [show N ^ 10 = N ^ 8 * N ^ 2 from pow_add N 8 2]; exact Nat.mul_le_mul_right _ h1
  have h3 : N ^ 10 ≤ N ^ 104 := tm_pow_le hN (by decide)
  have h4 : 6 * N ^ 106 ≤ N ^ 107 := tm_pow_step hN 106
  have h5 : 6 * N ^ 107 ≤ N ^ 108 := tm_pow_step hN 107
  have h6 : N ^ 108 ≤ N ^ 500 := tm_pow_le hN (by decide)
  have h6' : N ^ 104 ≤ N ^ 500 := tm_pow_le hN (by decide)
  have h7 : 10000 ≤ N ^ 10 :=
    le_trans (by norm_num : 10000 ≤ 6 ^ 10) (Nat.pow_le_pow_left hN 10)
  omega

private theorem m1_bud_aux (s a b X c m : ℕ) (h1 : a ≤ b) (h2 : b ≤ X) (hc : c ≤ X)
    (h3 : s + 2 * X - c ≤ m) : s + a ≤ m := by omega

private theorem m1_sb_aux (s n X c m : ℕ) (h1 : 10 * n ≤ X) (hc : c ≤ n)
    (h2 : s + 2 * X - c ≤ m) : s + n ≤ m := by omega

private theorem m1_ret_mem_aux (s l X m : ℕ) (h1 : l ≤ s + (2 * X - 400))
    (h2 : s + 2 * X - 100 ≤ m) (hX : 400 ≤ X) : l + 8 + 12 ≤ m := by omega

private theorem m1_ret_fin_aux (s l X : ℕ) (h1 : l ≤ s + (2 * X - 400) + 12)
    (hX : 400 ≤ X) : l ≤ s + (2 * X - 100) := by omega

private theorem m1_ret_time_aux (t X : ℕ) (h1 : t ≤ 2 * X - 400)
    (hX : 400 ≤ X) : 1 + 5 + (1 + 5 + (4 + 1 + 1 + 5 + (t + 6))) ≤ 2 * X - 300 := by omega

private theorem m1_10k_aux {N : ℕ} (hN : 6 ≤ N) (hP3 : 10000 ≤ N ^ 10) :
    10000 * N + 200 ≤ N ^ 104 := by
  have h11 : 10000 * N ≤ N ^ 11 := by
    rw [show N ^ 11 = N ^ 10 * N from pow_succ N 10]; exact Nat.mul_le_mul_right _ hP3
  have h104 : N ^ 11 ≤ N ^ 104 := tm_pow_le hN (by decide)
  have hs : 6 * N ^ 11 ≤ N ^ 12 := tm_pow_step hN 11
  have h12 : N ^ 12 ≤ N ^ 104 := tm_pow_le hN (by decide)
  omega

private theorem m1_step_bud_aux (N i stM : ℕ) (h1 : 10000 * N + 200 ≤ N ^ 104)
    (h2 : stM = 3 * N ^ 104) :
    (1000 * N + i * stM + 18 + 2 * N ^ 104 + 10000 * N + 20) + 100 ≤
      1000 * N + (i + 1) * stM := by
  rw [Nat.add_mul, Nat.one_mul, h2]; omega

private theorem m1_step_inc_aux (N i stM : ℕ) (h1 : 10000 * N + 200 ≤ N ^ 104)
    (h2 : stM = 3 * N ^ 104) :
    (1000 * N + i * stM + 18 + 2 * N ^ 104 + 10000 * N + 20 + 30) + (8 + 2 + 2) + 10 ≤
      1000 * N + (i + 1) * stM := by
  rw [Nat.add_mul, Nat.one_mul, h2]; omega

private theorem m1_d0_le_aux (N i stM : ℕ) (h1 : 10000 * N + 200 ≤ N ^ 104)
    (h2 : stM = 3 * N ^ 104) (h3 : i + 1 ≤ N) :
    1000 * N + i * stM + 18 + 8 ≤ N * stM := by
  have hm : (i + 1) * stM ≤ N * stM := Nat.mul_le_mul_right stM h3
  rw [Nat.add_mul, Nat.one_mul, h2] at hm; rw [h2]; omega

private theorem m1_outer_t_aux (N stT : ℕ) (h1 : 10000 * N + 200 ≤ N ^ 104)
    (h2 : stT = 3 * N ^ 104) :
    4 + (2 * N ^ 104 + 5000 * N) + 2 + (4 + 4 + 1 + 5 + (4 + 1 + 1 + 5 + 0)) ≤ stT := by
  rw [h2]; omega

private theorem m1_fin_mem_aux (s dA X6 X5 m : ℕ) (h1 : dA ≤ X6)
    (h2 : 10 * X6 + X5 ≤ 2 * X5 - 1000) (h3 : s + 2 * X5 - 200 ≤ m) (h4 : 1000 ≤ X5) :
    (s + dA + X5 + 200 ≤ m ∧ dA + 200 + X5 ≤ 2 * X5 - 400) ∧ s + (2 * X5 - 400) + 4 ≤ m := by
  omega

private theorem m1_spec_true (c : M1Ctx) (hw0 : c.w0 = c.ra.2.1)
    (hok : (c.pref c.jobs.length).1 = true) :
    (diagHWithOracle (tvQOracle (tvMainJobCerts c.cfg c.dataBits c.witBits)) c.cfg.M
        (fun j : Fin (c.cfg.M / 2) => c.dataBits (1 + j.1)) &&
      decide ((c.pref c.jobs.length).2.1 ≤ c.cfg.wLen)) =
      tvMode1Spec c.cfg c.dataBits c.witBits := by
  have hpe : c.pref c.jobs.length =
      (extractDiagJobs c.cfg.M (tvPay c.cfg.M (tvDataX c.cfg c.dataBits))).foldl
        (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
          (tvParams c.cfg.M) c.ra.2.2) (true, c.w0, []) := by
    dsimp only [M1Ctx.pref]; rw [List.take_length]; congr 1
    dsimp only [M1Ctx.jobs]; rw [tvPay_tvDataX]
  have hra : tvAudit c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
      (tvParams c.cfg.M) ((tvParams c.cfg.M).J - 1) = c.ra := rfl
  have hjc : tvMainJobCerts c.cfg c.dataBits c.witBits = (c.pref c.jobs.length).2.2 := by
    dsimp only [tvMainJobCerts, tvMainAudit]; rw [hpe, hw0]; rfl
  unfold tvMode1Spec; dsimp only; rw [tvMode1_eq]; dsimp only
  rw [hra, ← hw0, ← hpe, hok, Bool.true_and, tvPay_tvDataX, hjc]

private theorem m1_spec_false (c : M1Ctx) (hw0 : c.w0 = c.ra.2.1)
    (hf : (c.pref c.jobs.length).1 = false) :
    false = tvMode1Spec c.cfg c.dataBits c.witBits := by
  have hpe : c.pref c.jobs.length =
      (extractDiagJobs c.cfg.M (tvPay c.cfg.M (tvDataX c.cfg c.dataBits))).foldl
        (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
          (tvParams c.cfg.M) c.ra.2.2) (true, c.w0, []) := by
    dsimp only [M1Ctx.pref]; rw [List.take_length]; congr 1
    dsimp only [M1Ctx.jobs]; rw [tvPay_tvDataX]
  have hra : tvAudit c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
      (tvParams c.cfg.M) ((tvParams c.cfg.M).J - 1) = c.ra := rfl
  unfold tvMode1Spec; dsimp only; rw [tvMode1_eq]; dsimp only
  rw [hra, ← hw0, ← hpe, hf, Bool.false_and, Bool.false_and]

private theorem m1_lp_end_aux (a b X6 X5 : ℕ) (h1 : a ≤ b) (h2 : b ≤ X6)
    (h3 : 10 * X6 + X5 ≤ 2 * X5 - 1000) (h4 : 1000 ≤ X5) :
    a + (4 + (X5 + 200) + 2) ≤ 2 * X5 - 400 := by omega

private theorem m1_if_le_aux (dA X5 : ℕ) (h1 : dA + 200 + X5 ≤ 2 * X5 - 400) :
    dA ≤ 2 * X5 - 400 := by omega

private theorem m1_if_mem_aux (s x X5 m : ℕ)
    (h1 : s + (x + 26) + X5 + 200 ≤ m) : s + (x + 18) + 8 + 12 ≤ m := by omega

private theorem m1_loop_bnd_ok (jl M N stM : ℕ) (hMN : M + 2 = N) (hst : stM = 3 * N ^ 104)
    (hJL : jl ≤ M) (h10k : 10000 * N + 200 ≤ N ^ 104)
    (h105 : 4 * N ^ 105 ≤ N ^ 106) (hP2 : 10 * N ^ 106 + N ^ 500 ≤ 2 * N ^ 500 - 1000)
    (h1000 : 1000 ≤ N ^ 500) :
    (jl + 1) * (9 + 3 * (M + 2) ^ 104 + 2) + (4 + (N ^ 500 + 200) + 2) ≤ 2 * N ^ 500 - 400 := by
  have h104 : (M + 2) ^ 104 = N ^ 104 := congrArg (· ^ 104) hMN
  rw [h104, ← hst]
  have h1 : (jl + 1) * (9 + stM + 2) ≤ N * (4 * N ^ 104) :=
    Nat.mul_le_mul (by omega) (by rw [hst]; linarith only [h10k])
  have h2 : N * (4 * N ^ 104) = 4 * N ^ 105 := by rw [Nat.mul_left_comm, ← pow_succ']
  exact m1_lp_end_aux _ _ (N ^ 106) (N ^ 500) (le_trans h1 h2.le) h105 hP2 h1000

private theorem tm_seqMini_assoc (a b c : List MiniInstr) :
    seqMini (seqMini a b) c = seqMini a (seqMini b c) := by
  simp [seqMini, shiftMiniBlock, List.append_assoc, List.map_append, List.map_map,
    Function.comp_def, shiftMiniLocal_add]

private theorem tm_seqMini_nil_right (a : List MiniInstr) : seqMini a [] = a := by
  simp [seqMini, shiftMiniBlock]

private theorem m1_copy_ok {lib : List MiniInstr} (c : M1Ctx) (hc : M1Ok c) {i cur ok Δ0 : ℕ}
    (hi : i < c.jobs.length)
    (hB : c.s0.mem.length + Δ0 + c.k * 80 + 40 ≤ c.cfg.maxMem) :
    let Inv (j : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = ok ∧ env 12 = i ∧
      env 13 = c.jobsPtr + 1 + i * c.k ∧ env 14 = j ∧
      ∀ t (_ht : t < j) (htk : t < c.k),
        m.getD (c.xp + t) 0 = if (c.jobs[i]'hi) ⟨t, htk⟩ then 1 else 0
    MiniStateOk lib m1CopyLoop c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv 0) Δ0)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv c.k) (Δ0 + c.k * 80 + 18))
      ((c.k + 1) * 42) := by
  have hkb : c.k ≤ (tvParams c.cfg.M).b := tvParams_k_le_b c.cfg.M
  have hJMW : c.jobsPtr + 1 + c.jobs.length * c.k < 2 ^ c.cfg.W := hc.hJ.2.2.2.2.1
  have hJMl : c.jobsPtr + 1 + c.jobs.length * c.k ≤ c.orig.mem.length := hc.hJ.2.2.2.1
  have := hc.horig; have := hc.hfps0; have := hc.hMfp
  have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hcpW
  let Inv (j : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = ok ∧ env 12 = i ∧
    env 13 = c.jobsPtr + 1 + i * c.k ∧ env 14 = j ∧
    ∀ t (ht : t < j) (htk : t < c.k),
      m.getD (c.xp + t) 0 = if (c.jobs[i]'hi) ⟨t, htk⟩ then 1 else 0
  have hcm : (MiniExpr.bin .lt (.var 14) (.var 8) : MiniExpr 18).memCost = 18 := rfl
  have hct : (MiniExpr.bin .lt (.var 14) (.var 8) : MiniExpr 18).timeCost = 9 := rfl
  dsimp only; intro _code hext; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (Nat.mul_le_mul_left _ (by rw [hct]))
    (tmWhile_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut) (dataBits := c.dataBits)
      (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
      c.k Inv 14 (.bin .lt (.var 14) (.var 8)) Δ0 80 31 (by rw [hcm]; omega)
      (fun j env m hj ⟨hBa, hT, hA, e5, e11, e12, e13, e14, hPr⟩ => by
        have hC : TmOk c.cfg c.witBits m env (.bin .lt (.var 14) (.var 8))
            (if j < c.k then 1 else 0) :=
          tmOk_lt (tmOk_congr (tmOk_var 14) e14)
            (tmOk_congr (tmOk_var 8) hBa.2.2.2.2.2.2.2.1)
        refine ⟨e14, hC.1, ?_, fun m' hmm =>
          ⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩,
            fun idx a b => (memMono_getD hmm (by have := hBa.2.1; omega)
              (by omega)).trans (hT idx a b),
            fun hok t ht => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
              (hA hok t ht),
            e5, e11, e12, e13, e14,
            fun t ht htk => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
              (hPr t ht htk)⟩⟩
        rw [hC.2]; by_cases hlt : j < c.k <;> simp [hlt] <;> omega)
      (fun j hj => by
        have hstepB : c.s0.mem.length + (Δ0 + j * 80 + 18) + 70 ≤ c.cfg.maxMem := by
          have : (j + 1) * 80 ≤ c.k * 80 := Nat.mul_le_mul_right 80 hj
          rw [Nat.succ_mul] at this; omega
        obtain ⟨hneJ, hvJ⟩ := hc.hJ.2.2.2.2.2 i hi j hj
        have hmul : i * c.k + j < c.jobs.length * c.k := by
          have : (i + 1) * c.k ≤ c.jobs.length * c.k := Nat.mul_le_mul_right c.k hi
          rw [Nat.succ_mul] at this; omega
        have hgd : c.jobs.getD i (fun _ => false) = c.jobs[i]'hi := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hvJ' : c.orig.mem[c.jobsPtr + 1 + i * c.k + j]? =
            some (if (c.jobs[i]'hi) ⟨j, hj⟩ then 1 else 0) :=
          hvJ.trans (congrArg (fun f : Fin (natRoot200 c.cfg.M) → Bool =>
            some (if f ⟨j, hj⟩ then 1 else 0)) hgd)
        let Mid (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
          c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = ok ∧ env 12 = i ∧
          env 13 = c.jobsPtr + 1 + i * c.k ∧ env 14 = j ∧
          ∀ t (ht : t < j + 1) (htk : t < c.k),
            m.getD (c.xp + t) 0 = if (c.jobs[i]'hi) ⟨t, htk⟩ then 1 else 0
        have hSt : MiniStateOk _ _ _ _ _ _ _ _ := tmStore_ok (lib := lib) (cfg := c.cfg) (Mut :=
          c.Mut) (dataBits := c.dataBits)
          (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
          (G := Inv j) (G' := Mid) (aE := .bin .add (.var 9) (.var 14))
          (vE := tmIdx (.var 13) (.var 14)) (Δ := Δ0 + j * 80 + 18) (Δ' := Δ0 + j * 80 + 56)
          (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
          (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
          fun env m ⟨hBa, hT, hA, e5, e11, e12, e13, e14, hPr⟩ => by
            have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
              m) (tmOk_congr (tmOk_var 9) hBa.2.2.2.2.2.2.2.2.1)
              (tmOk_congr (tmOk_var 14) e14) (by change c.k ≤ _ at hkb; omega)
            have hVd := tmOk_load (cfg := c.cfg) (witBits := c.witBits) (mem := m)
              (tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem := m)
                (tmOk_congr (tmOk_var 13) e13)
              (tmOk_congr (tmOk_var 14) e14) (by omega))
              (lt_of_lt_of_le (by omega) hBa.1.1) hneJ
            refine ⟨hAd.1, hVd.1, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
            · rw [hAd.2]; exact Or.inr ⟨by omega, by change c.k ≤ _ at hkb; omega⟩
            · rw [hAd.2]; omega
            · rw [hAd.2]; omega
            · rw [hAd.2]; have := hBa.2.1; change c.k ≤ _ at hkb; omega
            · rw [hAd.2] at hpres hval; dsimp only [tmIdx] at hval; rw [hVd.2] at hval
              have hvm : m.getD (c.jobsPtr + 1 + i * c.k + j) 0 =
                  if (c.jobs[i]'hi) ⟨j, hj⟩ then 1 else 0 := by
                rw [memMono_getD hBa.1 (by omega) hneJ, List.getD_eq_getElem?_getD, hvJ']; rfl
              have hpresD : ∀ a, a < c.cp + 3 → a ≠ c.xp + j → a ≠ c.cfg.M →
                  m'.getD a 0 = m.getD a 0 := fun a ha h1 h2 => by
                rw [List.getD_eq_getElem?_getD, hpres a (by have := hBa.2.1; omega) h1 h2,
                  ← List.getD_eq_getElem?_getD]
              refine ⟨⟨memMono_stepStore (by omega : c.orig.mem.length ≤ c.s0.mem.length)
                (by omega) hBa.1 hlen' hpres,
                le_trans hBa.2.1 hlen', hBa.2.2⟩,
                fun idx a b => (hpresD _ (by omega) (by omega) (by omega)).trans (hT idx a b),
                fun hok t ht => (hpresD _ (by omega) (by change c.k ≤ _ at hkb; omega)
                  (by omega)).trans (hA hok t ht),
                e5, e11, e12, e13, e14, fun t ht htk => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
              · exact (hpresD _ (by change c.k ≤ _ at hkb; omega) (by omega) (by omega)).trans
                  (hPr t hlt htk)
              · subst heq; rw [List.getD_eq_getElem?_getD, hval]; simpa using hvm
        have hInc : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut :=
          c.Mut) (dataBits := c.dataBits)
          (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
          (G := Mid) (G' := Inv (j + 1)) (i := 14) (e := .bin .add (.var 14) (.const 1))
          (Δ := Δ0 + j * 80 + 56) (Δ' := Δ0 + (j + 1) * 80)
          (by dsimp only [MiniExpr.memCost]; linarith only [hstepB])
          (by dsimp only [MiniExpr.memCost]; rw [Nat.succ_mul]; linarith only)
          fun env m ⟨hBa, hT, hA, e5, e11, e12, e13, e14, hPr⟩ => by
            have h1W : 1 < 2 ^ c.cfg.W :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
            have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
              m) (tmOk_congr (tmOk_var 14) e14) (tmOk_const h1W)
              (by change c.k ≤ _ at hkb; omega)
            refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
            subst hma; let hfr' := hfr
            have hBa' := m1_base_frame hc hBa hfr'
            refine ⟨m1_base_upd hBa' (by decide),
              m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi.le hBa.2.1 hfr' hA,
              ?_, ?_, ?_, ?_, ?_, fun t ht htk => ?_⟩
            all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
            · rw [Function.update_self, hAd.2]
            · have hg := hfr'.2 (c.xp + t) (by have := hBa.2.1; change c.k ≤ _ at hkb; omega)
                (by omega) (by omega)
              rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
              exact hPr t ht htk
        unfold seqListMini
        intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
          (by dsimp only [tmIdx, MiniExpr.timeCost]; omega)
          (miniStateOk_seq hSt (miniStateOk_seq hInc miniStateOk_nil))) he))) hext

private theorem m1_job_active_ok {lib certSub : List MiniInstr} {offs : TVMainOffsets}
    (c : M1Ctx) (hc : M1Ok c) {i Δ0 : ℕ}
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hCert : MiniSubSpec certSub lib offs.offCert c.cfg c.dataBits c.witBits
      (TvCertPre c.cfg c.dataBits) (TvCertPost c.cfg c.dataBits c.witBits)
      (fun _ => tvCertMem c.cfg.M) (fun _ => tvCertTime c.cfg.M))
    (hi : i < c.jobs.length) (hok : (c.pref i).1 = true)
    (hΔ : Δ0 ≤ (c.cfg.M + 2) * (3 * (c.cfg.M + 2) ^ 104)) :
    let G0 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧ env 11 = 1 ∧
      env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
    let Gf (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ c.TailZero m ∧ c.AnsOk m (i + 1) ∧ env 5 = (c.pref (i + 1)).2.1 ∧
      env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧
      env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
    MiniStateOk lib (m1JobActive offs) c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G0 Δ0)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 Gf
        (Δ0 + 2 * (c.cfg.M + 2) ^ 104 + 10000 * (c.cfg.M + 2)))
      (2 * (c.cfg.M + 2) ^ 104 + 5000 * (c.cfg.M + 2)) := by
  set p := tvParams c.cfg.M
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨hP1, hP2, hP3⟩ := m1_pow_aux hN
  have hMax := hc.hMax
  have hkLe : c.k ≤ c.cfg.M := natRoot200_le c.cfg.M
  have hJL : c.jobs.length ≤ c.cfg.M := extractDiagJobs_length_le c.cfg.M _
  have hkb : c.k ≤ (tvParams c.cfg.M).b := tvParams_k_le_b c.cfg.M
  have hkeq : p.k = c.k := rfl
  obtain ⟨-, -, -, -, -, hmLe, -, -, hbLe, -⟩ := tvB_lin hM
  have ha := tvArithHyp_of_main hc.hW hc.hv
  have hf := tvFacts_of_hyp ha
  have hmW := hf.hq.2.2.2.2.2.2.2.2.2.2.2
  have hJpos := hc.hv.2.2.1
  have hStopLt : p.J - 1 < p.J := by have hJp : 1 ≤ p.J := hJpos; omega
  have hcmLe := tvCertMem_le hM
  have hctLe := tvCertTime_le hM
  have hcW : ∀ u, u ≤ 2 → u < 2 ^ c.cfg.W := fun u hu =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have hStrLe := tvCertStride_le hM ha
  have hInv := tvJobPref_inv c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
    c.ra.2.2 c.jobs c.w0 i hi.le
  have hW0Le : c.w0 ≤ N ^ 125 := by
    rw [hc.hw0]; exact tvAudit_cur_poly_le hM ha _ _ (p.J - 1) hStopLt
  set cur := (c.pref i).2.1
  have hCurW : cur + p.m + N ^ 100 < 2 ^ c.cfg.W := by
    have h40 : 40 ≤ N ^ 3 := le_trans (by decide : 40 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have hm4 : p.m ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]
      exact le_trans hmLe (Nat.mul_le_mul_right _ h40)
    have h1 : N ^ 4 ≤ N ^ 100 := tm_pow_le hN (by decide)
    have hms : p.m + tvCertStride p ≤ N ^ 101 := by
      have hs : 6 * N ^ 100 ≤ N ^ 101 := tm_pow_step hN 100
      have hstr' : tvCertStride p ≤ N ^ 100 := hStrLe
      omega
    have hiM : i * (p.m + tvCertStride p) ≤ N * N ^ 101 := Nat.mul_le_mul (by omega) hms
    rw [← pow_succ'] at hiM
    have hiM' : i * (p.m + tvCertStride p) ≤ N ^ 102 := hiM
    have h2 : N ^ 102 ≤ N ^ 125 := tm_pow_le hN (by decide)
    have h3 : N ^ 100 ≤ N ^ 125 := tm_pow_le hN (by decide)
    have h4 : 6 * N ^ 125 ≤ N ^ 126 := tm_pow_step hN 125
    have h5 : N ^ 126 ≤ N ^ 250 := tm_pow_le hN (by decide)
    have hW : N ^ 250 < 2 ^ c.cfg.W := hc.hW
    have hc1 : cur ≤ c.w0 + i * (p.m + tvCertStride p) := hInv.1
    omega
  have hBud : c.s0.mem.length + Δ0 + 3 * N ^ 104 ≤ c.cfg.maxMem := by
    have hmul : N * (3 * N ^ 104) = 3 * N ^ 105 := by rw [Nat.mul_left_comm, ← pow_succ']
    have hs4 : 6 * N ^ 104 ≤ N ^ 105 := tm_pow_step hN 104
    have hs5 : 6 * N ^ 105 ≤ N ^ 106 := tm_pow_step hN 105
    have h6 : N ^ 106 ≤ N ^ 500 := tm_pow_le hN (by omega)
    have hi1 : i * (3 * N ^ 104) ≤ N * (3 * N ^ 104) := Nat.mul_le_mul_right _ (by omega)
    have h500eq : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
    have h104eq : (c.cfg.M + 2) ^ 104 = N ^ 104 := congrArg (· ^ 104) rfl
    have hmx := hMax; rw [h500eq] at hmx
    have h106 : Δ0 + 3 * N ^ 104 ≤ N ^ 106 := by
      have hΔ' : Δ0 ≤ N * (3 * N ^ 104) := by
        simpa only [show c.cfg.M + 2 = N from rfl, h104eq] using hΔ
      have hz : 0 ≤ N ^ 104 := Nat.zero_le _
      linarith only [hΔ', hmul, hs4, hs5, hz]
    have h200 : 200 ≤ N ^ 500 :=
      le_trans (by omega : 200 ≤ 10000) (le_trans hP3 (tm_pow_le hN (by omega)))
    rw [Nat.add_assoc]
    exact m1_bud_aux _ _ _ _ _ _ h106 h6 h200 hmx
  have hprefStep :
      let jb := c.jobs[i]'hi
      let xJob : Fin p.b → ℕ := fun idx =>
        if h : idx.val < c.k then (if jb ⟨idx.val, h⟩ then 1 else 0) else 0
      let rep := readFieldElem p.m (tvWf (tvWitList c.cfg c.witBits)) cur
      let cOk := (tvCert c.cfg.M p (tvReadStageParam c.cfg.M (tvDataX c.cfg c.dataBits) p (p.J - 1))
        (c.ra.2.2.getD (p.J - 1) #[]) (tvWf (tvWitList c.cfg c.witBits)) (cur + p.m) xJob rep).1
      c.pref (i + 1) = (cOk, cur + p.m + tvCertStride p,
        (c.pref i).2.2 ++ [(jb, gfLambda rep)]) := by
    dsimp only [M1Ctx.pref]
    rw [list_take_succ_getElem c.jobs hi, List.foldl_concat]
    set pr := (c.jobs.take i).foldl (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits)
      (tvWitList c.cfg c.witBits) p c.ra.2.2) (true, c.w0, [])
    unfold tvJobStep tvJobStepG
    have hok' : pr.1 = true := hok
    rw [hok']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    exact ⟨rfl, congrArg (cur + p.m + ·) (tvCert_snd c.cfg.M _ _ _ _ _ _), rfl⟩
  let xJobFn : ℕ → ℕ := fun idx =>
    if h : idx < c.k then (if (c.jobs[i]'hi) ⟨idx, h⟩ then 1 else 0) else 0
  set rep := readFieldElem p.m (tvWf (tvWitList c.cfg c.witBits)) cur
  have := hc.horig; have := hc.hfps0; have := hc.hMfp
  have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hcpW
  have hS14 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
    (G := fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = 1 ∧
      env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k)
    (G' := fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = 1 ∧
      env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k ∧ env 14 = 0 ∧
      ∀ t (ht : t < 0) (htk : t < c.k),
        m.getD (c.xp + t) 0 = if (c.jobs[i]'hi) ⟨t, htk⟩ then 1 else 0)
    (i := 14) (e := .const 0) (Δ := Δ0) (Δ' := Δ0 + 12)
    (by dsimp only [MiniExpr.memCost]
        have h16 : 16 ≤ 3 * N ^ 104 := by
          have h104 : N ^ 10 ≤ N ^ 104 := tm_pow_le hN (by omega)
          linarith only [hP3, h104]
        linarith only [hBud, h16])
    (by dsimp only [MiniExpr.memCost]; exact le_rfl)
    fun env m ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => ⟨hcW 0 (by decide), fun sa sb hma hfr => by
      subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
      refine ⟨m1_base_upd hBa' (by decide),
        m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi.le hBa.2.1 hfr' hA,
        ?_, ?_, ?_, ?_, by rw [Function.update_self]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)⟩
  have hCp : MiniStateOk _ _ _ _ _ _ _ _ := m1_copy_ok (lib := lib) c hc (cur := cur) (ok :=
    1) (Δ0 := Δ0 + 12) hi (by
    have : c.k * 80 ≤ 80 * N := by omega
    have h80 : 80 ≤ N ^ 3 := le_trans (by norm_num : 80 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have h80n : 80 * N ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]; exact Nat.mul_le_mul_right _ h80
    have : 80 * N ≤ N ^ 104 := le_trans h80n (tm_pow_le hN (by omega))
    omega)
  let d1 := Δ0 + 80 * N + 40
  have h10k : 10000 * N + 200 ≤ N ^ 104 := m1_10k_aux hN hP3
  let G1 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 12 = i ∧
    env 13 = c.jobsPtr + 1 + i * c.k ∧ XPtMemOk c.cfg m c.xp p xJobFn
  let d2 := d1 + 5000 * N
  have hFE : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
    c.s0) (vs := c.vs0) (cs := c.cs0)
    hC.specReadFEWit (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, hr⟩ => by rw [hr]; rfl)
    (G := G1) (G' := fun env m => G1 env m ∧ env 15 = rep) (i := 15) (es := [slotE 3 3, .var 5])
    (Δ := d1) (Δ' := d2) (maxE := 137 + 4800 * N) (maxT := 42 + (40 * N + 1) * 65)
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d1]; linarith only [hBud, h10k, hN])
    (by dsimp only [argsMemCost, slotE, MiniExpr.memCost, d2]; linarith only [hN])
    fun env m ⟨hBa, hT, hA, e5, e12, e13, hX⟩ => by
      have hAr := tmOk_args_cons
        (tmOk_slot (witBits := c.witBits) hBa.2.2.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide))
        (tmOk_args_cons (tmOk_congr (tmOk_var 5) e5) tmOk_args_nil)
      refine ⟨hAr.1, ?_, ?_, ?_, fun sa sb rv hma hfr hp => ?_⟩
      · rw [hAr.2]; exact ⟨_, _, rfl, hmW, by change cur + p.m < 2 ^ c.cfg.W; omega⟩
      · rw [hAr.2]; change 5 + 4 + 14 * 2 + (p.m * 120 + 100) ≤ _
        have hmP : p.m ≤ 40 * N := hmLe; linarith only [hmP]
      · rw [hAr.2]; change 2 + 6 * 2 + (28 + (p.m + 1) * 65) ≤ _
        have hmP : p.m ≤ 40 * N := hmLe; linarith only [hmP]
      · rw [hAr.2] at hp; obtain ⟨_, _, ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'; rcases ha' with ⟨rfl, rfl⟩
        injection hr' with erv _
        subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
        refine ⟨⟨m1_base_upd hBa' (by decide),
          m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi.le hBa.2.1 hfr' hA,
          ?_, ?_, ?_, xPtMemOk_frameAbove (by have := hc.hfps0; have := hc.hxp0; omega) hfr' hX⟩,
          by rw [Function.update_self, erv, ← tvWf_tvWitList c.cfg c.witBits]; rfl⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  let jm1 : MiniExpr 18 := .bin .sub (slotE 3 9) (.const 1)
  let twoJ : MiniExpr 18 := .bin .mul (.const 2) jm1
  let offE : MiniExpr 18 := tmIdx (.var 6) twoJ
  let lenE : MiniExpr 18 := tmIdx (.var 6) (.bin .add twoJ (.const 1))
  let wOffE : MiniExpr 18 := .bin .add (.var 5) (slotE 3 3)
  let cEs : List (MiniExpr 18) := [.var 3, jm1, offE, lenE, .var 9, wOffE, .var 15]
  have hcEsM : argsMemCost cEs ≤ 220 := by
    dsimp only [cEs, jm1, twoJ, offE, lenE, wOffE, tmIdx, slotE, argsMemCost, MiniExpr.memCost]
    omega
  have hcEsT : argsTimeCost cEs ≤ 110 := by
    dsimp only [cEs, jm1, twoJ, offE, lenE, wOffE, tmIdx, slotE, argsTimeCost, MiniExpr.timeCost]
    omega
  obtain ⟨htLt, htNe0, htNe1, hTbl⟩ := hc.hTbls.2 (p.J - 1)
    (by exact Nat.lt_succ_self _)
  have hShape := (tvAudit_cur_and_shape c.cfg.M (tvDataX c.cfg c.dataBits)
    (tvWitList c.cfg c.witBits) (p.J - 1) hStopLt).2 (p.J - 1) (by omega)
  have hRange := tvRangeOk_of_paramsValid hc.hpv hStopLt
  have hRepLt : rep < 2 ^ c.cfg.W := lt_trans (readFieldElem_lt_two_pow _ _ _) hmW
  let d3 := d2 + 2 * N ^ 104 + 300
  let G3 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧
    env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧
    env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k ∧ env 15 = rep
  have hCC : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
    c.s0) (vs := c.vs0) (cs := c.cs0)
    hCert
    (fun _ _ _ hm ⟨P', j', o', l', xp', wo', r', tbl', xPt', ha', hh⟩ =>
      ⟨P', j', o', l', xp', wo', r', tbl', xPt', ha',
        hh.hW, hh.hv, hh.hj, tvParamsMemOk_mono hm hh.hP, tblMemOk_mono hm hh.hTbl,
        ⟨hh.hX.1, fun t ht => by
          obtain ⟨a, b, e, f⟩ := hh.hX.2 t ht
          exact ⟨lt_of_lt_of_le a hm.1, b, (memMono_getD hm a b).trans e, f⟩⟩,
        hh.hRange, hh.hShape, hh.hwOff, hh.hRep⟩)
    (fun _ _ _ _ _ hm ⟨P', j', o', l', xp', wo', r', v, ha', hr', hv2, hfn⟩ =>
      ⟨P', j', o', l', xp', wo', r', v, ha', hr', hv2, fun tbl xPt hh =>
        hfn tbl xPt ⟨hh.hW, hh.hv, hh.hj, tvParamsMemOk_mono hm hh.hP, tblMemOk_mono hm hh.hTbl,
          ⟨hh.hX.1, fun t ht => by
            obtain ⟨a, b, e, f⟩ := hh.hX.2 t ht
            exact ⟨lt_of_lt_of_le a hm.1, b, (memMono_getD hm a b).trans e, f⟩⟩,
          hh.hRange, hh.hShape, hh.hwOff, hh.hRep⟩⟩)
    (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _, _⟩ => by rw [hr]; rfl)
    (G := fun env m => G1 env m ∧ env 15 = rep) (G' := G3) (i := 11) (es := cEs)
    (Δ := d2) (Δ' := d3) (maxE := 2 * N ^ 104) (maxT := 2 * N ^ 104)
    (by dsimp only [d2, d1]; linarith only [hBud, h10k, hcEsM, hN])
    (by dsimp only [d3]; linarith only [hcEsM])
    fun env m ⟨⟨hBa, hT, hA, e5, e12, e13, hX⟩, e15⟩ => by
      have htW : c.tblsPtr + 2 * (p.J - 1 + 1) < 2 ^ c.cfg.W := hc.hTbls.1
      have hJm1 := tmOk_sub (tmOk_slot (witBits := c.witBits) hBa.2.2.2.2.1
        (tvParamsMemOk_mono hBa.1 hc.hP) (i := 9) (by decide)) (tmOk_const (hcW 1 (by decide)))
      have h2j := tmOk_mul (tmOk_const (hcW 2 (by decide))) hJm1
        (by change 2 * (p.J - 1) < 2 ^ c.cfg.W; omega)
      have hoA := tmOk_add (tmOk_congr (tmOk_var 6) hBa.2.2.2.2.2.1) h2j
        (by change c.tblsPtr + 2 * (p.J - 1) < 2 ^ c.cfg.W; omega)
      have hoL := tmOk_load hoA
        (lt_of_lt_of_le (by change c.tblsPtr + 2 * (p.J - 1) < c.orig.mem.length; omega) hBa.1.1)
        htNe0
      have hlA := tmOk_add (tmOk_congr (tmOk_var 6) hBa.2.2.2.2.2.1)
        (tmOk_add h2j (tmOk_const (hcW 1 (by decide)))
          (by change 2 * (p.J - 1) + 1 < 2 ^ c.cfg.W; omega))
        (by change c.tblsPtr + (2 * (p.J - 1) + 1) < 2 ^ c.cfg.W; omega)
      have hlL := tmOk_load hlA (lt_of_lt_of_le htLt hBa.1.1) htNe1
      have hwo := tmOk_add (tmOk_congr (tmOk_var 5) e5)
        (tmOk_slot (witBits := c.witBits) hBa.2.2.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide)) (by change cur + p.m < 2 ^ c.cfg.W; omega)
      have hAr := tmOk_args_cons (tmOk_congr (tmOk_var 3) hBa.2.2.2.2.1)
        (tmOk_args_cons hJm1 (tmOk_args_cons hoL (tmOk_args_cons hlL
        (tmOk_args_cons (tmOk_congr (tmOk_var 9) hBa.2.2.2.2.2.2.2.2.1)
        (tmOk_args_cons hwo (tmOk_args_cons (tmOk_congr (tmOk_var 15) e15) tmOk_args_nil))))))
      have hTblM : TblMemOk c.cfg m (m.getD (c.tblsPtr + 2 * (p.J - 1)) 0)
          (m.getD (c.tblsPtr + (2 * (p.J - 1) + 1)) 0) p.tblEntries
          (c.ra.2.2.getD (p.J - 1) #[]) := by
        rw [memMono_getD hBa.1 (by omega) htNe0,
          show c.tblsPtr + (2 * (p.J - 1) + 1) = c.tblsPtr + 2 * (p.J - 1) + 1 by omega,
          memMono_getD hBa.1 htLt htNe1]
        exact tblMemOk_mono hBa.1 hTbl
      have hh : TvCertHyps c.cfg c.dataBits m c.P (p.J - 1)
          (m.getD (c.tblsPtr + 2 * (p.J - 1)) 0) (m.getD (c.tblsPtr + (2 * (p.J - 1) + 1)) 0)
          c.xp (cur + p.m) rep (c.ra.2.2.getD (p.J - 1) #[]) xJobFn :=
        ⟨ha.hW, hc.hv, hStopLt, tvParamsMemOk_mono hBa.1 hc.hP, hTblM, hX, hRange, hShape,
          by omega, hRepLt⟩
      refine ⟨hAr.1, ?_, hcmLe, hctLe, fun sa sb rv hma hfr hp => ?_⟩
      · dsimp only [cEs, jm1, twoJ, offE, lenE, wOffE, tmIdx]
        rw [hAr.2]; exact ⟨_, _, _, _, _, _, _, _, _, rfl, hh⟩
      · dsimp only [cEs, jm1, twoJ, offE, lenE, wOffE, tmIdx] at hp
        rw [hAr.2] at hp
        obtain ⟨_, _, _, _, _, _, _, v, ha', hr', _, hfn⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'
        rcases ha' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        injection hr' with erv _
        subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
        refine ⟨m1_base_upd hBa' (by decide),
          m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi.le hBa.2.1 hfr' hA,
          ?_, ?_, ?_, ?_, ?_⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
        rw [Function.update_self, erv, hfn _ _ hh, hprefStep]; rfl
  let G4 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m (i + 1) ∧ env 5 = cur ∧
    env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧
    env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
  have hSt : MiniStateOk _ _ _ _ _ _ _ _ := tmStore_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G3) (G' := G4)
    (aE := .bin .add (.var 10) (.var 12)) (vE := .bin .band (.var 15) (.const 1))
    (Δ := d3) (Δ' := d3 + 40)
    (by dsimp only [d3, d2, d1, MiniExpr.memCost]; linarith only [hBud, h10k, hN])
    (by dsimp only [MiniExpr.memCost]; linarith only)
    fun env m ⟨hBa, hT, hA, e5, e11, e12, e13, e15⟩ => by
      have hxa := hc.hxa; have hac := hc.hac; have hcpW := hc.hcpW
      have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 10) hBa.2.2.2.2.2.2.2.2.2.1)
        (tmOk_congr (tmOk_var 12) e12) (by omega)
      have hVd := tmOk_band (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 15) e15) (tmOk_const (hcW 1 (by decide)))
      refine ⟨hAd.1, hVd.1, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
      · rw [hAd.2]; exact Or.inr ⟨by omega, by omega⟩
      · rw [hAd.2]; omega
      · rw [hAd.2]; omega
      · rw [hAd.2]; have := hBa.2.1; omega
      · rw [hAd.2] at hpres hval; rw [hVd.2] at hval
        have hlenC : (c.pref i).2.2.length = i := by
          have := congrArg List.length (hInv.2.2 hok)
          dsimp only [M1Ctx.pref]
          simpa [List.length_take, Nat.min_eq_left hi.le] using this
        refine ⟨⟨memMono_stepStore (by omega : c.orig.mem.length ≤ c.s0.mem.length)
                (by omega) hBa.1 hlen' hpres,
          le_trans hBa.2.1 hlen', hBa.2.2⟩,
          fun idx a b => by
            rw [List.getD_eq_getElem?_getD, hpres _ (by have := hBa.2.1; omega) (by omega)
              (by omega), ← List.getD_eq_getElem?_getD]; exact hT idx a b,
          fun _ t ht => ?_, e5, e11, e12, e13⟩
        rw [hprefStep]; dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
        · rw [List.getD_eq_getElem?_getD, hpres _ (by have := hBa.2.1; omega) (by omega)
            (by omega), ← List.getD_eq_getElem?_getD, hA hok t hlt]
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : t < (c.pref i).2.2.length)]
        · subst heq
          rw [List.getD_eq_getElem?_getD, hval, Option.getD_some, nat_band_one_eq_gfLambda]
          simp [List.getD_eq_getElem?_getD, hlenC]
  have hCur : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G4)
    (G' := fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m (i + 1) ∧
      env 5 = (c.pref (i + 1)).2.1 ∧ env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧
      env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k)
    (i := 5) (e := .bin .add wOffE (.var 16))
    (Δ := d3 + 40) (Δ' := Δ0 + 2 * N ^ 104 + 10000 * N)
    (by dsimp only [wOffE, slotE, MiniExpr.memCost, d3, d2, d1]; linarith only [hBud, h10k, hN])
    (by dsimp only [wOffE, slotE, MiniExpr.memCost, d3, d2, d1]; linarith only [hN])
    fun env m ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => by
      have hwo := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 5) e5)
        (tmOk_slot (witBits := c.witBits) hBa.2.2.2.2.1 (tvParamsMemOk_mono hBa.1 hc.hP) (i := 3)
          (by decide)) (by change cur + p.m < 2 ^ c.cfg.W; omega)
      have hAd := tmOk_add hwo (tmOk_congr (tmOk_var 16) hBa.2.2.2.2.2.2.2.2.2.2.1)
        (by change cur + p.m + tvCertStride p < 2 ^ c.cfg.W
            have hstr : tvCertStride p ≤ N ^ 100 := hStrLe; linarith only [hCurW, hstr])
      refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
      subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
      refine ⟨m1_base_upd hBa' (by decide),
        m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi hBa.2.1 hfr' hA,
        by rw [Function.update_self, hAd.2, hprefStep]; rfl, ?_, ?_, ?_⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hCp' : MiniStateOk lib m1CopyLoop c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = cur ∧ env 11 = 1 ∧
          env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k ∧ env 14 = 0 ∧
          ∀ t (ht : t < 0) (htk : t < c.k),
            m.getD (c.xp + t) 0 = if (c.jobs[i]'hi) ⟨t, htk⟩ then 1 else 0) (Δ0 + 12))
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 G1 d1)
      ((c.k + 1) * 42) := by
    intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun _ => tmInv_mono (fun (env : Fin 18 → ℕ) (m : List ℕ)
          ⟨hBa, hT, hA, e5, _, e12, e13, _, hPr⟩ =>
        ⟨hBa, hT, hA, e5, e12, e13,
          (by have hxa : c.ap = c.xp + p.b := hc.hxa
              have := hc.hac; have := hc.hcpW; omega), fun idx hi' => by
          have hxpL : c.xp + p.b ≤ m.length := by
            have hxa : c.ap = c.xp + p.b := hc.hxa
            have := hBa.2.1; have := hc.hac; omega
          have hidx' : idx < p.b := hi'
          refine ⟨by omega, by omega, ?_, ?_⟩
          · dsimp only [xJobFn]; by_cases hk : idx < c.k <;> simp only [hk, ↓reduceDIte]
            · exact hPr idx hk hk
            · exact hT idx (by omega) hi'
          · have hm1 := hc.hv.2.1
            have h2m : 2 ≤ 2 ^ p.m := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hm1; simpa using this
            dsimp only [xJobFn]; by_cases hk : idx < c.k <;> simp only [hk, ↓reduceDIte]
            · split_ifs <;> omega
            · omega⟩)
        (by dsimp only [d1]
            have h1 : c.k * 80 ≤ 80 * N := by
              rw [Nat.mul_comm 80 N]; exact Nat.mul_le_mul_right 80 (by omega)
            linarith only [h1])) le_rfl hCp) he
  unfold m1JobActive seqListMini
  dsimp only; intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by
      have h1 : (c.k + 1) * 42 ≤ 42 * N := by
        rw [Nat.mul_comm 42 N]; exact Nat.mul_le_mul_right 42 (by omega)
      have h104eq : (c.cfg.M + 2) ^ 104 = N ^ 104 := congrArg (· ^ 104) rfl
      rw [h104eq]
      dsimp only [wOffE, slotE, argsTimeCost, MiniExpr.timeCost]
      linarith only [h1, hcEsT, hN])
    (miniStateOk_seq hS14 (miniStateOk_seq hCp' (miniStateOk_seq hFE
      (miniStateOk_seq hCC (miniStateOk_seq hSt (miniStateOk_seq hCur miniStateOk_nil))))))) he

private theorem m1_loop_ok {lib certSub : List MiniInstr} {offs : TVMainOffsets}
    (c : M1Ctx) (hc : M1Ok c)
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hCert : MiniSubSpec certSub lib offs.offCert c.cfg c.dataBits c.witBits
      (TvCertPre c.cfg c.dataBits) (TvCertPost c.cfg c.dataBits c.witBits)
      (fun _ => tvCertMem c.cfg.M) (fun _ => tvCertTime c.cfg.M)) :
    let N := c.cfg.M + 2
    let stM := 3 * N ^ 104
    let Inv (i : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧
      env 11 = (if (c.pref i).1 then 1 else 0) ∧ env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
    MiniStateOk lib (tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs))
      c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv 0) (1000 * N))
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv c.jobs.length)
        (1000 * N + c.jobs.length * stM + 18))
      ((c.jobs.length + 1) * (9 + stM + 2)) := by
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨hP1, hP2, hP3⟩ := m1_pow_aux hN
  have hJL : c.jobs.length ≤ c.cfg.M := extractDiagJobs_length_le c.cfg.M _
  have hkb : c.k ≤ (tvParams c.cfg.M).b := tvParams_k_le_b c.cfg.M
  have hJMW := hc.hJ.2.2.2.2.1; have hMax := hc.hMax
  have := hc.horig; have := hc.hfps0; have := hc.hMfp
  have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hcpW
  have hcW : ∀ u, u ≤ 2 → u < 2 ^ c.cfg.W := fun u hu =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  set stM := 3 * N ^ 104
  set stT := 3 * N ^ 104
  have h10k : 10000 * N + 200 ≤ N ^ 104 := m1_10k_aux hN hP3
  have hLpB : 1000 * N + c.jobs.length * stM + 200 ≤ 4 * N ^ 105 := by
    have hm1 : c.jobs.length * stM ≤ N * (3 * N ^ 104) := Nat.mul_le_mul (by omega) le_rfl
    have hm2 : N * (3 * N ^ 104) = 3 * N ^ 105 := by rw [Nat.mul_left_comm, ← pow_succ']
    have hs4 : 6 * N ^ 104 ≤ N ^ 105 := tm_pow_step hN 104
    linarith only [h10k, hm1, hm2, hs4]
  have h105 : 4 * N ^ 105 ≤ N ^ 106 := by
    have hs5 : 6 * N ^ 105 ≤ N ^ 106 := tm_pow_step hN 105
    exact le_trans (Nat.mul_le_mul_right _ (by decide)) hs5
  let Inv (i : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧
    env 11 = (if (c.pref i).1 then 1 else 0) ∧ env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
  have hLp : MiniStateOk _ _ _ _ _ _ _ _ := tmWhile_ok (lib := lib)
    (body := m1OuterBody offs) (cfg := c.cfg) (Mut :=
    c.Mut) (dataBits := c.dataBits)
    (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
    c.jobs.length Inv 12 (.bin .lt (.var 12) (.var 7)) (1000 * N) stM stT (by
      dsimp only [MiniExpr.memCost]
      have h500eq : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
      have hmx := hc.hMax; rw [h500eq] at hmx
      have h6 : N ^ 106 ≤ N ^ 500 := tm_pow_le hN (by omega)
      have h200 : 200 ≤ N ^ 500 :=
        le_trans (by omega : 200 ≤ 10000) (le_trans hP3 (tm_pow_le hN (by omega)))
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
      exact m1_bud_aux _ _ _ _ _ _ (by linarith only [hLpB, h105]) h6 h200 hmx)
    (fun i env m hi ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => by
      have hC0 : TmOk c.cfg c.witBits m env (.bin .lt (.var 12) (.var 7))
          (if i < c.jobs.length then 1 else 0) :=
        tmOk_lt (tmOk_congr (tmOk_var 12) e12) (tmOk_congr (tmOk_var 7) hBa.2.2.2.2.2.2.1)
      refine ⟨e12, hC0.1, ?_, fun m' hmm =>
        ⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩,
          fun idx a b => (memMono_getD hmm (by have := hBa.2.1; omega)
              (by omega)).trans (hT idx a b),
          fun hok t ht => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
            (hA hok t ht),
          e5, e11, e12, e13⟩⟩
      rw [hC0.2]; by_cases hlt : i < c.jobs.length <;> simp [hlt] <;> omega)
    (fun i hi => by
      let d0 := 1000 * N + i * stM + 18
      let d1 := d0 + 2 * N ^ 104 + 10000 * N + 20
      have hiS : (i + 1) * stM ≤ c.jobs.length * stM := Nat.mul_le_mul_right stM hi
      have hst : stM = 3 * N ^ 104 := rfl
      have hd0Le : d0 + 8 ≤ N * stM := m1_d0_le_aux N i stM h10k hst (by omega)
      have hstepB : c.s0.mem.length + d1 + 100 ≤ c.cfg.maxMem := by
        have h1 : d1 + 100 ≤ 1000 * N + (i + 1) * stM := m1_step_bud_aux N i stM h10k hst
        have h2 : 1000 * N + (i + 1) * stM ≤ 1000 * N + c.jobs.length * stM + 200 := by
          linarith only [hiS]
        have h500eq : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
        have hmx := hc.hMax; rw [h500eq] at hmx
        have h6 : N ^ 106 ≤ N ^ 500 := tm_pow_le hN (by decide)
        have h200 : 200 ≤ N ^ 500 :=
          le_trans (by decide : 200 ≤ 10000) (le_trans hP3 (tm_pow_le hN (by decide)))
        rw [Nat.add_assoc]
        exact m1_bud_aux _ _ _ _ _ _ (le_trans h1 (le_trans h2 (le_trans hLpB h105))) h6 h200 hmx
      let Mid (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
        c.Base env m ∧ c.TailZero m ∧ c.AnsOk m (i + 1) ∧ env 5 = (c.pref (i + 1)).2.1 ∧
        env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧
          env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
      have hIf : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := c.cfg) (Mut :=
        c.Mut) (dataBits := c.dataBits)
        (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
        (G := Inv i) (G0 := Mid)
        (G1 := fun env m => (c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧
          env 11 = 1 ∧ env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k) ∧ (c.pref i).1 = true)
        (G' := Mid) (cE := .var 11) (Δ := d0) (Δ0 := d0 + 8) (Δ' := d1) (b0 := 0)
        (b1 := 2 * N ^ 104 + 5000 * N)
        (by dsimp only [d0, d1, MiniExpr.memCost] at hstepB ⊢
            have hz : 0 ≤ N ^ 104 := Nat.zero_le _; linarith only [hstepB, hz])
        (by dsimp only [MiniExpr.memCost]; exact le_rfl)
        (by dsimp only [d1, d0] at hstepB ⊢; linarith only [hstepB])
        (fun env m ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => ⟨trivial, fun hev m' hmm => by
          have hf0 : (c.pref i).1 = false := by
            change env 11 = 0 at hev; rw [e11] at hev; cases h : (c.pref i).1 <;> simp [h] at hev ⊢
          have heqP : c.pref (i + 1) = c.pref i := by
            dsimp only [M1Ctx.pref] at hf0 ⊢
            rw [list_take_succ_getElem c.jobs hi, List.foldl_concat]
            rcases hpr : (c.jobs.take i).foldl (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits)
              (tvWitList c.cfg c.witBits) (tvParams c.cfg.M) c.ra.2.2) (true, c.w0, [])
              with ⟨fl, cur, acc⟩
            rw [hpr] at hf0; dsimp only at hf0; subst hf0; rfl
          exact ⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩,
            fun idx a b => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
              (hT idx a b),
            (fun hok _ _ => by rw [heqP, hf0] at hok; cases hok),
            (by rw [heqP]; exact e5), (by rw [heqP]; exact e11), e12, e13⟩,
          fun hev m' hmm => by
            have ht0 : (c.pref i).1 = true := by
              change env 11 ≠ 0 at hev; rw [e11] at hev
              cases h : (c.pref i).1 <;> simp [h] at hev ⊢
            exact ⟨⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩,
              fun idx a b => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
                (hT idx a b),
              fun hok t ht => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
                (hA hok t ht),
              e5, by rw [e11, ht0]; rfl, e12, e13⟩, ht0⟩⟩)
        (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h)
          (by dsimp only [d1]; have hz : 0 ≤ N ^ 104 := Nat.zero_le _; linarith only [hz]))
          (fun _ h => h) le_rfl miniStateOk_nil)
        (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hG, hok⟩ hcont' =>
          m1_job_active_ok (lib := lib) (offs := offs) c hc (Δ0 := d0 + 8) hC hCert hi hok hd0Le
            hext' hc' hrel' hlen' hpc' ⟨hf', hG⟩ fun ms'' hpc'' ⟨hf'', hM'⟩ =>
              hcont' ms'' hpc'' ⟨⟨hf''.1, hf''.2.1, by
                have h1 := hf''.2.2
                have h104eq : (c.cfg.M + 2) ^ 104 = N ^ 104 := congrArg (· ^ 104) rfl
                have hNeq : c.cfg.M + 2 = N := rfl
                rw [h104eq, hNeq] at h1; dsimp only [d1]; linarith only [h1]⟩, hM'⟩)
      let Mid2 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
        c.Base env m ∧ c.TailZero m ∧ c.AnsOk m (i + 1) ∧ env 5 = (c.pref (i + 1)).2.1 ∧
        env 11 = (if (c.pref (i + 1)).1 then 1 else 0) ∧ env 12 = i ∧
        env 13 = c.jobsPtr + 1 + (i + 1) * c.k
      have hIncB : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut :=
        c.Mut) (dataBits := c.dataBits)
        (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
        (G := Mid) (G' := Mid2) (i := 13) (e := .bin .add (.var 13) (.var 8))
        (Δ := d1) (Δ' := d1 + 30)
        (by dsimp only [MiniExpr.memCost]; linarith only [hstepB])
        (by dsimp only [MiniExpr.memCost]; linarith only)
        fun env m ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => by
          have hle : (i + 1) * c.k ≤ c.jobs.length * c.k := Nat.mul_le_mul_right c.k hi
          have hJMW' : c.jobsPtr + 1 + c.jobs.length * c.k < 2 ^ c.cfg.W := hJMW
          have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
            m) (tmOk_congr (tmOk_var 13) e13)
            (tmOk_congr (tmOk_var 8) hBa.2.2.2.2.2.2.2.1) (by rw [Nat.succ_mul] at hle; omega)
          refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
          subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
          refine ⟨m1_base_upd hBa' (by decide),
            m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi hBa.2.1 hfr' hA,
            ?_, ?_, ?_, by rw [Function.update_self, hAd.2, Nat.succ_mul]; omega⟩
          all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
      have hIncI : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut :=
        c.Mut) (dataBits := c.dataBits)
        (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
        (G := Mid2) (G' := Inv (i + 1)) (i := 12) (e := .bin .add (.var 12) (.const 1))
        (Δ := d1 + 30) (Δ' := 1000 * N + (i + 1) * stM)
        (by dsimp only [MiniExpr.memCost]; linarith only [hstepB])
        (by dsimp only [d1, d0, MiniExpr.memCost]; exact m1_step_inc_aux N i stM h10k hst)
        fun env m ⟨hBa, hT, hA, e5, e11, e12, e13⟩ => by
          have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem :=
            m) (tmOk_congr (tmOk_var 12) e12) (tmOk_const (hcW 1 (by decide)))
            (by have := c.cfg.hMW; omega)
          refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
          subst hma; let hfr' := hfr; have hBa' := m1_base_frame hc hBa hfr'
          refine ⟨m1_base_upd hBa' (by decide),
            m1_tail_frame hc hBa.2.1 hfr' hT, m1_ans_frame hc hi hBa.2.1 hfr' hA,
            ?_, ?_, by rw [Function.update_self, hAd.2], ?_⟩
          all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
      unfold m1OuterBody seqListMini
      intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
        (by dsimp only [MiniExpr.timeCost]; rw [Nat.zero_max]; exact m1_outer_t_aux N stT h10k rfl)
        (miniStateOk_seq hIf (miniStateOk_seq hIncB (miniStateOk_seq hIncI miniStateOk_nil)))) he)
  dsimp only; intro _c he
  exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [MiniExpr.timeCost]; exact le_rfl) hLp) he

private theorem m1_finish_ok {lib diagSub : List MiniInstr} {offs : TVMainOffsets}
    (c : M1Ctx) (hc : M1Ok c) {diagMem diagTime : List ℕ → ℕ} {dA : ℕ}
    (hDiag : MiniSubSpec diagSub lib offs.offDiagH c.cfg c.dataBits c.witBits
      (fun m0 a => DiagHPre c.cfg (CertsCtxOk c.cfg (tvMainJobCerts c.cfg c.dataBits c.witBits))
        m0 a)
      (fun _ a _ res => DiagHPost (tvQOracle (tvMainJobCerts c.cfg c.dataBits c.witBits))
        c.dataBits a res) diagMem diagTime)
    (hDM : ∀ ctx, diagMem [c.cfg.M, 1, ctx] ≤ (c.cfg.M + 2) ^ 500)
    (hDT : ∀ ctx, diagTime [c.cfg.M, 1, ctx] ≤ (c.cfg.M + 2) ^ 500)
    (h1000 : 1000 ≤ (c.cfg.M + 2) ^ 500)
    (hFinBud : c.s0.mem.length + dA + (c.cfg.M + 2) ^ 500 + 200 ≤ c.cfg.maxMem)
    (hFinLe : dA + 200 + (c.cfg.M + 2) ^ 500 ≤ 2 * (c.cfg.M + 2) ^ 500 - 400)
    (hokF : (c.pref c.jobs.length).1 = true) :
    MiniStateOk lib (m1Finish offs) c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun env m => c.Base env m ∧ c.AnsOk m c.jobs.length ∧
          env 5 = (c.pref c.jobs.length).2.1) dA)
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun (env : Fin 18 → ℕ) _ =>
          env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
        (2 * (c.cfg.M + 2) ^ 500 - 400))
      ((c.cfg.M + 2) ^ 500 + 200) := by
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hJL : c.jobs.length ≤ c.cfg.M := extractDiagJobs_length_le c.cfg.M _
  have := hc.horig; have := hc.hfps0; have := hc.hMfp
  have := hc.hxp0; have := hc.hxa; have := hc.hac; have := hc.hcpW
  have hcW : ∀ u, u ≤ 2 → u < 2 ^ c.cfg.W := fun u hu =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) c.cfg.hW5)
  have hprefEnd : c.pref c.jobs.length =
      (extractDiagJobs c.cfg.M (tvPay c.cfg.M (tvDataX c.cfg c.dataBits))).foldl
        (tvJobStep c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
          (tvParams c.cfg.M) c.ra.2.2) (true, c.w0, []) := by
    dsimp only [M1Ctx.pref]; rw [List.take_length]; congr 1
    dsimp only [M1Ctx.jobs]; rw [tvPay_tvDataX]
  set jc := tvMainJobCerts c.cfg c.dataBits c.witBits
  have hjcEq : (c.pref c.jobs.length).2.2 = jc := by
    dsimp only [jc, tvMainJobCerts, tvMainAudit]; rw [hprefEnd, hc.hw0]; rfl
  have hInvF := tvJobPref_inv c.cfg.M (tvDataX c.cfg c.dataBits) (tvWitList c.cfg c.witBits)
    c.ra.2.2 c.jobs c.w0 c.jobs.length le_rfl
  have hmapF : jc.map Prod.fst = c.jobs := by
    rw [← hjcEq]; dsimp only [M1Ctx.pref]; rw [hInvF.2.2 hokF, List.take_length]
  have hlenF : jc.length = c.jobs.length := by
    have := congrArg List.length hmapF; simpa using this
  let G0 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.AnsOk m c.jobs.length ∧ env 5 = (c.pref c.jobs.length).2.1
  let G1 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G0 env m ∧ m.getD c.cp 0 = c.k
  let G2 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ m.getD (c.cp + 1) 0 = c.jobsPtr
  let G3 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ m.getD (c.cp + 2) 0 = c.ap
  have mkCSt := fun (_u : ℕ) (_hu : _u < 3) (vE : MiniExpr 18) (Δ Δ' : ℕ) {aE G G'} =>
    tmStore_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut) (dataBits := c.dataBits)
      (witBits := c.witBits)
      (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := G) (G' := G')
      (aE := aE) (vE := vE) (Δ := Δ) (Δ' := Δ')
  have hSt0 : MiniStateOk _ _ _ _ _ _ _ _ := mkCSt 0 (by decide) (.var 8) dA (dA + 30) (aE :=
    .var 2)
    (G := G0) (G' := G1)
    (by dsimp only [MiniExpr.memCost]; linarith only [hFinBud, h1000])
    (by dsimp only [MiniExpr.memCost]; linarith only)
    fun env m ⟨hBa, hA, e5⟩ => by
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
      · change c.Mut (env 2); rw [hBa.2.2.2.1]; exact Or.inr ⟨by omega, by omega⟩
      · change ¬ (c.fp ≤ env 2 ∧ env 2 < c.fp + 18); rw [hBa.2.2.2.1]; omega
      · change c.s0.mem.length ≤ env 2; rw [hBa.2.2.2.1]; omega
      · change env 2 < m.length; rw [hBa.2.2.2.1]; have := hBa.2.1; omega
      · change ∀ idx, idx < m.length → idx ≠ env 2 → idx ≠ c.cfg.M → m'[idx]? = m[idx]? at hpres
        change m'[env 2]? = some (env 8) at hval
        rw [hBa.2.2.2.1] at hpres hval
        exact ⟨⟨⟨memMono_stepStore (by omega : c.orig.mem.length ≤ c.s0.mem.length)
              (by omega) hBa.1 hlen' hpres,
          le_trans hBa.2.1 hlen', hBa.2.2⟩,
          fun hok t ht => by
            rw [List.getD_eq_getElem?_getD, hpres _ (by have := hBa.2.1; omega) (by omega)
              (by omega), ← List.getD_eq_getElem?_getD]; exact hA hok t ht,
          e5⟩, by rw [List.getD_eq_getElem?_getD, hval, Option.getD_some, hBa.2.2.2.2.2.2.2.1]⟩
  have hSt1 : MiniStateOk _ _ _ _ _ _ _ _ := mkCSt 1 (by decide) (.var 0) (dA + 30) (dA + 60)
    (aE := .bin .add (.var 2) (.const 1)) (G := G1) (G' := G2)
    (by dsimp only [MiniExpr.memCost]; linarith only [hFinBud, h1000])
    (by dsimp only [MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨hBa, hA, e5⟩, hc0⟩ => by
      have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 2) hBa.2.2.2.1) (tmOk_const (hcW 1 (by decide)))
        (by omega)
      refine ⟨hAd.1, trivial, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
      · rw [hAd.2]; exact Or.inr ⟨by omega, by omega⟩
      · rw [hAd.2]; omega
      · rw [hAd.2]; omega
      · rw [hAd.2]; have := hBa.2.1; omega
      · rw [hAd.2] at hpres hval
        change m'[c.cp + 1]? = some (env 0) at hval
        have hpD : ∀ a, a < c.cp + 3 → a ≠ c.cp + 1 → a ≠ c.cfg.M → m'.getD a 0 = m.getD a 0 :=
          fun a ha h1 h2 => by
            rw [List.getD_eq_getElem?_getD, hpres a (by have := hBa.2.1; omega) h1 h2,
              ← List.getD_eq_getElem?_getD]
        exact ⟨⟨⟨⟨memMono_stepStore (by omega : c.orig.mem.length ≤ c.s0.mem.length)
              (by omega) hBa.1 hlen' hpres,
          le_trans hBa.2.1 hlen', hBa.2.2⟩,
          fun hok t ht => (hpD _ (by omega) (by omega) (by omega)).trans (hA hok t ht), e5⟩,
          (hpD _ (by omega) (by omega) (by omega)).trans hc0⟩,
          by rw [List.getD_eq_getElem?_getD, hval, Option.getD_some, hBa.2.2.1]⟩
  have hSt2 : MiniStateOk _ _ _ _ _ _ _ _ := mkCSt 2 (by decide) (.var 10) (dA + 60) (dA + 90)
    (aE := .bin .add (.var 2) (.const 2)) (G := G2) (G' := G3)
    (by dsimp only [MiniExpr.memCost]; linarith only [hFinBud, h1000])
    (by dsimp only [MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨⟨hBa, hA, e5⟩, hc0⟩, hc1⟩ => by
      have hAd := tmOk_add (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 2) hBa.2.2.2.1) (tmOk_const (hcW 2 (by decide)))
        (by omega)
      refine ⟨hAd.1, trivial, ?_, ?_, ?_, ?_, fun m' hlen' hpres hval => ?_⟩
      · rw [hAd.2]; exact Or.inr ⟨by omega, by omega⟩
      · rw [hAd.2]; omega
      · rw [hAd.2]; omega
      · rw [hAd.2]; have := hBa.2.1; omega
      · rw [hAd.2] at hpres hval
        change m'[c.cp + 2]? = some (env 10) at hval
        have hpD : ∀ a, a < c.cp + 3 → a ≠ c.cp + 2 → a ≠ c.cfg.M → m'.getD a 0 = m.getD a 0 :=
          fun a ha h1 h2 => by
            rw [List.getD_eq_getElem?_getD, hpres a (by have := hBa.2.1; omega) h1 h2,
              ← List.getD_eq_getElem?_getD]
        exact ⟨⟨⟨⟨⟨memMono_stepStore (by omega : c.orig.mem.length ≤ c.s0.mem.length)
              (by omega) hBa.1 hlen' hpres,
          le_trans hBa.2.1 hlen', hBa.2.2⟩,
          fun hok t ht => (hpD _ (by omega) (by omega) (by omega)).trans (hA hok t ht), e5⟩,
          (hpD _ (by omega) (by omega) (by omega)).trans hc0⟩,
          (hpD _ (by omega) (by omega) (by omega)).trans hc1⟩,
          by rw [List.getD_eq_getElem?_getD, hval, Option.getD_some,
            hBa.2.2.2.2.2.2.2.2.2.1]⟩
  have hWf := tvMainWidth_facts hc.hW
  have hCD : MiniStateOk _ _ _ _ _ _ _ _ := tmCall_ok (Mut := c.Mut) (fp := c.fp) (s0 :=
    c.s0) (vs := c.vs0) (cs := c.cs0)
    hDiag
    (fun m0 m1 _ hm ⟨M', db', ctx', ha', h1, h2, h3, h4, hctx⟩ =>
      ⟨M', db', ctx', ha', h1, h2, h3, h4, certsCtxOk_mono m0 m1 ctx' hctx hm.1 hm.2⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, hr⟩ => by rw [hr]; rfl)
    (G := G3)
    (G' := fun env _ => env 5 = (c.pref c.jobs.length).2.1 ∧
      env 15 = if diagHWithOracle (tvQOracle jc) c.cfg.M
        (fun j : Fin (c.cfg.M / 2) => c.dataBits (1 + j.1)) then 1 else 0)
    (i := 15) (es := [.dataLen, .const 1, .var 2])
    (Δ := dA + 90) (Δ' := dA + 120 + N ^ 500) (maxE := N ^ 500) (maxT := N ^ 500)
    (by dsimp only [argsMemCost, MiniExpr.memCost]; linarith only [hFinBud])
    (by dsimp only [argsMemCost, MiniExpr.memCost]; linarith only)
    fun env m ⟨⟨⟨⟨hBa, hA, e5⟩, hc0⟩, hc1⟩, hc2⟩ => by
      have hAr := tmOk_args_cons (cfg := c.cfg) (witBits := c.witBits) (mem := m) tmOk_dataLen
        (tmOk_args_cons (tmOk_const (hcW 1 (by decide)))
        (tmOk_args_cons (tmOk_congr (tmOk_var 2) hBa.2.2.2.1) tmOk_args_nil))
      have hCtx : CertsCtxOk c.cfg jc m c.cp := by
        refine ⟨by omega, hc.hcpW, hBa.2.1, fun u _ => by omega, hc0,
          by rw [hc1, hmapF]; exact jobsMemOk_mono hBa.1 hc.hJ,
          by
            rw [hc2]
            refine ⟨by simp [hlenF]; have := hBa.2.1; omega,
              by simp [hlenF]; omega, fun t ht => ?_⟩
            simp only [List.length_map, List.length_range] at ht
            refine ⟨by omega, ?_, ?_⟩
            · rw [hA hokF t (by omega), hjcEq]
              simp [List.getElem_map, List.getElem_range]
            · simp only [List.getD_eq_getElem?_getD, List.getElem_map, List.getElem_range]
              split_ifs <;> exact hcW _ (by omega)⟩
      refine ⟨hAr.1, ?_, by rw [hAr.2]; exact hDM c.cp, by rw [hAr.2]; exact hDT c.cp,
        fun _ _ rv _ _ hp => ?_⟩
      · rw [hAr.2]; exact ⟨c.cfg.M, 1, c.cp, rfl, by omega, hWf.2.2.2.2.2.2, hWf.2.2.2.2.1,
          hWf.2.2.2.2.2.1, hCtx⟩
      · rw [hAr.2] at hp; obtain ⟨_, _, _, ha', hr'⟩ := hp
        simp only [List.cons.injEq, and_true] at ha'; rcases ha' with ⟨rfl, rfl, rfl⟩
        injection hr' with erv _
        exact ⟨by rw [Function.update_of_ne (by decide)]; exact e5,
          by rw [Function.update_self, erv]⟩
  have hS17 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (K := 18) (lib := lib) (cfg := c.cfg)
    (Mut := c.Mut) (dataBits := c.dataBits)
    (witBits := c.witBits) (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0)
    (G := fun env _ => env 5 = (c.pref c.jobs.length).2.1 ∧
      env 15 = if diagHWithOracle (tvQOracle jc) c.cfg.M
        (fun j : Fin (c.cfg.M / 2) => c.dataBits (1 + j.1)) then 1 else 0)
    (G' := fun env _ => env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
    (i := 17) (e := .bin .band (.var 15) (tmLeWit (.var 5)))
    (Δ := dA + 120 + N ^ 500) (Δ' := 2 * N ^ 500 - 400)
    (by dsimp only [tmLeWit, MiniExpr.memCost]; linarith only [hFinBud])
    (by dsimp only [tmLeWit, MiniExpr.memCost]; linarith only [hFinLe])
    fun (env : Fin 18 → ℕ) (m : List ℕ) ⟨e5, e15⟩ => by
      have hR := tmOk_band (cfg := c.cfg) (witBits := c.witBits) (mem := m)
        (tmOk_congr (tmOk_var 15) e15)
        (tmOk_leWit (tmOk_congr (tmOk_var 5) e5))
      refine ⟨hR.1, fun _ _ _ _ => ?_⟩
      rw [Function.update_self, hR.2,
        show (if (c.pref c.jobs.length).2.1 ≤ c.cfg.wLen then 1 else 0) =
          if decide ((c.pref c.jobs.length).2.1 ≤ c.cfg.wLen) then 1 else 0 by simp, band_01]
      exact congrArg (fun b : Bool => if b then 1 else 0) (m1_spec_true c hc.hw0 hokF)
  unfold m1Finish seqListMini
  intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (by dsimp only [argsTimeCost, tmLeWit, MiniExpr.timeCost]; linarith only)
    (miniStateOk_seq hSt0 (miniStateOk_seq hSt1 (miniStateOk_seq hSt2
      (miniStateOk_seq hCD (miniStateOk_seq hS17 miniStateOk_nil)))))) he

private theorem m1_loop_and_fin_ok {lib certSub diagSub : List MiniInstr} {offs : TVMainOffsets}
    (c : M1Ctx) (hc : M1Ok c) {diagMem diagTime : List ℕ → ℕ}
    (hC : CoreSpecs lib coreOffs c.cfg c.dataBits c.witBits)
    (hCert : MiniSubSpec certSub lib offs.offCert c.cfg c.dataBits c.witBits
      (TvCertPre c.cfg c.dataBits) (TvCertPost c.cfg c.dataBits c.witBits)
      (fun _ => tvCertMem c.cfg.M) (fun _ => tvCertTime c.cfg.M))
    (hDiag : MiniSubSpec diagSub lib offs.offDiagH c.cfg c.dataBits c.witBits
      (fun m0 a => DiagHPre c.cfg (CertsCtxOk c.cfg (tvMainJobCerts c.cfg c.dataBits c.witBits))
        m0 a)
      (fun _ a _ res => DiagHPost (tvQOracle (tvMainJobCerts c.cfg c.dataBits c.witBits))
        c.dataBits a res) diagMem diagTime)
    (hDM : ∀ ctx, diagMem [c.cfg.M, 1, ctx] ≤ (c.cfg.M + 2) ^ 500)
    (hDT : ∀ ctx, diagTime [c.cfg.M, 1, ctx] ≤ (c.cfg.M + 2) ^ 500) :
    let Inv (i : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧
      env 11 = (if (c.pref i).1 then 1 else 0) ∧ env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
    MiniStateOk lib (seqMini (tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs))
      (tmIf (K := 18) (.var 11) [] (m1Finish offs))) c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv 0)
        (1000 * (c.cfg.M + 2)))
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun (env : Fin 18 → ℕ) _ =>
          env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
        (2 * (c.cfg.M + 2) ^ 500 - 400))
      (2 * (c.cfg.M + 2) ^ 500 - 400) := by
  set N := c.cfg.M + 2
  have hM := c.cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨_, hP2, hP3⟩ := m1_pow_aux hN
  have hJL : c.jobs.length ≤ c.cfg.M := extractDiagJobs_length_le c.cfg.M _
  have := hc.hfps0; have := hc.hMfp; have := hc.hxp0; have := hc.hxa; have := hc.hac
  set stM := 3 * N ^ 104
  have h10k : 10000 * N + 200 ≤ N ^ 104 := m1_10k_aux hN hP3
  have hLpB : 1000 * N + c.jobs.length * stM + 200 ≤ 4 * N ^ 105 := by
    have hm1 : c.jobs.length * stM ≤ N * (3 * N ^ 104) := Nat.mul_le_mul (by omega) le_rfl
    have hm2 : N * (3 * N ^ 104) = 3 * N ^ 105 := by rw [Nat.mul_left_comm, ← pow_succ']
    have hs4 : 6 * N ^ 104 ≤ N ^ 105 := tm_pow_step hN 104
    linarith only [h10k, hm1, hm2, hs4]
  have h105 : 4 * N ^ 105 ≤ N ^ 106 := by
    have hs5 : 6 * N ^ 105 ≤ N ^ 106 := tm_pow_step hN 105
    exact le_trans (Nat.mul_le_mul_right _ (by decide)) hs5
  let Inv (i : ℕ) (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    c.Base env m ∧ c.TailZero m ∧ c.AnsOk m i ∧ env 5 = (c.pref i).2.1 ∧
    env 11 = (if (c.pref i).1 then 1 else 0) ∧ env 12 = i ∧ env 13 = c.jobsPtr + 1 + i * c.k
  have hLp : MiniStateOk _ _ _ _ _ _ _ _ := m1_loop_ok c hc hC hCert
  let dA := 1000 * N + c.jobs.length * stM + 26
  have h1000 : 1000 ≤ N ^ 500 :=
    le_trans (by decide : 1000 ≤ 10000) (le_trans hP3 (tm_pow_le hN (by decide)))
  have h500eq : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
  have hdALe : dA ≤ N ^ 106 := by dsimp only [dA]; linarith only [hLpB, h105]
  obtain ⟨⟨hFinBud, hFinLe⟩, hFinMax⟩ :=
    m1_fin_mem_aux c.s0.mem.length dA (N ^ 106) (N ^ 500) c.cfg.maxMem
      hdALe hP2 (h500eq ▸ hc.hMax) h1000
  have hFinBranch : (c.pref c.jobs.length).1 = true →
      MiniStateOk lib (m1Finish offs) c.cfg c.dataBits c.witBits
        (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
          (fun env m => c.Base env m ∧ c.AnsOk m c.jobs.length ∧
            env 5 = (c.pref c.jobs.length).2.1) dA)
        (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
          (fun (env : Fin 18 → ℕ) _ =>
            env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
          (2 * N ^ 500 - 400))
        (N ^ 500 + 200) := by
    intro hokF _c he; rw [← h500eq]
    exact m1_finish_ok c hc hDiag (fun ctx => h500eq.symm ▸ hDM ctx)
      (fun ctx => h500eq.symm ▸ hDT ctx) (h500eq.symm ▸ h1000)
      (h500eq.symm ▸ hFinBud) (h500eq.symm ▸ hFinLe) hokF he
  have hIfEnd : MiniStateOk _ _ _ _ _ _ _ _ := tmIf_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
    (dataBits := c.dataBits) (witBits := c.witBits)
    (fp := c.fp) (s0 := c.s0) (vs := c.vs0) (cs := c.cs0) (G := Inv c.jobs.length)
    (G0 := fun env _ => env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
    (G1 := fun env m => (c.Base env m ∧ c.AnsOk m c.jobs.length ∧
      env 5 = (c.pref c.jobs.length).2.1) ∧ (c.pref c.jobs.length).1 = true)
    (G' := fun env _ => env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
    (cE := .var 11) (Δ := 1000 * N + c.jobs.length * stM + 18) (Δ0 := dA)
    (Δ' := 2 * N ^ 500 - 400) (b0 := 0) (b1 := N ^ 500 + 200)
    (by dsimp only [MiniExpr.memCost]; dsimp only [dA] at hFinBud
        exact m1_if_mem_aux c.s0.mem.length (1000 * N + c.jobs.length * stM)
          (N ^ 500) c.cfg.maxMem hFinBud)
    (by dsimp only [dA, MiniExpr.memCost]; exact le_rfl)
    (by exact hFinMax)
    (fun env m ⟨hBa, _, hA, e5, e11, _, _⟩ => ⟨trivial, fun hev _ _ => by
      have hf0 : (c.pref c.jobs.length).1 = false := by
        change env 11 = 0 at hev; rw [e11] at hev
        cases h : (c.pref c.jobs.length).1 <;> simp [h] at hev ⊢
      rw [hBa.2.2.2.2.2.2.2.2.2.2.2, ← m1_spec_false c hc.hw0 hf0]; rfl,
      fun hev m' hmm => by
        have ht0 : (c.pref c.jobs.length).1 = true := by
          change env 11 ≠ 0 at hev; rw [e11] at hev
          cases h : (c.pref c.jobs.length).1 <;> simp [h] at hev ⊢
        exact ⟨⟨⟨memMono_trans hBa.1 hmm, le_trans hBa.2.1 hmm.1, hBa.2.2⟩,
          fun hok t ht => (memMono_getD hmm (by have := hBa.2.1; omega) (by omega)).trans
            (hA hok t ht), e5⟩, ht0⟩⟩)
    (miniStateOk_mono (fun _ => tmInv_mono (fun _ _ h => h) (m1_if_le_aux dA (N ^ 500) hFinLe))
      (fun _ h => h) le_rfl miniStateOk_nil)
    (fun hext' _ _ _ _ hc' hrel' hlen' hpc' ⟨hf', hG, hokF⟩ hcont' =>
      hFinBranch hokF hext' hc' hrel' hlen' hpc' ⟨hf', hG⟩ hcont')
  dsimp only; intro _c he; rw [h500eq]
  have hIfEnd' : MiniStateOk lib (tmIf (K := 18) (.var 11) [] (m1Finish offs))
      c.cfg c.dataBits c.witBits
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0 (Inv c.jobs.length)
        (1000 * N + c.jobs.length * stM + 18))
      (TmInv c.cfg c.Mut c.dataBits c.witBits c.fp c.s0 c.vs0 c.cs0
        (fun (env : Fin 18 → ℕ) _ =>
          env 17 = if tvMode1Spec c.cfg c.dataBits c.witBits then 1 else 0)
        (2 * N ^ 500 - 400))
      (4 + (N ^ 500 + 200) + 2) := by
    intro _c2 he2
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [MiniExpr.timeCost]; rw [Nat.zero_max]) hIfEnd) he2
  have hRes : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_mono (fun _ h => h) (fun _ h => h)
    (m1_loop_bnd_ok c.jobs.length c.cfg.M N stM rfl rfl hJL h10k h105 hP2 h1000)
    (miniStateOk_seq hLp hIfEnd')
  intro _ _ _ _ hc' hr' hl' hp' hs' hct'
  exact hRes he hc' hr' hl' hp' hs' hct'

theorem tvMode1_execOk {lib certSub diagSub : List MiniInstr} {offs : TVMainOffsets}
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} {diagMem diagTime : List ℕ → ℕ}
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hCert : MiniSubSpec certSub lib offs.offCert cfg dataBits witBits
      (TvCertPre cfg dataBits) (TvCertPost cfg dataBits witBits)
      (fun _ => tvCertMem cfg.M) (fun _ => tvCertTime cfg.M))
    (hDiag : MiniSubSpec diagSub lib offs.offDiagH cfg dataBits witBits
      (fun m0 a => DiagHPre cfg (CertsCtxOk cfg (tvMainJobCerts cfg dataBits witBits)) m0 a)
      (fun _ a _ res => DiagHPost (tvQOracle (tvMainJobCerts cfg dataBits witBits))
        dataBits a res) diagMem diagTime)
    (hDM : ∀ ctx, diagMem [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500)
    (hDT : ∀ ctx, diagTime [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500)
    (hW : TVMainWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvMode1Sub offs) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          tvMode1Pre cfg dataBits witBits s.mem args ∧
          s.mem.length + tvMode1Mem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvMode1Mem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          tvMode1Post cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvMode1Time cfg.M) := by
  set N := cfg.M + 2
  have hM := cfg.hM4
  have hN : 6 ≤ N := by omega
  obtain ⟨hP1, hP2, hP3⟩ := m1_pow_aux hN
  have h100g : 100 ≤ N ^ 500 := le_trans (by omega : 100 ≤ 10000)
    (le_trans hP3 (tm_pow_le hN (by omega)))
  let bM := tvMode1Mem cfg.M - 100
  let bT := tvMode1Time cfg.M - 40
  have hbM : bM = 2 * N ^ 500 - 100 := by dsimp only [bM, tvMode1Mem, N]
  have hbT : bT = 2 * N ^ 500 - 40 := by dsimp only [bT, tvMode1Time, N]
  have hM5 : tvMode1Mem cfg.M = 2 * N ^ 500 := by dsimp only [tvMode1Mem, N]
  have hT5 : tvMode1Time cfg.M = 2 * N ^ 500 := by dsimp only [tvMode1Time, N]
  intro Mut args vs r cs
  refine miniExecBlockOk_mono
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, by
      rw [hbM]; rw [hM5] at h3
      generalize N ^ 500 = X at h100g h3 ⊢; omega⟩)
    (fun s s' _ ⟨res, h1, h2, h3, _, h5⟩ =>
      ⟨res, h1, h2, by
        rw [hM5]; rw [hbM] at h3
        generalize N ^ 500 = X at h100g h3 ⊢; omega, by omega, h5⟩)
    (fun _ _ => by
      rw [hbT, hT5]; generalize N ^ 500 = X at h100g ⊢; omega)
    (miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 5) (K := 18)
      (fun _ => bM) (fun _ => bT)
      (body := tvMode1Body offs) (cfg := cfg) (dataBits := dataBits) (witBits := witBits)
      (PreMem := tvMode1Pre cfg dataBits witBits) (PostMem := tvMode1Post cfg dataBits witBits)
      (by decide) (fun _ _ ⟨_, _, _, _, _, ha, _⟩ => by rw [ha]; rfl) ?_ Mut args vs r cs)
  intro Mut0 a0 vs0 cs0 fp orig s0 _ hfpMin horigFp hfps0 hBound hfr0 hpre
  obtain ⟨jobsPtr, auditOut, okStop, P, schedOut, rfl, hJ, hP, hv, hpv, haW, haU, ha1, haTbl⟩ :=
    hpre
  have horig : orig.mem.length ≤ fp := by omega
  have hMfp : cfg.M < fp := by have := cfg.minAddr_ge; omega
  have hcW : ∀ u, u ≤ 2 → u < 2 ^ cfg.W := fun u hu =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  obtain ⟨-, -, -, -, -, -, -, -, hbLe, -⟩ := tvB_lin hM
  set jobs := extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))
  have hJL : jobs.length ≤ cfg.M := extractDiagJobs_length_le cfg.M _
  have ha := tvArithHyp_of_main hW hv
  set w0 := orig.mem.getD (auditOut + 1) 0
  set tblsPtr := orig.mem.getD (auditOut + 2) 0
  let k := natRoot200 cfg.M
  have hStrC := tmStrideE_cost (K := 18) 3
  intro code hext off ms b rem hc hrel hlen hpc ⟨hf0, hs0Max⟩ hcont
  have hs0B : s0.mem.length + 2 * N ^ 500 - 100 ≤ cfg.maxMem := by
    have hfl := hf0.2.1.1
    have hb := hbM
    have h100 : 100 ≤ N ^ 500 := le_trans (by omega : 100 ≤ 10000)
      (le_trans hP3 (tm_pow_le hN (by omega)))
    rw [hb] at hs0Max
    generalize N ^ 500 = X at h100 hs0Max ⊢
    omega
  have h500 : 10000 * N ≤ N ^ 500 := by
    have h11 : 10000 * N ≤ N ^ 11 := by
      rw [show N ^ 11 = N ^ 10 * N from pow_succ N 10]; exact Nat.mul_le_mul_right _ hP3
    exact le_trans h11 (tm_pow_le hN (by omega))
  have h400g : 400 ≤ N ^ 500 :=
    le_trans (by decide : 400 ≤ 10000) (le_trans hP3 (tm_pow_le hN (by decide)))
  have hSB : s0.mem.length + 1000 * N ≤ cfg.maxMem :=
    m1_sb_aux s0.mem.length (1000 * N) (N ^ 500) 100 cfg.maxMem
      (le_trans (by rw [← Nat.mul_assoc]) h500) (by linarith only [hN]) hs0B
  have hNW : 100 * N < 2 ^ cfg.W := by
    have h100 : 100 ≤ N ^ 3 := le_trans (by norm_num : 100 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have h4 : 100 * N ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]; exact Nat.mul_le_mul_right _ h100
    exact lt_of_le_of_lt (le_trans h4 (tm_pow_le hN (by omega))) hW
  let PostFin (s' : MiniState) : Prop :=
    ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
      MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 18) s0 s' ∧
      s'.mem.length ≤ s0.mem.length + bM ∧
      tvMode1Post cfg dataBits witBits orig.mem [jobsPtr, auditOut, okStop, P, schedOut] s'.mem res
  have hAfterAllocs : ∀ xp : ℕ, s0.mem.length ≤ xp →
      xp + ((tvParams cfg.M).b + jobs.length + 3) < 2 ^ cfg.W →
      let ap := xp + (tvParams cfg.M).b
      let cp := ap + jobs.length
      let c : M1Ctx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, jobsPtr, P, w0,
        tblsPtr, xp, ap, cp⟩
      MiniStateOk lib (seqListMini [tmSet (K := 18) 11 (.const 1), tmSet (K := 18) 12 (.const 0),
        tmSet (K := 18) 13 (.bin .add (.var 0) (.const 1)),
        tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs),
        tmIf (K := 18) (.var 11) [] (m1Finish offs), tmRet (K := 18) (.var 17)])
        cfg dataBits witBits
        (TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
          (fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0) (800 * N))
        PostFin (2 * N ^ 500 - 300) := by
    intro xp hxp0 hxpW
    let ap := xp + (tvParams cfg.M).b
    let cp := ap + jobs.length
    let c : M1Ctx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, jobsPtr, P, w0,
      tblsPtr, xp, ap, cp⟩
    have hcOk : M1Ok c := ⟨hW, hv, hpv, horigFp, hfps0, hMfp, hxp0, rfl, rfl,
      by change ap + jobs.length + 3 < 2 ^ cfg.W; dsimp only [ap]; omega,
      hJ, hP, ha1, haTbl, by
        have h500eq : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
        change s0.mem.length + 2 * (c.cfg.M + 2) ^ 500 - 200 ≤ cfg.maxMem
        rw [h500eq]; exact le_trans (Nat.sub_le_sub_left (by omega) _) hs0B⟩
    have hS11 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
      (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
      (G := fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0)
      (G' := fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0 ∧ env 11 = 1)
      (i := 11) (e := .const 1) (Δ := 800 * N) (Δ' := 800 * N + 12)
      (by dsimp only [MiniExpr.memCost]; rw [Nat.add_assoc, Nat.add_assoc]
          exact le_trans (Nat.add_le_add_left
            (by clear hW hSB hNW hs0B h500 h100g hP1 hP2 hbM hbT hM5 hT5; omega) _) hSB)
      (by dsimp only [MiniExpr.memCost]; exact le_rfl)
      fun env m ⟨hBa, hT, e5⟩ => ⟨hcW 1 (by decide), fun sa sb hma hfr => by
        subst hma; let hfr' := hfr; have hBa' := m1_base_frame hcOk hBa hfr'
        refine ⟨m1_base_upd hBa' (by decide),
          m1_tail_frame hcOk hBa.2.1 hfr' hT, ?_, by rw [Function.update_self]; rfl⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)⟩
    have hS12 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
      (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
      (G := fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0 ∧ env 11 = 1)
      (G' := fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0 ∧ env 11 = 1 ∧ env 12 = 0)
      (i := 12) (e := .const 0) (Δ := 800 * N + 12) (Δ' := 800 * N + 24)
      (by dsimp only [MiniExpr.memCost]; linarith only [hSB, hN])
      (by dsimp only [MiniExpr.memCost]; exact le_rfl)
      fun env m ⟨hBa, hT, e5, e11⟩ => ⟨hcW 0 (by decide), fun sa sb hma hfr => by
        subst hma; let hfr' := hfr; have hBa' := m1_base_frame hcOk hBa hfr'
        refine ⟨m1_base_upd hBa' (by decide),
          m1_tail_frame hcOk hBa.2.1 hfr' hT, ?_, ?_, by rw [Function.update_self]; rfl⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)⟩
    have hS13 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := c.cfg) (Mut := c.Mut)
      (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
      (G := fun env m => c.Base env m ∧ c.TailZero m ∧ env 5 = w0 ∧ env 11 = 1 ∧ env 12 = 0)
      (G' := fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m 0 ∧ env 5 = (c.pref 0).2.1 ∧
        env 11 = (if (c.pref 0).1 then 1 else 0) ∧ env 12 = 0 ∧ env 13 = c.jobsPtr + 1 + 0 * c.k)
      (i := 13) (e := .bin .add (.var 0) (.const 1)) (Δ := 800 * N + 24) (Δ' := 1000 * N)
      (by dsimp only [MiniExpr.memCost]; linarith only [hSB, hN])
      (by dsimp only [MiniExpr.memCost]; linarith only [hN])
      fun env m ⟨hBa, hT, e5, e11, e12⟩ => by
        have hAd := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
          m) (tmOk_congr (tmOk_var 0) hBa.2.2.1) (tmOk_const (hcW 1 (by decide)))
          (by have h1 : c.jobsPtr + 1 + jobs.length * k < 2 ^ cfg.W := hJ.2.2.2.2.1; omega)
        refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
        subst hma; let hfr' := hfr; have hBa' := m1_base_frame hcOk hBa hfr'
        refine ⟨m1_base_upd hBa' (by decide),
          m1_tail_frame hcOk hBa.2.1 hfr' hT, fun _ _ h => absurd h (Nat.not_lt_zero _),
          by rw [Function.update_of_ne (by decide)]; exact e5,
          by rw [Function.update_of_ne (by decide)]; exact e11,
          by rw [Function.update_of_ne (by decide)]; exact e12,
          by rw [Function.update_self, hAd.2]; simp⟩
    have h500c : (c.cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
    have hLF : MiniStateOk _ _ _ _ _ _ _ _ := m1_loop_and_fin_ok (lib := lib) (offs := offs)
      c hcOk hC hCert hDiag (fun ctx => h500c.symm ▸ hDM ctx) (fun ctx => h500c.symm ▸ hDT ctx)
    have hRet : MiniStateOk _ _ _ _ _ _ _ _ := miniStateOk_returnExpr_shrink (lib := lib) (cfg :=
      cfg) (Mut := c.Mut)
      (OrigMut := Mut0) (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 18) (s0 := s0)
      (vs := vs0) (cs := cs0) (e := .var 17)
      (P := TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
        (fun env _ => env 17 = if tvMode1Spec cfg dataBits witBits then 1 else 0)
        (2 * N ^ 500 - 400))
      (envOf := readEnv fp 18) (Δ := 2 * N ^ 500 - 400)
      (PostMem := tvMode1Post cfg dataBits witBits)
      (args := [jobsPtr, auditOut, okStop, P, schedOut])
      (fun _ h => Or.inl h) hBound
      (fun s hs => ⟨hs.1, trivial, by
        have h1 := hs.1.2.2; dsimp only [MiniExpr.memCost]
        exact m1_ret_mem_aux _ _ _ _ h1 hs0B h400g⟩)
      (fun s _ hs _ _ =>
        ⟨jobsPtr, auditOut, okStop, P, schedOut, rfl, congrArg (fun v => [v]) hs.2⟩)
    unfold seqListMini
    dsimp only; intro _c he; exact (miniStateOk_mono (fun _ h => h)
      (fun s' h => by
        rcases h with ⟨res, h1, h2, h3, h4⟩
        exact ⟨res, h1, h2, by
          rw [hbM]; dsimp only [MiniExpr.memCost] at h3
          exact m1_ret_fin_aux _ _ _ h3 h400g, h4⟩)
      (by
        dsimp only [MiniExpr.timeCost]
        exact m1_ret_time_aux (2 * N ^ 500 - 400) (N ^ 500) le_rfl h400g)
      (miniStateOk_seq hS11 (miniStateOk_seq hS12 (miniStateOk_seq hS13
        (show MiniStateOk lib
            (seqMini (tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs))
              (seqMini (tmIf (K := 18) (.var 11) [] (m1Finish offs))
                (seqMini (tmRet (K := 18) (.var 17)) []))) cfg dataBits witBits
            (TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
              (fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m 0 ∧
                env 5 = (c.pref 0).2.1 ∧ env 11 = (if (c.pref 0).1 then 1 else 0) ∧
                env 12 = 0 ∧ env 13 = c.jobsPtr + 1 + 0 * c.k) (1000 * N))
            (fun s' => ∃ res, MiniMachineOk cfg Mut0 dataBits witBits s' (res ++ vs0) cs0 ∧
              MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + 18) s0 s' ∧
              s'.mem.length ≤ s0.mem.length + (2 * N ^ 500 - 400) +
                (MiniExpr.var 17 : MiniExpr 18).memCost + 4 ∧
              tvMode1Post cfg dataBits witBits s0.mem [jobsPtr, auditOut, okStop, P, schedOut]
                s'.mem res)
            (2 * N ^ 500 - 400 + ((MiniExpr.var 17 : MiniExpr 18).timeCost + 2 + 0)) from by
          rw [← tm_seqMini_assoc]
          have hLF' : MiniStateOk lib
              (seqMini (tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs))
                (tmIf (K := 18) (.var 11) [] (m1Finish offs))) cfg dataBits witBits
              (TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
                (fun env m => c.Base env m ∧ c.TailZero m ∧ c.AnsOk m 0 ∧
                  env 5 = (c.pref 0).2.1 ∧ env 11 = (if (c.pref 0).1 then 1 else 0) ∧
                  env 12 = 0 ∧ env 13 = c.jobsPtr + 1 + 0 * c.k) (1000 * N))
              (TmInv cfg c.Mut dataBits witBits fp s0 vs0 cs0
                (fun (env : Fin 18 → ℕ) _ =>
                  env 17 = if tvMode1Spec cfg dataBits witBits then 1 else 0)
                (2 * N ^ 500 - 400))
              (2 * N ^ 500 - 400) := by
            intro _c3 he3; rw [← h500c]; exact hLF he3
          intro _c2 he2; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h) le_rfl
            (miniStateOk_seq hLF' (miniStateOk_seq hRet miniStateOk_nil))) he2))))) he
  let PreA (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = jobsPtr ∧ env 3 = P ∧ env 5 = w0 ∧ env 6 = tblsPtr ∧
    env 7 = jobs.length ∧ env 8 = k ∧ env 16 = tvCertStride (tvParams cfg.M) ∧ env 17 = 0
  let allocE : MiniExpr 18 := .bin .add (.bin .add (slotE 3 7) (.var 7)) (.const 3)
  have h3W : 3 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h200W : 200 * N < 2 ^ cfg.W := by
    have : 200 ≤ N ^ 3 := le_trans (by decide : 200 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
    have : 200 * N ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 3 * N from pow_succ N 3]; exact Nat.mul_le_mul_right _ this
    have : N ^ 4 < 2 ^ cfg.W := lt_of_le_of_lt (tm_pow_le hN (by decide)) hW
    omega
  let QAl (s : MiniState) : Prop :=
    ∃ xp, s0.mem.length ≤ xp ∧ xp + ((tvParams cfg.M).b + jobs.length + 3) < 2 ^ cfg.W ∧
      TmInv cfg (fun a => Mut0 a ∨ (xp ≤ a ∧ a < xp + ((tvParams cfg.M).b + jobs.length + 3)))
        dataBits witBits fp s0 vs0 cs0
        (fun env m => PreA env m ∧ env 9 = xp ∧
          xp + ((tvParams cfg.M).b + jobs.length + 3) ≤ m.length ∧
          ∀ idx, k ≤ idx → idx < (tvParams cfg.M).b → m.getD (xp + idx) 0 = 0)
        (460 + 53 * N) s
  have hA1 : MiniStateOk _ _ _ _ _ _ _ _ := FieldSubroutines.miniStateOk_allocSet (lib :=
    lib) (cfg := cfg) (Mut := Mut0)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := 18) (s0 := s0) (vs := vs0)
    (cs := cs0) (i := 9) (nE := allocE)
    (P := TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 PreA 400) (Q := QAl)
    (envOf := readEnv fp 18) (Δ := 400)
    (fun s ⟨hf', hm, _, e3, _, _, e7, _⟩ => by
      have hB0 := tmOk_slot (witBits := witBits) e3 (tvParamsMemOk_mono hm hP) (i := 7) (by decide)
      have hNeq : N = cfg.M + 2 := rfl
      have hbW1 : (tvParams cfg.M).slot 7 + jobs.length < 2 ^ cfg.W := by
        change (tvParams cfg.M).b + jobs.length < 2 ^ cfg.W
        linarith only [hbLe, hJL, h200W, hM, hNeq]
      have hbW2 : (tvParams cfg.M).slot 7 + jobs.length + 3 < 2 ^ cfg.W := by
        change (tvParams cfg.M).b + jobs.length + 3 < 2 ^ cfg.W
        linarith only [hbLe, hJL, h200W, hM, hNeq]
      have hE := tmOk_add (tmOk_add hB0 (tmOk_congr (tmOk_var 7) e7) hbW1) (tmOk_const h3W) hbW2
      refine ⟨hf', hE.1, ?_⟩
      rw [hE.2]; dsimp only [allocE, slotE, MiniExpr.memCost]
      change s.mem.length + (8 + 2 + 2 + 2 + 8 + 2 + 2 + 2) +
        ((tvParams cfg.M).b + jobs.length + 3) + 16 ≤ cfg.maxMem
      have h1 := hf'.2.2; linarith only [h1, hSB, hbLe, hJL, hM, hNeq])
    (fun s s' xp ⟨hf', hm, e0, e3, e5, e6, e7, e8, e16, e17⟩ => by
      dsimp only; intro hxpS hs'Len hf'' hz
      have hB0 := tmOk_slot (witBits := witBits) e3 (tvParamsMemOk_mono hm hP) (i := 7) (by decide)
      have hNeq : N = cfg.M + 2 := rfl
      have hbW1 : (tvParams cfg.M).slot 7 + jobs.length < 2 ^ cfg.W := by
        change (tvParams cfg.M).b + jobs.length < 2 ^ cfg.W
        linarith only [hbLe, hJL, h200W, hM, hNeq]
      have hbW2 : (tvParams cfg.M).slot 7 + jobs.length + 3 < 2 ^ cfg.W := by
        change (tvParams cfg.M).b + jobs.length + 3 < 2 ^ cfg.W
        linarith only [hbLe, hJL, h200W, hM, hNeq]
      have hev : allocE.eval cfg witBits s.mem (readEnv fp 18 s) =
          (tvParams cfg.M).b + jobs.length + 3 :=
        (tmOk_add (tmOk_add hB0 (tmOk_congr (tmOk_var 7) e7) hbW1) (tmOk_const h3W) hbW2).2
      rw [hev] at hs'Len hf'' hz
      have heq := miniFrameOk_readEnv_eq hf''.1
      have hxpW : xp + ((tvParams cfg.M).b + jobs.length + 3) < 2 ^ cfg.W := by
        have h1 := hf''.2.2; dsimp only [allocE, slotE, MiniExpr.memCost] at h1
        exact lt_of_lt_of_le (by omega) cfg.hMaxW.le
      refine ⟨xp, le_trans hf'.2.1.1 hxpS, hxpW,
        ⟨by rw [heq]; exact hf''.1, hf''.2.1,
          by have h1 := hf''.2.2; dsimp only [allocE, slotE, MiniExpr.memCost] at h1; omega⟩,
        ⟨memMono_stepFrame horig (memMono_of_frameFalse hfr0) hf''.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩, by rw [heq, Function.update_self], by omega,
        fun idx _ hb => by rw [List.getD_eq_getElem?_getD, hz idx (by omega)]; rfl⟩
      all_goals (rw [heq, Function.update_of_ne (by decide)]; assumption))
  have hPostAl : MiniStateOk lib (seqListMini [tmSet (K := 18) 10 (.bin .add (.var 9) (slotE 3 7)),
      tmSet (K := 18) 2 (.bin .add (.var 10) (.var 7)), tmSet (K := 18) 11 (.const 1),
      tmSet (K := 18) 12 (.const 0), tmSet (K := 18) 13 (.bin .add (.var 0) (.const 1)),
      tmWhile (K := 18) (.bin .lt (.var 12) (.var 7)) (m1OuterBody offs),
      tmIf (K := 18) (.var 11) [] (m1Finish offs), tmRet (K := 18) (.var 17)]) cfg dataBits witBits
      QAl PostFin (2 * N ^ 500 - 250) := by
    intro c' he' o' m' b' r' hc' hr' hl' hp' ⟨xp, hxp0, hxpW, hs⟩ hct'
    let Mut1 : ℕ → Prop :=
      fun a => Mut0 a ∨ (xp ≤ a ∧ a < xp + ((tvParams cfg.M).b + jobs.length + 3))
    let Gx (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
      PreA env m ∧ env 9 = xp ∧ xp + ((tvParams cfg.M).b + jobs.length + 3) ≤ m.length ∧
      ∀ idx, k ≤ idx → idx < (tvParams cfg.M).b → m.getD (xp + idx) 0 = 0
    have hS10 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
      Mut1) (dataBits := dataBits)
      (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := Gx)
      (G' := fun env m => Gx env m ∧ env 10 = xp + (tvParams cfg.M).b)
      (i := 10) (e := .bin .add (.var 9) (slotE 3 7)) (Δ := 460 + 53 * N) (Δ' := 500 + 53 * N)
      (by dsimp only [slotE, MiniExpr.memCost]; omega)
      (by dsimp only [slotE, MiniExpr.memCost]; omega)
      fun env m ⟨⟨hm, e0, e3, e5, e6, e7, e8, e16, e17⟩, e9, hxl, ht⟩ => by
        have hB0 := tmOk_slot (witBits := witBits) e3 (tvParamsMemOk_mono hm hP)
          (i := 7) (by decide)
        have hAd := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
          m) (tmOk_congr (tmOk_var 9) e9) hB0
          (by change xp + (tvParams cfg.M).b < 2 ^ cfg.W; omega)
        refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
        subst hma; let hfr' := hfr
        refine ⟨⟨⟨memMono_stepFrame horig hm hfr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
          le_trans hxl hfr'.1, fun idx h1 h2 => by
            rw [List.getD_eq_getElem?_getD, hfr'.2 (xp + idx) (by omega) (by omega) (by omega),
              ← List.getD_eq_getElem?_getD]; exact ht idx h1 h2⟩,
          by rw [Function.update_self, hAd.2]; rfl⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
    let c1 : M1Ctx := ⟨cfg, dataBits, witBits, Mut0, vs0, cs0, fp, orig, s0, jobsPtr, P, w0,
      tblsPtr, xp, xp + (tvParams cfg.M).b, xp + (tvParams cfg.M).b + jobs.length⟩
    have hS2 : MiniStateOk _ _ _ _ _ _ _ _ := tmSet_ok (lib := lib) (cfg := cfg) (Mut :=
      Mut1) (dataBits := dataBits)
      (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0)
      (G := fun env m => Gx env m ∧ env 10 = xp + (tvParams cfg.M).b)
      (G' := fun env m => c1.Base env m ∧ c1.TailZero m ∧ env 5 = w0)
      (i := 2) (e := .bin .add (.var 10) (.var 7)) (Δ := 500 + 53 * N) (Δ' := 800 * N)
      (by dsimp only [MiniExpr.memCost]; linarith only [hSB, hN])
      (by dsimp only [MiniExpr.memCost]; linarith only [hN])
      fun env m ⟨⟨⟨hm, e0, e3, e5, e6, e7, e8, e16, e17⟩, e9, hxl, ht⟩, e10⟩ => by
        have hAd := tmOk_add (cfg := cfg) (witBits := witBits) (mem :=
          m) (tmOk_congr (tmOk_var 10) e10) (tmOk_congr (tmOk_var 7) e7) (by omega)
        refine ⟨hAd.1, fun sa sb hma hfr => ?_⟩
        subst hma; let hfr' := hfr
        refine ⟨⟨memMono_stepFrame horig hm hfr', by have := hfr'.1; dsimp only [c1]; omega,
          ?_, by rw [Function.update_self, hAd.2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          fun idx h1 h2 => by
            dsimp only [c1, M1Ctx.k] at h1 h2
            rw [List.getD_eq_getElem?_getD, hfr'.2 (xp + idx) (by omega) (by omega) (by omega),
              ← List.getD_eq_getElem?_getD]; exact ht idx h1 h2, ?_⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
    exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by dsimp only [slotE, MiniExpr.timeCost]
          have h500eq : (cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
          generalize N ^ 500 = X at h400g ⊢; omega)
      (miniStateOk_seq hS10 (miniStateOk_seq hS2 (hAfterAllocs xp hxp0 hxpW))))
      he' hc' hr' hl' hp' hs hct'
  let G0 (env : Fin 18 → ℕ) (m : List ℕ) : Prop :=
    MemMono cfg.M orig.mem m ∧ env 0 = jobsPtr ∧ env 1 = auditOut ∧ env 3 = P
  let G1 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G0 env m ∧ env 5 = w0
  let G2 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G1 env m ∧ env 6 = tblsPtr
  let G3 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G2 env m ∧ env 7 = jobs.length
  let G4 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G3 env m ∧ env 8 = k
  let G5 (env : Fin 18 → ℕ) (m : List ℕ) : Prop := G4 env m ∧ env 16 = tvCertStride (tvParams cfg.M)
  have mkS := fun (i : Fin 18) (e : MiniExpr 18) (Δ Δ' : ℕ) {G G'} =>
    tmSet_ok (lib := lib) (cfg := cfg) (Mut := Mut0) (dataBits := dataBits) (witBits := witBits)
      (fp := fp) (s0 := s0) (vs := vs0) (cs := cs0) (G := G) (G' := G')
      (i := i) (e := e) (Δ := Δ) (Δ' := Δ')
  have hS5 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 5 (tmIdx (.var 1) (.const 1)) 0 30
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (G := G0) (G' := G1) fun env m ⟨hm, e0, e1, e3⟩ => by
      have hL := tmOk_load (cfg := cfg) (witBits := witBits) (mem :=
        m) (tmOk_add (tmOk_congr (tmOk_var 1) e1) (tmOk_const (hcW 1 (by decide)))
        (by omega)) (lt_of_lt_of_le (haU 1 (by decide)).1 hm.1) (haU 1 (by decide)).2
      refine ⟨hL.1, fun sa sb hma hfr => ⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_⟩,
        by dsimp only [tmIdx]
           rw [Function.update_self, hL.2, memMono_getD hm (haU 1 (by decide)).1
          (haU 1 (by decide)).2]⟩⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hS6 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 6 (tmIdx (.var 1) (.const 2)) 30 60
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (by dsimp only [tmIdx, MiniExpr.memCost]; omega)
    (G := G1) (G' := G2) fun env m ⟨⟨hm, e0, e1, e3⟩, e5⟩ => by
      have hL := tmOk_load (cfg := cfg) (witBits := witBits) (mem :=
        m) (tmOk_add (tmOk_congr (tmOk_var 1) e1) (tmOk_const (hcW 2 (by decide)))
        (by omega)) (lt_of_lt_of_le (haU 2 (by decide)).1 hm.1) (haU 2 (by decide)).2
      refine ⟨hL.1, fun sa sb hma hfr =>
        ⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_⟩,
        ?_⟩, by dsimp only [tmIdx]
                rw [Function.update_self, hL.2, memMono_getD hm (haU 2 (by decide)).1
          (haU 2 (by decide)).2]⟩⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hS7 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkS 7 (.load (.var 0)) 60 84 (by dsimp only [MiniExpr.memCost]; linarith only [hSB, hN])
    (by dsimp only [MiniExpr.memCost]; linarith only) (G := G2) (G' := G3)
    fun env m ⟨⟨⟨hm, e0, e1, e3⟩, e5⟩, e6⟩ => by
      have hL := tmOk_load (cfg := cfg) (witBits := witBits) (mem :=
        m) (tmOk_congr (tmOk_var 0) e0) (lt_of_lt_of_le hJ.1 hm.1) hJ.2.1
      refine ⟨hL.1, fun sa sb hma hfr =>
        ⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_⟩,
        ?_⟩, ?_⟩, by rw [Function.update_self, hL.2, memMono_getD hm hJ.1 hJ.2.1,
          List.getD_eq_getElem?_getD, hJ.2.2.1]; rfl⟩⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hS8 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 8 (slotE 3 1) 84 110
    (by dsimp only [slotE, MiniExpr.memCost]; omega)
    (by dsimp only [slotE, MiniExpr.memCost]; omega)
    (G := G3) (G' := G4) fun env m ⟨⟨⟨⟨hm, e0, e1, e3⟩, e5⟩, e6⟩, e7⟩ => by
      have hL := tmOk_slot (witBits := witBits) e3 (tvParamsMemOk_mono hm hP) (i := 1) (by decide)
      refine ⟨hL.1, fun sa sb hma hfr =>
        ⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, by rw [Function.update_self, hL.2]; rfl⟩⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hS16 : MiniStateOk _ _ _ _ _ _ _ _ :=
    mkS 16 (tmStrideE 3) 110 340
    (by linarith only [hStrC.1, hSB, hN]) (by linarith only [hStrC.1]) (G := G4) (G' := G5)
    fun env m ⟨⟨⟨⟨⟨hm, e0, e1, e3⟩, e5⟩, e6⟩, e7⟩, e8⟩ => by
      have hL := tmOk_stride (witBits := witBits) e3 (tvParamsMemOk_mono hm hP) ha
      refine ⟨hL.1, fun sa sb hma hfr =>
        ⟨⟨⟨⟨⟨⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, by rw [Function.update_self, hL.2]⟩⟩
      all_goals try (rw [Function.update_of_ne (by decide)]; assumption)
  have hS17 : MiniStateOk _ _ _ _ _ _ _ _ := mkS 17 (.const 0) 340 400
    (by dsimp only [MiniExpr.memCost]; linarith only [hSB, hN])
    (by dsimp only [MiniExpr.memCost]; linarith only) (G := G5) (G' := PreA)
    fun env m ⟨⟨⟨⟨⟨⟨hm, e0, _, e3⟩, e5⟩, e6⟩, e7⟩, e8⟩, e16⟩ =>
      ⟨hcW 0 (by decide), fun sa sb hma hfr => by
        refine ⟨memMono_stepFrame horig (hma.symm ▸ hm) hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by rw [Function.update_self]; rfl⟩
        all_goals try (rw [Function.update_of_ne (by decide)]; assumption)⟩
  have hAll : MiniStateOk lib (tvMode1Body offs) cfg dataBits witBits
      (TmInv cfg Mut0 dataBits witBits fp s0 vs0 cs0 G0 0) PostFin bT := by
    unfold tvMode1Body seqListMini
    intro _c he; exact (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by rw [hT5]; dsimp only [allocE, tmIdx, slotE, MiniExpr.timeCost]
          have hst2 := hStrC.2; generalize N ^ 500 = X at h400g ⊢; omega)
      (miniStateOk_seq hS5 (miniStateOk_seq hS6 (miniStateOk_seq hS7 (miniStateOk_seq hS8
        (miniStateOk_seq hS16 (miniStateOk_seq hS17 (miniStateOk_seq hA1 hPostAl)))))))) he
  have heq := miniFrameOk_readEnv_eq hf0.1
  exact hAll hext hc hrel hlen hpc
    ⟨by rw [heq]; exact hf0,
      ⟨memMono_stepFrame horig (memMono_of_frameFalse hfr0) hf0.2.1,
        by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl⟩⟩ hcont

end Mode1


end Superlinear.ComputationBridge.TransferMode
