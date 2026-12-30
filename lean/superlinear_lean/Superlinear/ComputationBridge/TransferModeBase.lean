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

public import Superlinear.ComputationBridge.TransferSetup
public import Superlinear.ComputationBridge.TransferCert

/-!
# Verified `MiniVM` Mode Dispatch, Oracle, and Top-Level `transferVerifies` Subroutine

Implements the remaining pieces of `transferVerifies` (`TransferSpec.tvBody`):

* Verbatim local copies of the not-yet-green callee contracts (`T5SchedulePre`/`T5SchedulePost`,
  `T5OpsMemOk`/`ArrOk`, `BoolArrOk`, `DiagHPre`/`DiagHPost`, `StoredTblsMemOk`,
  `TVAuditPre`/`TVAuditPost`, `JobsMemOk`) so the final assembly discharges them by `rfl`.
* `CertsCtxOk` and `tvOracleCode` (`tvOracle_execOk`), implementing the `tvQOracle` `find?`
  lookup matching `DiagRAMSubroutines.diagCheckJobStreamWith_spec`.
* Inline framed blocks `tvPreAuditSub` (validity/padding/params-valid + `stopStage`),
  `tvMode0Sub` (Mode-0 payload check + single stage certificate), and `tvMode1Sub` (Mode-1
  job-certificate fold + `diagHWithOracle` dispatch), each also checking `endCursor ≤ wLen`.
* Frameless top-level zero-argument subroutine `tvMainCode` (`tvMain_execOk`) returning
  `[if transferVerifies cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) then 1 else 0]`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferMode

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

/-! ## Verbatim callee contracts (discharged by `rfl` at final assembly) -/

section Contracts

/-- From `T5ScheduleSubroutines.lean`. -/
def qGateMask (t0 t1 t2 t3 : Bool) : ℕ :=
  (if t0 then 1 else 0) + (if t1 then 2 else 0) +
    (if t2 then 4 else 0) + (if t3 then 8 else 0)

/-- From `T5ScheduleSubroutines.lean`. -/
def T5OpMemOk (cfg : MiniCfg) (mem : List ℕ) (opPtr : ℕ) (op : T5StageOp) : Prop :=
  opPtr + 4 < mem.length ∧ opPtr + 4 < 2 ^ cfg.W ∧
  (∀ u, u < 4 → opPtr + u ≠ cfg.M ∧ mem.getD (opPtr + u) 0 < 2 ^ cfg.W) ∧
  match op with
  | .constBool v => mem.getD opPtr 0 = 0 ∧
      mem.getD (opPtr + 1) 0 = (if v then 1 else 0) ∧
      mem.getD (opPtr + 2) 0 = 0 ∧ mem.getD (opPtr + 3) 0 = 0
  | .inputVar idx => mem.getD opPtr 0 = 1 ∧
      mem.getD (opPtr + 1) 0 = idx ∧
      mem.getD (opPtr + 2) 0 = 0 ∧ mem.getD (opPtr + 3) 0 = 0
  | .bivar j1 j2 t0 t1 t2 t3 => mem.getD opPtr 0 = 2 ∧
      mem.getD (opPtr + 1) 0 = j1 ∧
      mem.getD (opPtr + 2) 0 = j2 ∧
      mem.getD (opPtr + 3) 0 = qGateMask t0 t1 t2 t3
  | .coordFold jPrev i lH => mem.getD opPtr 0 = 3 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = i ∧
      mem.getD (opPtr + 3) 0 = lH
  | .rebind jPrev mapIdx => mem.getD opPtr 0 = 4 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 3) 0 = mapIdx.length ∧
      mem.getD (opPtr + 3) 0 < 2 ^ cfg.W ∧
      mem.getD (opPtr + 2) 0 + mapIdx.length < 2 ^ cfg.W ∧
      ∀ u, u < mapIdx.length →
        mem.getD (opPtr + 2) 0 + u < mem.length ∧
        mem.getD (opPtr + 2) 0 + u ≠ cfg.M ∧
        mem.getD (mem.getD (opPtr + 2) 0 + u) 0 = mapIdx.getD u 0 ∧
        mapIdx.getD u 0 < 2 ^ cfg.W
  | .project jPrev varIdx val => mem.getD opPtr 0 = 5 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = varIdx ∧
      mem.getD (opPtr + 3) 0 = (if val then 1 else 0)
  | .xorElim jPrev varIdx => mem.getD opPtr 0 = 6 ∧
      mem.getD (opPtr + 1) 0 = jPrev ∧
      mem.getD (opPtr + 2) 0 = varIdx ∧
      mem.getD (opPtr + 3) 0 = 0

/-- From `T5ScheduleSubroutines.lean`. -/
def T5OpsMemOk (cfg : MiniCfg) (mem : List ℕ) (opsPtr : ℕ) (ops : List T5StageOp) : Prop :=
  4 * ops.length < 2 ^ cfg.W ∧ opsPtr + 4 * ops.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < ops.length), T5OpMemOk cfg mem (opsPtr + 4 * j) ops[j]

/-- From `T5ScheduleSubroutines.lean`. -/
def ArrOk (cfg : MiniCfg) (mem : List ℕ) (ptr : ℕ) (xs : List ℕ) : Prop :=
  ptr + xs.length ≤ mem.length ∧ ptr + xs.length < 2 ^ cfg.W ∧
  ∀ j (hj : j < xs.length), ptr + j ≠ cfg.M ∧ mem.getD (ptr + j) 0 = xs[j] ∧ xs[j] < 2 ^ cfg.W

/-- From `T5ScheduleLib.lean`. -/
def t5BodyMem (k : ℕ) : ℕ := 26000000 * (k + 2) ^ 4

/-- From `T5ScheduleLib.lean`. -/
def t5BodyTime (k : ℕ) : ℕ := 26000000 * (k + 2) ^ 4

/-- From `T5ScheduleLib.lean`. -/
def t5Mem (k : ℕ) : ℕ := 24 + 4 + 14 * 1 + t5BodyMem k

/-- From `T5ScheduleLib.lean`. -/
def t5Time (k : ℕ) : ℕ := 2 + 6 * 1 + t5BodyTime k

/-- From `T5ScheduleLib.lean`. -/
def T5SchedulePre (cfg : MiniCfg) (args : List ℕ) : Prop :=
  ∃ k, args = [k] ∧ 2 ^ 28 * (k + 2) ^ 4 < 2 ^ cfg.W

/-- From `T5ScheduleLib.lean`. -/
def T5SchedulePost (cfg : MiniCfg) (m0 args mem res : List ℕ) : Prop :=
  ∃ k outPtr opsPtr, args = [k] ∧ res = [outPtr] ∧ m0.length ≤ outPtr ∧ m0.length ≤ opsPtr ∧
    ArrOk cfg mem outPtr [(t5Schedule k).length, opsPtr] ∧
    T5OpsMemOk cfg mem opsPtr (t5Schedule k) ∧
    ∀ j (hj : j < (t5Schedule k).length) jP mI,
      (t5Schedule k)[j] = T5StageOp.rebind jP mI → m0.length ≤ mem.getD (opsPtr + 4 * j + 2) 0

/-- From `DiagRAMSubroutines.lean`. -/
def BoolArrOk (cfg : MiniCfg) (mem : List ℕ) (ptr len : ℕ) (f : ℕ → Bool) : Prop :=
  ArrOk cfg mem ptr ((List.range len).map fun i => if f i then 1 else 0)

/-- From `DiagRAMSubroutines.lean`. -/
def DiagHPre (cfg : MiniCfg) (CtxOk : List ℕ → ℕ → Prop) (m0 args : List ℕ) : Prop :=
  ∃ M dataBase oracleCtx,
    args = [M, dataBase, oracleCtx] ∧ dataBase + M / 2 ≤ cfg.M ∧
    2 ^ 200 * (M + 1) < 2 ^ cfg.W ∧ 2 * (64 * Nat.clog 2 (M / 2 + 2)) + 5 < cfg.W ∧
    2 ^ (64 * Nat.clog 2 (M / 2 + 2) + 2) < 2 ^ cfg.W ∧ CtxOk m0 oracleCtx

/-- From `DiagRAMSubroutines.lean`. -/
def DiagHPost (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (dataBits : ℕ → Bool) (args res : List ℕ) : Prop :=
  ∃ M dataBase oracleCtx, args = [M, dataBase, oracleCtx] ∧
    res = [if diagHWithOracle qOracle M
      (fun j : Fin (M / 2) => dataBits (dataBase + j.val)) then 1 else 0]

/-- From `TransferAuditBase.lean`. -/
def StoredTblsMemOk (cfg : MiniCfg) (mem : List ℕ) (tblsPtr nStages entries : ℕ)
    (tbls : Array (Array (Array Bool))) : Prop :=
  tblsPtr + 2 * nStages < 2 ^ cfg.W ∧
  ∀ j, j < nStages →
    tblsPtr + 2 * j + 1 < mem.length ∧ tblsPtr + 2 * j ≠ cfg.M ∧ tblsPtr + 2 * j + 1 ≠ cfg.M ∧
    TblMemOk cfg mem (mem.getD (tblsPtr + 2 * j) 0) (mem.getD (tblsPtr + 2 * j + 1) 0) entries
      (tbls.getD j #[])

/-- From `TransferAuditBase.lean`. -/
def TVAuditPre (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 args : List ℕ) : Prop :=
  ∃ P stop opsPtr, args = [P, stop, opsPtr] ∧
    TVParamsMemOk cfg m0 P (tvParams cfg.M) ∧ tvValid cfg.M (tvParams cfg.M) ∧
    stop < (tvParams cfg.M).J ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    T5OpsMemOk cfg m0 opsPtr (t5Schedule (tvParams cfg.M).k)

/-- From `TransferAuditBase.lean`. -/
def TVAuditPost (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) (_m0 args m' res : List ℕ) :
    Prop :=
  ∃ P stop opsPtr outPtr, args = [P, stop, opsPtr] ∧ res = [outPtr] ∧
    let r := tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) stop
    outPtr + 3 < 2 ^ cfg.W ∧
    (∀ u, u < 3 → outPtr + u < m'.length ∧ outPtr + u ≠ cfg.M) ∧
    m'.getD outPtr 0 = (if r.1 then 1 else 0) ∧ m'.getD (outPtr + 1) 0 = r.2.1 ∧
    StoredTblsMemOk cfg m' (m'.getD (outPtr + 2) 0) (stop + 1) (tvParams cfg.M).tblEntries r.2.2

/-- From `TransferJobs.lean`. -/
def JobsMemOk (cfg : MiniCfg) (mem : List ℕ) (ptr k : ℕ) (jobs : List (Fin k → Bool)) : Prop :=
  ptr < mem.length ∧ ptr ≠ cfg.M ∧ mem[ptr]? = some jobs.length ∧
  ptr + 1 + jobs.length * k ≤ mem.length ∧ ptr + 1 + jobs.length * k < 2 ^ cfg.W ∧
  ∀ a, a < jobs.length → ∀ b (hb : b < k), ptr + 1 + a * k + b ≠ cfg.M ∧
    mem[ptr + 1 + a * k + b]? = some (if (jobs.getD a (fun _ => false)) ⟨b, hb⟩ then 1 else 0)

/-- Mode-1 audit result (stage `J - 1`). -/
def tvMainAudit (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M)
    ((tvParams cfg.M).J - 1)

/-- Mode-1 certified job list `(job, gfLambda rep)` fed into `tvQOracle`. -/
def tvMainJobCerts (cfg : MiniCfg) (dataBits witBits : ℕ → Bool) :
    List ((Fin (natRoot200 cfg.M) → Bool) × Bool) :=
  let r := tvMainAudit cfg dataBits witBits
  ((extractDiagJobs cfg.M (tvPay cfg.M (tvDataX cfg dataBits))).foldl
    (tvJobStep cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M) r.2.2)
    (true, r.2.1, [])).2.2

/-- Heap invariant for the 3-word oracle context `[k, jobsPtr, ansPtr]`. -/
def CertsCtxOk (cfg : MiniCfg)
    (jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool))
    (mem : List ℕ) (ctx : ℕ) : Prop :=
  let k := natRoot200 cfg.M
  jobCerts.length ≤ cfg.M ∧
  ctx + 3 < 2 ^ cfg.W ∧ ctx + 3 ≤ mem.length ∧
  (∀ u, u < 3 → ctx + u ≠ cfg.M) ∧
  mem.getD ctx 0 = k ∧
  JobsMemOk cfg mem (mem.getD (ctx + 1) 0) k (jobCerts.map Prod.fst) ∧
  BoolArrOk cfg mem (mem.getD (ctx + 2) 0) jobCerts.length
    (fun i => (jobCerts.getD i (fun _ => false, false)).2)

/-- Pre-condition of `tvOracleCode` (mirrors `diagCheckJobStreamWith_spec`). -/
def TVOraclePre (cfg : MiniCfg)
    (jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool))
    (m0 args : List ℕ) : Prop :=
  ∃ (ctx jobPtr kVal : ℕ) (job : Fin kVal → Bool),
    args = [ctx, jobPtr, kVal] ∧ CertsCtxOk cfg jobCerts m0 ctx ∧
    BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false)

/-- Post-condition of `tvOracleCode` (mirrors `diagCheckJobStreamWith_spec`). -/
def TVOraclePost (cfg : MiniCfg)
    (jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool))
    (m0 args _ res : List ℕ) : Prop :=
  ∃ ctx jobPtr kVal, args = [ctx, jobPtr, kVal] ∧
    ∀ (job : Fin kVal → Bool),
      BoolArrOk cfg m0 jobPtr kVal (fun j => if h : j < kVal then job ⟨j, h⟩ else false) →
      res = [if tvQOracle jobCerts kVal job then 1 else 0]

/-- Cursor stride of one `tvCert` call. -/
def tvCertStride (p : TVParams) : ℕ :=
  p.T + p.T * ((2 * p.b + 1) * p.m + 2 ^ p.m * 2 ^ p.m * (1 + p.D))

/-- Entry offsets of the non-core subroutines called by `tvMainCode`. -/
structure TVMainOffsets where
  offT5 : ℕ
  offParams : ℕ
  offValid : ℕ
  offPad : ℕ
  offPValid : ℕ
  offM0Pay : ℕ
  offCert : ℕ
  offAudit : ℕ
  offJobs : ℕ
  offDiagH : ℕ

/-- Memory cost of `tvOracleCode`. -/
def tvOracleMem (M : ℕ) : ℕ := 500 * (M + 2) ^ 2

/-- Time cost of `tvOracleCode`. -/
def tvOracleTime (M : ℕ) : ℕ := 500 * (M + 2) ^ 2

/-- Top-level memory cost of `tvMainCode`. -/
def tvMainMem (M : ℕ) : ℕ := 10 * (M + 2) ^ 600

/-- Top-level time cost of `tvMainCode`. -/
def tvMainTime (M : ℕ) : ℕ := 10 * (M + 2) ^ 600

end Contracts

/-! ## Frame lemmas for heap invariants -/

section Frames

/-- Read-only memory preservation helper (matches `diagCheckJobStreamWith_spec`). -/
def MemMono (M : ℕ) (m0 m1 : List ℕ) : Prop :=
  m0.length ≤ m1.length ∧ ∀ a, a < m0.length → a ≠ M → m1[a]? = m0[a]?

theorem memMono_of_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState}
    (hfr : MemFrame cfg.M Mut s0 s1) (hd : ∀ a, a < s0.mem.length → ¬ Mut a) :
    MemMono cfg.M s0.mem s1.mem :=
  ⟨hfr.1, fun a ha hne => hfr.2 a ha (hd a ha) hne⟩

theorem memMono_of_frameFalse {cfg : MiniCfg} {s0 s1 : MiniState}
    (hfr : MemFrame cfg.M (fun _ => False) s0 s1) : MemMono cfg.M s0.mem s1.mem :=
  memMono_of_frame hfr (fun _ _ h => h)

theorem memMono_getD {M : ℕ} {m0 m1 : List ℕ} (hm : MemMono M m0 m1) {a : ℕ}
    (ha : a < m0.length) (hne : a ≠ M) : m1.getD a 0 = m0.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hm.2 a ha hne, ← List.getD_eq_getElem?_getD]

theorem memMono_trans {M : ℕ} {m0 m1 m2 : List ℕ} (h01 : MemMono M m0 m1)
    (h12 : MemMono M m1 m2) : MemMono M m0 m2 :=
  ⟨le_trans h01.1 h12.1, fun a ha hne => (h12.2 a (lt_of_lt_of_le ha h01.1) hne).trans
    (h01.2 a ha hne)⟩

theorem memMono_disj {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState} {n : ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1) (hn : n ≤ s0.mem.length)
    (hd : ∀ a, a < n → ¬ Mut a) :
    n ≤ s1.mem.length ∧ ∀ a, a < n → a ≠ cfg.M → s1.mem[a]? = s0.mem[a]? :=
  ⟨le_trans hn hfr.1, fun a ha hne => hfr.2 a (lt_of_lt_of_le ha hn) (hd a ha) hne⟩

theorem arrOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {ptr : ℕ} {xs : List ℕ}
    (hlen : ptr + xs.length ≤ m0.length → m0.length ≤ m1.length)
    (hget : ∀ a, a < ptr + xs.length → a ≠ cfg.M → m1[a]? = m0[a]?)
    (ha : ArrOk cfg m0 ptr xs) : ArrOk cfg m1 ptr xs := by
  refine ⟨le_trans ha.1 (hlen ha.1), ha.2.1, fun j hj => ?_⟩
  obtain ⟨hne, hv, hW⟩ := ha.2.2 j hj
  refine ⟨hne, ?_, hW⟩
  rw [List.getD_eq_getElem?_getD, hget (ptr + j) (by omega) hne, ← List.getD_eq_getElem?_getD]
  exact hv

theorem arrOk_get {cfg : MiniCfg} {m : List ℕ} {ptr : ℕ} {xs : List ℕ}
    (ha : ArrOk cfg m ptr xs) {j : ℕ} (hj : j < xs.length) :
    ptr + j < m.length ∧ ptr + j ≠ cfg.M ∧ m.getD (ptr + j) 0 = xs[j] ∧ m[ptr + j]? = some xs[j] :=
  by
  obtain ⟨hne, hv, _⟩ := ha.2.2 j hj
  have hlt : ptr + j < m.length := by have := ha.1; omega
  refine ⟨hlt, hne, hv, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hv
  simp [List.getElem?_eq_getElem hlt, hv]

theorem boolArrOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {ptr len : ℕ} {f : ℕ → Bool}
    (hm : MemMono cfg.M m0 m1) (hb : BoolArrOk cfg m0 ptr len f) :
    BoolArrOk cfg m1 ptr len f :=
  arrOk_mono (fun _ => hm.1) (fun a ha hne => hm.2 a (lt_of_lt_of_le ha hb.1) hne) hb

theorem boolArrOk_get {cfg : MiniCfg} {m : List ℕ} {ptr len : ℕ} {f : ℕ → Bool}
    (hb : BoolArrOk cfg m ptr len f) {i : ℕ} (hi : i < len) :
    ptr + i < m.length ∧ ptr + i ≠ cfg.M ∧ ptr + i < 2 ^ cfg.W ∧
    m.getD (ptr + i) 0 = if f i then 1 else 0 := by
  have hL : ((List.range len).map fun j => if f j then 1 else 0).length = len := by simp
  obtain ⟨hlt, hne, hv, _⟩ := arrOk_get hb (by rw [hL]; exact hi)
  have hW := hb.2.1
  rw [hL] at hW
  exact ⟨hlt, hne, by omega, by simpa [List.getElem_map, List.getElem_range] using hv⟩

theorem jobsMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {ptr k : ℕ}
    {jobs : List (Fin k → Bool)} (hm : MemMono cfg.M m0 m1)
    (hj : JobsMemOk cfg m0 ptr k jobs) : JobsMemOk cfg m1 ptr k jobs := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hj
  refine ⟨lt_of_lt_of_le h1 hm.1, h2, (hm.2 ptr h1 h2).trans h3, le_trans h4 hm.1, h5,
    fun a ha b hb => ?_⟩
  obtain ⟨hne, hv⟩ := h6 a ha b hb
  have hle : a * k + b < jobs.length * k := by
    have : (a + 1) * k ≤ jobs.length * k := Nat.mul_le_mul_right k ha
    rw [Nat.succ_mul] at this
    omega
  exact ⟨hne, (hm.2 _ (by omega) hne).trans hv⟩

theorem certsCtxOk_mono {cfg : MiniCfg}
    {jobCerts : List ((Fin (natRoot200 cfg.M) → Bool) × Bool)}
    (m0 m1 : List ℕ) (ctx : ℕ) (hc : CertsCtxOk cfg jobCerts m0 ctx)
    (hlen : m0.length ≤ m1.length)
    (hget : ∀ a, a < m0.length → a ≠ cfg.M → m1[a]? = m0[a]?) :
    CertsCtxOk cfg jobCerts m1 ctx := by
  have hm : MemMono cfg.M m0 m1 := ⟨hlen, hget⟩
  obtain ⟨hL, hW, hC, hne, h0, h1, h2⟩ := hc
  refine ⟨hL, hW, le_trans hC hlen, hne, ?_, ?_, ?_⟩
  · rw [memMono_getD hm (by omega) (by simpa using hne 0 (by decide))]; exact h0
  · rw [memMono_getD hm (by omega) (hne 1 (by decide))]; exact jobsMemOk_mono hm h1
  · rw [memMono_getD hm (by omega) (hne 2 (by decide))]; exact boolArrOk_mono hm h2

theorem t5OpMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {opPtr : ℕ} {op : T5StageOp}
    (hm : MemMono cfg.M m0 m1) (ho : T5OpMemOk cfg m0 opPtr op) :
    T5OpMemOk cfg m1 opPtr op := by
  obtain ⟨h1, h2, h4, hmatch⟩ := ho
  have hg : ∀ u, u < 4 → m1.getD (opPtr + u) 0 = m0.getD (opPtr + u) 0 := fun u hu =>
    memMono_getD hm (by omega) (h4 u hu).1
  refine ⟨lt_of_lt_of_le h1 hm.1, h2, fun u hu => ⟨(h4 u hu).1, by rw [hg u hu]; exact (h4 u hu).2⟩,
    ?_⟩
  have hg0 : m1.getD opPtr 0 = m0.getD opPtr 0 := by simpa using hg 0 (by decide)
  cases op with
  | constBool v | inputVar idx | bivar _ _ _ _ _ _ | coordFold _ _ _
  | project _ _ _ | xorElim _ _ =>
    simpa only [hg0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)] using hmatch
  | rebind jPrev mapIdx =>
    obtain ⟨r0, r1, r3, r3W, rmW, rmap⟩ := hmatch
    rw [hg0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
    refine ⟨r0, r1, r3, r3W, rmW, fun u hu => ?_⟩
    obtain ⟨ul, un, uv, uW⟩ := rmap u hu
    exact ⟨lt_of_lt_of_le ul hm.1, un, by rw [memMono_getD hm ul un]; exact uv, uW⟩

theorem t5OpsMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {opsPtr : ℕ} {ops : List T5StageOp}
    (hm : MemMono cfg.M m0 m1) (ho : T5OpsMemOk cfg m0 opsPtr ops) :
    T5OpsMemOk cfg m1 opsPtr ops :=
  ⟨ho.1, ho.2.1, fun j hj => t5OpMemOk_mono hm (ho.2.2 j hj)⟩

theorem tblMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {o l e : ℕ} {tbl : Array (Array Bool)}
    (hm : MemMono cfg.M m0 m1) (ht : TblMemOk cfg m0 o l e tbl) : TblMemOk cfg m1 o l e tbl := by
  obtain ⟨hoW, hlW, h1, h2⟩ := ht
  refine ⟨hoW, hlW, fun i hi => ?_, fun i hi pat hp => ?_⟩
  · obtain ⟨a, b, c, d, f, g⟩ := h1 i hi
    refine ⟨lt_of_lt_of_le a hm.1, b, lt_of_lt_of_le c hm.1, d, ?_, ?_⟩
    · rw [memMono_getD hm c d]; exact f
    · rw [memMono_getD hm a b]; exact g
  · obtain ⟨a, b, _, _, _, _⟩ := h1 i hi
    obtain ⟨p1, p2, p3⟩ := h2 i hi pat hp
    dsimp only at p1 p2 p3 ⊢
    rw [memMono_getD hm a b]
    exact ⟨lt_of_lt_of_le p1 hm.1, p2, by rw [memMono_getD hm p1 p2]; exact p3⟩

theorem storedTblsMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {p n e : ℕ}
    {tbls : Array (Array (Array Bool))} (hm : MemMono cfg.M m0 m1)
    (hs : StoredTblsMemOk cfg m0 p n e tbls) : StoredTblsMemOk cfg m1 p n e tbls := by
  obtain ⟨hW, h1⟩ := hs
  refine ⟨hW, fun j hj => ?_⟩
  obtain ⟨hlt, hn0, hn1, ht⟩ := h1 j hj
  refine ⟨lt_of_lt_of_le hlt hm.1, hn0, hn1, ?_⟩
  rw [memMono_getD hm (by omega) hn0, memMono_getD hm hlt hn1]
  exact tblMemOk_mono hm ht

theorem tvParamsMemOk_mono {cfg : MiniCfg} {m0 m1 : List ℕ} {P : ℕ} {p : TVParams}
    (hm : MemMono cfg.M m0 m1) (hp : TVParamsMemOk cfg m0 P p) : TVParamsMemOk cfg m1 P p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  obtain ⟨hlt, hne, hv⟩ := hp.2 i hi
  exact ⟨lt_of_lt_of_le hlt hm.1, hne, by rw [memMono_getD hm hlt hne]; exact hv⟩

theorem xPtMemOk_frameAbove {cfg : MiniCfg} {fp K xp : ℕ} {p : TVParams} {xPt : ℕ → ℕ}
    {s s' : MiniState} (hxp : fp + K ≤ xp)
    (hfr : MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s')
    (h : XPtMemOk cfg s.mem xp p xPt) : XPtMemOk cfg s'.mem xp p xPt := by
  refine ⟨h.1, fun idx hi => ?_⟩
  obtain ⟨hlt, hne, hv, hb⟩ := h.2 idx hi
  have hg := hfr.2 (xp + idx) hlt (by omega) hne
  have hgd : s'.mem.getD (xp + idx) 0 = s.mem.getD (xp + idx) 0 := by
    rw [List.getD_eq_getElem?_getD, hg, ← List.getD_eq_getElem?_getD]
  exact ⟨lt_of_lt_of_le hlt hfr.1, hne, hgd.trans hv, hb⟩

/-- `MemMono` restricted to addresses `< s0.mem.length` from a frame-local/alloc-only `Mut`. -/
theorem memMono_of_frameAbove {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState} {n : ℕ}
    (hfr : MemFrame cfg.M Mut s0 s1) (hn : n ≤ s0.mem.length) (hd : ∀ a, Mut a → n ≤ a) :
    n ≤ s1.mem.length ∧ ∀ a, a < n → a ≠ cfg.M → s1.mem[a]? = s0.mem[a]? :=
  ⟨le_trans hn hfr.1, fun a ha hne => hfr.2 a (lt_of_lt_of_le ha hn) (fun hm => by
    have := hd a hm; omega) hne⟩

/-- Preserving `m0[a]?` on `< n` using `MemMono` (used via `s0.mem.take` trick). -/
def MemPrefixEq (M n : ℕ) (m0 m1 : List ℕ) : Prop :=
  n ≤ m0.length ∧ n ≤ m1.length ∧ ∀ a, a < n → a ≠ M → m1[a]? = m0[a]?

theorem memPrefixEq_trans {M n : ℕ} {m0 m1 m2 : List ℕ} (h01 : MemPrefixEq M n m0 m1)
    (h12 : MemPrefixEq M n m1 m2) : MemPrefixEq M n m0 m2 :=
  ⟨h01.1, h12.2.1, fun a ha hne => (h12.2.2 a ha hne).trans (h01.2.2 a ha hne)⟩

theorem memPrefixEq_of_mono {M n : ℕ} {m0 m1 : List ℕ} (hn : n ≤ m0.length)
    (hm : MemMono M m0 m1) : MemPrefixEq M n m0 m1 :=
  ⟨hn, le_trans hn hm.1, fun a ha hne => hm.2 a (lt_of_lt_of_le ha hn) hne⟩

theorem memPrefixEq_of_frameAbove {cfg : MiniCfg} {Mut : ℕ → Prop} {s0 s1 : MiniState} {n : ℕ}
    (hn : n ≤ s0.mem.length) (hfr : MemFrame cfg.M Mut s0 s1) (hd : ∀ a, Mut a → n ≤ a) :
    MemPrefixEq cfg.M n s0.mem s1.mem :=
  let h := memMono_of_frameAbove hfr hn hd
  ⟨hn, h.1, h.2⟩

theorem memPrefixEq_mono {M : ℕ} {m0 m1 : List ℕ} (h : MemPrefixEq M m0.length m0 m1) :
    MemMono M m0 m1 :=
  ⟨h.2.1, h.2.2⟩

theorem memPrefixEq_getD {M n : ℕ} {m0 m1 : List ℕ} (h : MemPrefixEq M n m0 m1) {a : ℕ}
    (ha : a < n) (hne : a ≠ M) : m1.getD a 0 = m0.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, h.2.2 a ha hne, ← List.getD_eq_getElem?_getD]

theorem tvAuditPost_mono {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} {m0 m1 m2 args res : List ℕ}
    (hm : MemMono cfg.M m1 m2) (hp : TVAuditPost cfg dataBits witBits m0 args m1 res) :
    TVAuditPost cfg dataBits witBits m0 args m2 res := by
  obtain ⟨P, stop, opsPtr, outPtr, ha, hr, hW, hu, h0, h1, h2⟩ := hp
  refine ⟨P, stop, opsPtr, outPtr, ha, hr, hW,
    fun u h => ⟨lt_of_lt_of_le (hu u h).1 hm.1, (hu u h).2⟩, ?_, ?_, ?_⟩
  · have := memMono_getD hm (hu 0 (by decide)).1 (hu 0 (by decide)).2
    simpa only [Nat.add_zero] using this.trans h0
  · rw [memMono_getD hm (hu 1 (by decide)).1 (hu 1 (by decide)).2]; exact h1
  · rw [memMono_getD hm (hu 2 (by decide)).1 (hu 2 (by decide)).2]
    exact storedTblsMemOk_mono hm h2

end Frames

/-! ## Pure arithmetic and specification bounds -/

section PureBounds

attribute [local irreducible] t5Schedule natRoot200 findIrredF2 readBigEndian
  findCommonRows diagHWithOracle

theorem tm_pow_step {N : ℕ} (hN : 6 ≤ N) (k : ℕ) : 6 * N ^ k ≤ N ^ (k + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hN

theorem tm_two_pow_le {N : ℕ} (hN : 6 ≤ N) (k : ℕ) : 2 ^ (2 * k) ≤ N ^ k := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by omega) k

theorem tm_pow_le {N : ℕ} (hN : 6 ≤ N) {a b : ℕ} (hab : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right (by omega) hab

theorem tm_pow_lt {N : ℕ} (hN : 6 ≤ N) {a b : ℕ} (hab : a < b) : N ^ a < N ^ b :=
  Nat.pow_lt_pow_right (by omega) hab

theorem tm_mul_pow_le {N c a : ℕ} (hc : c ≤ N ^ 1) : c * N ^ a ≤ N ^ (a + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by simpa using hc)

theorem tm_two_pow_clog_mul {N c : ℕ} (hN : 6 ≤ N) :
    2 ^ (c * Nat.clog 2 N) ≤ N ^ c * 2 ^ c := by
  have h1 := tvB_pow_clog_le (x := N) (by omega)
  calc 2 ^ (c * Nat.clog 2 N) = (2 ^ Nat.clog 2 N) ^ c := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (2 * N) ^ c := Nat.pow_le_pow_left h1 c
    _ = N ^ c * 2 ^ c := by rw [Nat.mul_pow, Nat.mul_comm]

/-- Width hypothesis of `tvMain_execOk`: `(cfg.M + 2) ^ 250 < 2 ^ cfg.W`. -/
def TVMainWidth (cfg : MiniCfg) : Prop := (cfg.M + 2) ^ 250 < 2 ^ cfg.W

theorem tvMainWidth_facts {cfg : MiniCfg} (hW : TVMainWidth cfg) :
    TVWidthOk cfg ∧ (cfg.M + 2) ^ 128 < 2 ^ cfg.W ∧
    2 ^ 28 * (natRoot200 cfg.M + 2) ^ 4 < 2 ^ cfg.W ∧
    (cfg.M + 2) ^ 17 < 2 ^ cfg.W ∧
    2 * (64 * Nat.clog 2 (cfg.M / 2 + 2)) + 5 < cfg.W ∧
    2 ^ (64 * Nat.clog 2 (cfg.M / 2 + 2) + 2) < 2 ^ cfg.W ∧
    2 ^ 200 * (cfg.M + 1) < 2 ^ cfg.W := by
  have hM := cfg.hM4
  have hN : 6 ≤ cfg.M + 2 := by omega
  have hlt : ∀ e, e ≤ 250 → (cfg.M + 2) ^ e < 2 ^ cfg.W := fun e he =>
    lt_of_le_of_lt (tm_pow_le hN he) hW
  have hRoot : 2 ^ 200 * (cfg.M + 1) < 2 ^ cfg.W := by
    have h1 : 2 ^ 200 ≤ (cfg.M + 2) ^ 100 := by
      have := tm_two_pow_le hN 100
      simpa only [show 2 * 100 = 200 by rfl] using this
    have h2 : 2 ^ 200 * (cfg.M + 1) ≤ (cfg.M + 2) ^ 100 * (cfg.M + 2) :=
      Nat.mul_le_mul h1 (Nat.le_succ _)
    rw [← pow_succ] at h2
    exact lt_of_le_of_lt h2 (hlt 101 (by omega))
  have h128 : 2 ^ (128 * Nat.clog 2 (cfg.M + 2) + 5) < 2 ^ cfg.W := by
    have h1 := tm_two_pow_clog_mul hN (c := 128)
    have h2 := tm_two_pow_le hN 67
    have h133 : 2 ^ (128 + 5) ≤ 2 ^ (2 * 67) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (128 * Nat.clog 2 (cfg.M + 2) + 5) ≤ (cfg.M + 2) ^ 195 := by
      rw [pow_add]
      calc 2 ^ (128 * Nat.clog 2 (cfg.M + 2)) * 2 ^ 5
          ≤ ((cfg.M + 2) ^ 128 * 2 ^ 128) * 2 ^ 5 := Nat.mul_le_mul_right _ h1
        _ = (cfg.M + 2) ^ 128 * 2 ^ (128 + 5) := by rw [mul_assoc, ← pow_add]
        _ ≤ (cfg.M + 2) ^ 128 * (cfg.M + 2) ^ 67 := Nat.mul_le_mul_left _ (le_trans h133 h2)
        _ = (cfg.M + 2) ^ 195 := by rw [← pow_add]
    exact lt_of_le_of_lt h3 (hlt 195 (by omega))
  have h128W : 128 * Nat.clog 2 (cfg.M + 2) + 5 < cfg.W :=
    (Nat.pow_lt_pow_iff_right (by omega)).mp h128
  have hclogH : Nat.clog 2 (cfg.M / 2 + 2) ≤ Nat.clog 2 (cfg.M + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hIr : 2 * (40 * Nat.clog 2 (cfg.M + 2)) + 3 < cfg.W := by
    clear hW hlt hRoot h128 hclogH; omega
  have hD64 : 2 * (64 * Nat.clog 2 (cfg.M / 2 + 2)) + 5 < cfg.W := by
    clear hW hlt hRoot h128 hIr; omega
  have hT5 : 2 ^ 28 * (natRoot200 cfg.M + 2) ^ 4 < 2 ^ cfg.W := by
    have hk := natRoot200_le cfg.M
    have h1 : 2 ^ 28 ≤ (cfg.M + 2) ^ 14 := by
      have := tm_two_pow_le hN 14
      simpa only [show 2 * 14 = 28 by rfl] using this
    have h2 : (natRoot200 cfg.M + 2) ^ 4 ≤ (cfg.M + 2) ^ 4 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hk 2) 4
    have h3 : 2 ^ 28 * (natRoot200 cfg.M + 2) ^ 4 ≤ (cfg.M + 2) ^ 18 := by
      rw [show (18 : ℕ) = 14 + 4 by rfl, pow_add]; exact Nat.mul_le_mul h1 h2
    exact lt_of_le_of_lt h3 (hlt 18 (by omega))
  have h64 : 2 ^ (64 * Nat.clog 2 (cfg.M / 2 + 2) + 2) < 2 ^ cfg.W :=
    Nat.pow_lt_pow_right (by omega) (by clear hW hlt hRoot h128 hT5 hIr h128W hclogH; omega)
  exact ⟨⟨hlt 20 (by omega), hRoot, hIr⟩, hlt 128 (by omega), hT5, hlt 17 (by omega),
    hD64, h64, hRoot⟩

theorem tvWidthOk_of_main {cfg : MiniCfg} (hW : TVMainWidth cfg) : TVWidthOk cfg :=
  (tvMainWidth_facts hW).1

theorem tvArithHyp_of_main {cfg : MiniCfg} (hW : TVMainWidth cfg)
    (hv : tvValid cfg.M (tvParams cfg.M)) : TvArithHyp cfg.M cfg.W :=
  ⟨(tvMainWidth_facts hW).2.1, hv⟩

theorem transferWitBound_le_time {M : ℕ} (hM : 4 ≤ M) :
    transferWitBound M ≤ transferTimeBound M := by
  have hN : 6 ≤ M + 2 := by omega
  unfold transferWitBound transferTimeBound
  have h1 : 1 + (M + 2) ^ 100 ≤ (M + 2) * (M + 2) ^ 100 := by
    have h2 : 1 ≤ (M + 2) ^ 100 := Nat.one_le_pow _ _ (by omega)
    have h3 : 6 * (M + 2) ^ 100 ≤ (M + 2) * (M + 2) ^ 100 := Nat.mul_le_mul_right _ hN
    omega
  have h4 : (1 + (M + 2) ^ 100) * (M + 2) ^ 300 ≤ (M + 2) ^ 401 := by
    calc (1 + (M + 2) ^ 100) * (M + 2) ^ 300
        ≤ ((M + 2) * (M + 2) ^ 100) * (M + 2) ^ 300 := Nat.mul_le_mul_right _ h1
      _ = (M + 2) ^ 101 * (M + 2) ^ 300 := by rw [← pow_succ']
      _ = (M + 2) ^ 401 := by rw [← pow_add]
  exact le_trans h4 (tm_pow_le hN (by omega))

theorem findIrred_poly_le {N x : ℕ} (hN : 6 ≤ N) (hx : x ≤ 40 * N) (hp : 2 ^ x ≤ N ^ 60) :
    findIrredMem x ≤ N ^ 76 ∧ findIrredTime x ≤ N ^ 76 := by
  have h1 : 1 ≤ N := by omega
  have h2 : N ^ 2 ≥ 36 := by nlinarith
  have hstepM : isIrredStepMem x ≤ 2000000 * N ^ 2 := by
    have hm : isIrredStepMem x ≤ isIrredStepMem (40 * N) := by
      unfold isIrredStepMem; gcongr
    refine hm.trans ?_
    unfold isIrredStepMem; nlinarith
  have hstepT : isIrredStepTime x ≤ 2000000 * N ^ 2 := by
    have hm : isIrredStepTime x ≤ isIrredStepTime (40 * N) := by
      unfold isIrredStepTime; gcongr
    refine hm.trans ?_
    unfold isIrredStepTime; nlinarith
  have h69 : 2000000 ≤ N ^ 9 := le_trans (by norm_num : 2000000 ≤ 6 ^ 9) (Nat.pow_le_pow_left hN 9)
  have h63 : 40 ≤ N ^ 3 := le_trans (by norm_num : 40 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
  have hsM2 : isIrredStepMem x ≤ N ^ 11 := by
    calc isIrredStepMem x ≤ 2000000 * N ^ 2 := hstepM
      _ ≤ N ^ 9 * N ^ 2 := Nat.mul_le_mul_right _ h69
      _ = N ^ 11 := by rw [← pow_add]
  have hsT2 : isIrredStepTime x ≤ N ^ 11 := by
    calc isIrredStepTime x ≤ 2000000 * N ^ 2 := hstepT
      _ ≤ N ^ 9 * N ^ 2 := Nat.mul_le_mul_right _ h69
      _ = N ^ 11 := by rw [← pow_add]
  have h15 : 1 ≤ N ^ 14 := Nat.one_le_pow _ _ (by omega)
  have hiM : isIrredMem x + 200 ≤ N ^ 15 := by
    unfold isIrredMem
    have hmul : (x / 2 + 1) * isIrredStepMem x ≤ (21 * N) * N ^ 11 :=
      Nat.mul_le_mul (by omega) hsM2
    have : 21 * N * N ^ 11 ≤ N ^ 3 * N ^ 11 * N := by
      have : 21 * N ≤ N ^ 3 * N := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h615 : 400 ≤ N ^ 4 * N ^ 11 := by
      have : 400 ≤ 6 ^ 4 := by norm_num
      have := Nat.pow_le_pow_left hN 4
      nlinarith [Nat.one_le_pow 11 N (by omega)]
    have ha : (21 * N) * N ^ 11 + 400 ≤ (21 + 1) * N ^ 12 := by
      have h4_12 := tm_pow_le hN (a := 4) (b := 12) (by omega)
      have h400_4 : 400 ≤ N ^ 4 := le_trans (by norm_num : 400 ≤ 6 ^ 4) (Nat.pow_le_pow_left hN 4)
      calc 21 * N * N ^ 11 + 400 = 21 * N ^ 12 + 400 := by rw [mul_assoc, ← pow_succ']
        _ ≤ 21 * N ^ 12 + N ^ 12 := Nat.add_le_add_left (le_trans h400_4 h4_12) _
        _ = 22 * N ^ 12 := by rw [← Nat.succ_mul]
    have hb : 22 * N ^ 12 ≤ N ^ 15 := by
      calc 22 * N ^ 12 ≤ N ^ 3 * N ^ 12 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 15 := by rw [← pow_add]
    omega
  have hiT : isIrredTime x + 100 ≤ N ^ 15 := by
    unfold isIrredTime
    have hmul : (x / 2 + 2) * isIrredStepTime x ≤ (22 * N) * N ^ 11 :=
      Nat.mul_le_mul (by omega) hsT2
    have h4 : 400 ≤ N ^ 12 :=
      le_trans (le_trans (by norm_num : 400 ≤ 6 ^ 4) (Nat.pow_le_pow_left hN 4))
        (tm_pow_le hN (by omega))
    have ha : (22 * N) * N ^ 11 + 200 ≤ 23 * N ^ 12 := by
      calc 22 * N * N ^ 11 + 200 = 22 * N ^ 12 + 200 := by rw [mul_assoc, ← pow_succ']
        _ ≤ 22 * N ^ 12 + N ^ 12 := by omega
        _ = 23 * N ^ 12 := by rw [← Nat.succ_mul]
    have hb : 23 * N ^ 12 ≤ N ^ 15 := by
      calc 23 * N ^ 12 ≤ N ^ 3 * N ^ 12 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 15 := by rw [← pow_add]
    omega
  have hp1 : 2 ^ x + 1 ≤ 2 * N ^ 60 := by have := Nat.one_le_pow 60 N (by omega); omega
  have h200 : 200 ≤ N ^ 75 :=
    le_trans (le_trans (by norm_num : 200 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3))
      (tm_pow_le hN (by omega))
  have h36 : 3 * N ^ 75 ≤ N ^ 76 := by
    calc 3 * N ^ 75 ≤ 6 * N ^ 75 := by omega
      _ ≤ N ^ 76 := tm_pow_step hN 75
  constructor
  · unfold findIrredMem findIrredStepMem
    have : (2 ^ x + 1) * (isIrredMem x + 200) ≤ (2 * N ^ 60) * N ^ 15 :=
      Nat.mul_le_mul hp1 hiM
    have h75 : (2 * N ^ 60) * N ^ 15 = 2 * N ^ 75 := by rw [mul_assoc, ← pow_add]
    omega
  · unfold findIrredTime findIrredStepTime
    have : (2 ^ x + 1) * (isIrredTime x + 100) ≤ (2 * N ^ 60) * N ^ 15 :=
      Nat.mul_le_mul hp1 hiT
    have h75 : (2 * N ^ 60) * N ^ 15 = 2 * N ^ 75 := by rw [mul_assoc, ← pow_add]
    omega

theorem tvParams_cost_le {M : ℕ} (hM : 4 ≤ M) :
    tvParamsMem M ≤ (M + 2) ^ 80 ∧ tvParamsTime M ≤ (M + 2) ^ 80 := by
  set N := M + 2
  have hN : 6 ≤ N := by omega
  obtain ⟨-, -, -, -, -, hmLe, -⟩ := tvB_lin hM
  have hmPow : 2 ^ (tvParams M).m ≤ N ^ 60 := by
    change 2 ^ (40 * Nat.clog 2 N) ≤ N ^ 60
    have h1 := tm_two_pow_clog_mul hN (c := 40)
    have h2 := tm_two_pow_le hN 20
    calc 2 ^ (40 * Nat.clog 2 N) ≤ N ^ 40 * 2 ^ 40 := h1
      _ ≤ N ^ 40 * N ^ 20 := Nat.mul_le_mul_left _ h2
      _ = N ^ 60 := by rw [← pow_add]
  have hQ := tvB_Qb hM
  have h1300 : 1300 ≤ N ^ 5 :=
    le_trans (by norm_num : 1300 ≤ 6 ^ 5) (Nat.pow_le_pow_left hN 5)
  have hq8 : (tvParams M).Q ≤ N ^ 8 := by
    calc (tvParams M).Q ≤ 1300 * N ^ 3 := hQ
      _ ≤ N ^ 5 * N ^ 3 := Nat.mul_le_mul_right _ h1300
      _ = N ^ 8 := by rw [← pow_add]
  have hqPow : 2 ^ (tvParams M).logQ ≤ N ^ 60 :=
    le_trans hq8 (tm_pow_le hN (by omega))
  have hqLe : (tvParams M).logQ ≤ 40 * N := by
    have hlt : 2 ^ (tvParams M).logQ < 2 ^ (40 * N) := by
      have hN8p : N ^ 8 ≤ (2 ^ N) ^ 8 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
      calc 2 ^ (tvParams M).logQ = (tvParams M).Q := rfl
        _ ≤ 2 ^ (8 * N) := by rw [Nat.mul_comm, pow_mul]; exact le_trans hq8 hN8p
        _ < 2 ^ (40 * N) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact ((Nat.pow_lt_pow_iff_right (by decide)).mp hlt).le
  have hfm := findIrred_poly_le hN hmLe hmPow
  have hfq := findIrred_poly_le hN hqLe hqPow
  have hlin : 14000 * (M + 1) + 500 ≤ N ^ 76 := by
    have hc14 : 14500 ≤ N ^ 6 := le_trans (by norm_num : 14500 ≤ 6 ^ 6) (Nat.pow_le_pow_left hN 6)
    have h776 : N ^ 7 ≤ N ^ 76 := tm_pow_le hN (by omega)
    have h14n : 14500 * N ≤ N ^ 6 * N := Nat.mul_le_mul_right _ hc14
    rw [← pow_succ, show 6 + 1 = 7 by rfl] at h14n
    omega
  have h130 : 200 * N ^ 76 ≤ N ^ 80 := by
    have : 200 ≤ N ^ 4 := le_trans (by norm_num : 200 ≤ 6 ^ 4) (Nat.pow_le_pow_left hN 4)
    calc 200 * N ^ 76 ≤ N ^ 4 * N ^ 76 := Nat.mul_le_mul_right _ this
      _ = N ^ 80 := by rw [← pow_add]
  constructor
  · unfold tvParamsMem tvPBodyMem tvPSB tvPEX; omega
  · unfold tvParamsTime tvPBodyTime tvPTX; omega

theorem tvCert_snd (M : ℕ) (prm : StageAuditParam (tvParams M).D (tvParams M).a (tvParams M).wT
      (tvParams M).wH (tvParams M).Q (tvParams M).T (tvParams M).b)
    (tbl : Array (Array Bool)) (wf : ℕ → Bool) (off : ℕ) (xPt : Fin (tvParams M).b → ℕ)
    (rep : ℕ) : (tvCert M (tvParams M) prm tbl wf off xPt rep).2 = tvCertStride (tvParams M) := by
  have ha : (tvParams M).a = ((tvParams M).b + 1) * (tvParams M).m := rfl
  unfold tvCert
  rw [dif_pos ha]
  rfl

theorem tvCertStride_le {M : ℕ} (_hM : 4 ≤ M) {W : ℕ} (h : TvArithHyp M W) :
    tvCertStride (tvParams M) ≤ (M + 2) ^ 100 := by
  have h1 := tvA_wwin h
  unfold tvCertStride
  omega

theorem tvParams_k_le_b (M : ℕ) : (tvParams M).k ≤ (tvParams M).b := by
  have hb : (tvParams M).b = 2 * (2 * (tvParams M).k + 3 * (tvParams M).cfgBits) := rfl
  omega

theorem tvParams_k_eq (M : ℕ) : (tvParams M).k = natRoot200 M := rfl

theorem tvParams_n_eq (M : ℕ) : (tvParams M).n = M / 2 := rfl

theorem tvParams_jReqBits_pow {M : ℕ} (_hM : 4 ≤ M) (hJ : (tvParams M).J ≤ M) :
    2 ^ (tvParams M).jReqBits ≤ 2 * (M + 2) := by
  change 2 ^ Nat.clog 2 ((tvParams M).J + 2) ≤ 2 * (M + 2)
  exact le_trans (tvB_pow_clog_le (by omega)) (by omega)

theorem tvParams_coordBits_pow {M : ℕ} (hM : 4 ≤ M) :
    2 ^ (tvParams M).coordBits ≤ 84 * (M + 2) := by
  obtain ⟨-, -, -, -, -, hm, -⟩ := tvB_lin hM
  change 2 ^ Nat.clog 2 ((tvParams M).m + 2) ≤ 84 * (M + 2)
  exact le_trans (tvB_pow_clog_le (by omega)) (by omega)

theorem tvPatStep_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin (tvParams M).a))
    (pst : Bool × ℕ × Array Bool) (pat : ℕ) :
    (tvPatStep M x w (tvParams M) jj stored e cmn pst pat).2.1 ≤
      pst.2.1 + 2 * ((tvParams M).m + tvCertStride (tvParams M)) := by
  unfold tvPatStep tvPatStepG
  cases hb : pst.1
  · simp
  · dsimp only
    rcases unpackFieldQuery (tvParams M).m (tvParams M).b _ with ⟨xPt, uVal⟩
    rcases t5StageQueries (tvParams M).b _ xPt with ⟨⟨j1, q1⟩, ⟨j2, q2⟩⟩
    dsimp only
    split_ifs <;>
      try rw [show (tvCert M (tvParams M) _ _ _ _ _ _).2 = tvCertStride (tvParams M) from
        tvCert_snd M _ _ _ _ _ _]
    all_goals
      try simp only [tvCert_snd]
      omega

theorem tvPatFold_cur_le (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin (tvParams M).a)) (cur0 : ℕ) :
    (tvPatFoldG M x w (tvParams M) (tvCert M (tvParams M)) (tvAddr (tvParams M)) jj stored e cmn
      cur0).2.1 ≤ cur0 + 2 ^ cmn.length * (2 * ((tvParams M).m + tvCertStride (tvParams M))) := by
  unfold tvPatFoldG
  have hgen : ∀ (xs : List ℕ) (st : Bool × ℕ × Array Bool),
      (xs.foldl (tvPatStep M x w (tvParams M) jj stored e cmn) st).2.1 ≤
        st.2.1 + xs.length * (2 * ((tvParams M).m + tvCertStride (tvParams M))) := by
    intro xs; induction xs with
    | nil => intro st; simp
    | cons a xs ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      rw [Nat.succ_mul xs.length]
      have h1 := ih (tvPatStep M x w (tvParams M) jj stored e cmn st a)
      have h2 := tvPatStep_cur_le M x w jj stored e cmn st a
      omega
  simpa [List.length_range, tvPatStep] using hgen (List.range (2 ^ cmn.length))
    (true, cur0, Array.mkEmpty (2 ^ cmn.length))

private theorem tvEntryFold_inv (M : ℕ) (x : Fin M → Bool) (w : List Bool) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (cur0 : ℕ) (k : ℕ) :
    let r := (List.range k).foldl (tvEntryStep M x w (tvParams M) jj stored)
      (true, cur0, Array.mkEmpty (tvParams M).tblEntries)
    r.2.1 ≤ cur0 + k * (2 ^ 30 * (2 * ((tvParams M).m + tvCertStride (tvParams M)))) ∧
    (∀ i, i < r.2.2.size →
      (findCommonRows (tvParams M).irredQ (tvParams M).logQ (tvParams M).a i
        (tvTargetPoly M x (tvParams M) jj)).length ≤ 30) ∧
    (r.1 = true → r.2.2.size = k) := by
  set p := tvParams M
  set pc := 2 * (p.m + tvCertStride p)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    set est := (List.range k).foldl (tvEntryStep M x w p jj stored)
      (true, cur0, Array.mkEmpty p.tblEntries)
    obtain ⟨hcur, hsh, hsz⟩ := ih
    rw [tvEntryStep_eq]
    cases hb : est.1
    · simp only [Bool.not_false, ↓reduceIte]
      rw [Nat.succ_mul k]
      exact ⟨by omega, hsh, fun h => by rw [hb] at h; cases h⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hgt
      · refine ⟨by rw [Nat.succ_mul k]; dsimp only; omega, hsh, fun h => by cases h⟩
      · have hpf := tvPatFold_cur_le M x w jj stored k
          (findCommonRows p.irredQ p.logQ p.a k (tvTargetPoly M x p jj)) est.2.1
        have h2 : 2 ^ (findCommonRows p.irredQ p.logQ p.a k
            (tvTargetPoly M x p jj)).length ≤ 2 ^ 30 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : _ * pc ≤ 2 ^ 30 * pc := Nat.mul_le_mul_right pc h2
        unfold tvEntryFin
        have hpf' : ((List.range (2 ^ (findCommonRows p.irredQ p.logQ p.a k
            (tvTargetPoly M x p jj)).length)).foldl
            (tvPatStep M x w p jj stored k
              (findCommonRows p.irredQ p.logQ p.a k (tvTargetPoly M x p jj)))
            (true, est.2.1, Array.mkEmpty (2 ^ (findCommonRows p.irredQ p.logQ p.a k
              (tvTargetPoly M x p jj)).length))).2.1 ≤
            est.2.1 + 2 ^ 30 * pc := le_trans hpf (Nat.add_le_add_left hmul _)
        refine ⟨le_trans hpf' (by rw [Nat.succ_mul k]; omega),
          fun i hi => ?_, fun _ => by simp [hsz hb]⟩
        simp only [Array.size_push] at hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
        · exact hsh i hilt
        · rw [hieq, hsz hb]; omega

theorem tvAudit_cur_and_shape (M : ℕ) (x : Fin M → Bool) (w : List Bool) (stop : ℕ)
    (hstop : stop < (tvParams M).J) :
    let p := tvParams M
    let r := tvAudit M x w p stop
    r.2.1 ≤ (stop + 1) * (p.tblEntries * (2 ^ 30 * (2 * (p.m + tvCertStride p)))) ∧
    (∀ j, j < stop + 1 → ∀ e, e < p.tblEntries →
      (findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p j)).length ≤ 30 ∨
      ((r.2.2.getD j #[]).getD e #[]).size = 0) := by
  set p := tvParams M
  set ec := p.tblEntries * (2 ^ 30 * (2 * (p.m + tvCertStride p)))
  have hgen : ∀ k, k ≤ stop + 1 →
      let st := (List.range k).foldl (tvStageStep M x w p) (true, 0, Array.mkEmpty (stop + 1))
      st.2.1 ≤ k * ec ∧
      (∀ j, j < st.2.2.size → ∀ e, e < p.tblEntries →
        (findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p j)).length ≤ 30 ∨
        ((st.2.2.getD j #[]).getD e #[]).size = 0) ∧
      (st.1 = true → st.2.2.size = k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_concat]
      set st := (List.range k).foldl (tvStageStep M x w p) (true, 0, Array.mkEmpty (stop + 1))
      obtain ⟨hcur, hsh, hsz⟩ := ih (by omega)
      rw [tvStageStep_eq]
      cases hb : st.1
      · simp only [Bool.not_false, ↓reduceIte]
        rw [Nat.succ_mul k]
        exact ⟨by omega, hsh, fun h => by rw [hb] at h; cases h⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hmin : min k (p.J - 1) = k := by omega
        rw [hmin]
        obtain ⟨hecur, hesh, _⟩ := tvEntryFold_inv M x w k st.2.2 st.2.1 p.tblEntries
        have hecur' : ((List.range p.tblEntries).foldl (tvEntryStep M x w p k st.2.2)
            (true, st.2.1, Array.mkEmpty p.tblEntries)).2.1 ≤ st.2.1 + ec := hecur
        unfold tvStageFin
        rcases hres : (List.range p.tblEntries).foldl (tvEntryStep M x w p k st.2.2)
            (true, st.2.1, Array.mkEmpty p.tblEntries) with ⟨ok', c', tbl'⟩
        rw [hres] at hecur' hesh
        refine ⟨by rw [Nat.succ_mul k]; dsimp only at hecur' ⊢; omega, fun j hj e he => ?_,
          fun _ => by simp [hsz hb]⟩
        simp only [Array.size_push] at hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · have hg : (st.2.2.push tbl').getD j #[] = st.2.2.getD j #[] := by
            rw [Array.getD, Array.getD, dif_pos (by simp; omega), dif_pos hjlt]
            exact Array.getElem_push_lt hjlt
          rw [hg]; exact hsh j hjlt e he
        · have hg : (st.2.2.push tbl').getD j #[] = tbl' := by
            simp [Array.getD, hjeq]
          rw [hg, hjeq, hsz hb]
          by_cases hes : e < tbl'.size
          · exact Or.inl (hesh e hes)
          · right; simp [Array.getD, hes]
  set r := (List.range (stop + 1)).foldl (tvStageStep M x w p) (true, 0, Array.mkEmpty (stop + 1))
  obtain ⟨hcur, hsh, _⟩ := hgen (stop + 1) le_rfl
  dsimp only
  rw [show tvAudit M x w p stop = r from tvAudit_eq M x w p stop]
  refine ⟨hcur, fun j hj e he => ?_⟩
  by_cases hjs : j < r.2.2.size
  · exact hsh j hjs e he
  · right
    have : r.2.2.getD j #[] = #[] := by simp [Array.getD, hjs]
    rw [this]; rfl

theorem tvAudit_cur_poly_le {M W : ℕ} (hM : 4 ≤ M) (h : TvArithHyp M W) (x : Fin M → Bool)
    (w : List Bool) (stop : ℕ) (hstop : stop < (tvParams M).J) :
    (tvAudit M x w (tvParams M) stop).2.1 ≤ (M + 2) ^ 125 := by
  set N := M + 2
  have hN : 6 ≤ N := by omega
  have hJ := tvValid_J_le h.hv
  have htbl := tvB_tbl hM
  obtain ⟨-, -, -, -, -, hm, -⟩ := tvB_lin hM
  have hstr := tvCertStride_le hM h
  have h1 := (tvAudit_cur_and_shape M x w stop hstop).1
  have hpc : 2 * ((tvParams M).m + tvCertStride (tvParams M)) ≤ N ^ 102 := by
    have ha : (tvParams M).m ≤ N ^ 4 := by
      have h40 : 40 ≤ N ^ 3 := le_trans (by norm_num : 40 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3)
      calc (tvParams M).m ≤ 40 * N := hm
        _ ≤ N ^ 3 * N := Nat.mul_le_mul_right _ h40
        _ = N ^ 4 := by rw [← pow_succ]
    have hstr' : tvCertStride (tvParams M) ≤ N ^ 100 := hstr
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add ha hstr')) (by
      have h4 : N ^ 4 ≤ N ^ 100 := tm_pow_le hN (by omega)
      have hs0 : 6 * N ^ 100 ≤ N ^ 101 := tm_pow_step hN 100
      have hs1 : 6 * N ^ 101 ≤ N ^ 102 := tm_pow_step hN 101
      omega)
  have h30 : 2 ^ 30 ≤ N ^ 15 := tm_two_pow_le hN 15
  have htb : (tvParams M).tblEntries ≤ N ^ 7 := by
    have : 226 ≤ N ^ 4 := le_trans (by norm_num : 226 ≤ 6 ^ 4) (Nat.pow_le_pow_left hN 4)
    calc (tvParams M).tblEntries ≤ 226 * N ^ 3 := htbl
      _ ≤ N ^ 4 * N ^ 3 := Nat.mul_le_mul_right _ this
      _ = N ^ 7 := by rw [← pow_add]
  calc (tvAudit M x w (tvParams M) stop).2.1
      ≤ N * (N ^ 7 * (N ^ 15 * N ^ 102)) := le_trans h1
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul htb (Nat.mul_le_mul h30 hpc)))
    _ = N ^ 125 := by rw [← pow_add, ← pow_add, ← pow_succ']

theorem tvRangeOk_of_paramsValid {M : ℕ} {x : Fin M → Bool} {p : TVParams}
    (hpv : tvParamsValid M x p = true) {j : ℕ} (hj : j < p.J) : TvRangeOk M x p j := by
  unfold tvParamsValid at hpv
  have h := List.all_eq_true.mp hpv j (List.mem_range.mpr hj)
  have hd := (Bool.and_eq_true _ _).mp h |>.1
  unfold TvRangeOk; exact of_decide_eq_true hd

theorem tvMode0PayOk_bounds {M : ℕ} {x : Fin M → Bool} {p : TVParams}
    (h : tvMode0PayOk M x p = true) :
    readFinBE (tvPay M x) p.jReqBits 0 < p.J ∧
    readFinBE (tvPay M x) p.coordBits p.jReqBits < p.m ∧
    p.jReqBits + p.coordBits + p.b * p.m ≤ p.n := by
  unfold tvMode0PayOk at h
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

private theorem extractJobStream_len_le (w k : ℕ) (f : ℕ → Bool) (tot : ℕ) :
    ∀ fuel pos, (extractJobStream w k f tot pos fuel).length ≤ tot - pos := by
  intro fuel; induction fuel with
  | zero => intro pos; simp [extractJobStream]
  | succ fuel ih =>
    intro pos
    unfold extractJobStream
    dsimp only
    split_ifs with h1 h2
    · simp only [List.length_cons]
      have := ih (pos + 1 + w + readBigEndian w f (pos + 1))
      omega
    · simp
    · simp

theorem extractDiagJobs_length_le (M : ℕ) (pay : Fin (M / 2) → Bool) :
    (extractDiagJobs M pay).length ≤ M := by
  unfold extractDiagJobs; dsimp only
  split_ifs with h1 h2 h3
  · have hu : readFinBE pay (64 * Nat.clog 2 (M / 2 + 2))
        (2 * (64 * Nat.clog 2 (M / 2 + 2))) ≤ M / 2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    exact le_trans (extractJobStream_len_le _ _ _ _ _ 0) (by omega)
  · simp
  · simp
  · simp

theorem tvPay_tvDataX (cfg : MiniCfg) (dataBits : ℕ → Bool) :
    tvPay cfg.M (tvDataX cfg dataBits) = fun j : Fin (cfg.M / 2) => dataBits (1 + j.1) := by
  funext j
  have hlt : 1 + j.1 < cfg.M := by have := cfg.hM4; have := j.2; omega
  simp [tvPay, tvX, tvDataX, hlt]

private theorem tm_cert_aux (a b X Y : ℕ) (h : Y + (a + b) ≤ X) :
    a + (X + Y + b) ≤ 2 * X := by omega

theorem tvCertMem_le {M : ℕ} (hM : 4 ≤ M) : tvCertMem M ≤ 2 * (M + 2) ^ 104 := by
  have hN : 6 ≤ M + 2 := by omega
  have hc21 : 21118 ≤ (M + 2) ^ 6 :=
    le_trans (by norm_num : 21118 ≤ 6 ^ 6) (Nat.pow_le_pow_left hN 6)
  have h21n : 21118 * (M + 2) ≤ (M + 2) ^ 7 := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ]; exact Nat.mul_le_mul_right _ hc21
  have hlin : 1000 * (M + 2) + (16 + 4 + 14 * 7 + 20000) ≤ 21118 * (M + 2) := by omega
  exact tm_cert_aux (16 + 4 + 14 * 7) 20000 ((M + 2) ^ 104) (1000 * (M + 2))
    (le_trans hlin (le_trans h21n (tm_pow_le hN (by omega))))

theorem tvCertTime_le {M : ℕ} (hM : 4 ≤ M) : tvCertTime M ≤ 2 * (M + 2) ^ 104 := by
  have hN : 6 ≤ M + 2 := by omega
  have hc21 : 21118 ≤ (M + 2) ^ 6 :=
    le_trans (by norm_num : 21118 ≤ 6 ^ 6) (Nat.pow_le_pow_left hN 6)
  have h21n : 21118 * (M + 2) ≤ (M + 2) ^ 7 := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ]; exact Nat.mul_le_mul_right _ hc21
  have hlin : 1000 * (M + 2) + (2 + 6 * 7 + 20000) ≤ 21118 * (M + 2) := by omega
  exact tm_cert_aux (2 + 6 * 7) 20000 ((M + 2) ^ 104) (1000 * (M + 2))
    (le_trans hlin (le_trans h21n (tm_pow_le hN (by omega))))

theorem t5Mem_le {M : ℕ} (hM : 4 ≤ M) : t5Mem (natRoot200 M) ≤ (M + 2) ^ 20 := by
  set N := M + 2
  have hN : 6 ≤ N := by omega
  have hk := natRoot200_le M
  have h4 : (natRoot200 M + 2) ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hc : 26000000 ≤ N ^ 10 :=
    le_trans (by norm_num : 26000000 ≤ 6 ^ 10) (Nat.pow_le_pow_left hN 10)
  have h14 : 26000000 * (natRoot200 M + 2) ^ 4 ≤ N ^ 14 := by
    calc _ ≤ N ^ 10 * N ^ 4 := Nat.mul_le_mul hc h4
      _ = N ^ 14 := by rw [← pow_add]
  have h20 : 2 * N ^ 14 ≤ N ^ 20 := by
    have hs : 6 * N ^ 14 ≤ N ^ 15 := tm_pow_step hN 14
    have h15 : N ^ 15 ≤ N ^ 20 := tm_pow_le hN (by omega)
    omega
  have : 42 ≤ N ^ 14 :=
    le_trans (le_trans (by norm_num : 42 ≤ 6 ^ 3) (Nat.pow_le_pow_left hN 3))
      (tm_pow_le hN (by omega))
  unfold t5Mem t5BodyMem; omega

theorem t5Time_le {M : ℕ} (hM : 4 ≤ M) : t5Time (natRoot200 M) ≤ (M + 2) ^ 20 := by
  have h := t5Mem_le hM
  unfold t5Time t5BodyTime
  unfold t5Mem t5BodyMem at h
  omega

theorem nat_band_one_eq_testBit (n i : ℕ) :
    ((n >>> i) &&& 1) = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  cases h : (n >>> i) % 2 with
  | zero => simp [h]
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; simp [h]

theorem nat_band_one_eq_gfLambda (n : ℕ) : (n &&& 1) = if gfLambda n then 1 else 0 := by
  unfold gfLambda
  rw [Nat.and_one_is_mod]
  cases h : n % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

theorem band_01 (a b : Bool) :
    ((if a then 1 else 0) &&& (if b then 1 else 0)) = if a && b then 1 else 0 := by
  cases a <;> cases b <;> rfl

theorem readBE_pay_eq (cfg : MiniCfg) (dataBits : ℕ → Bool) (len off : ℕ) :
    readBigEndian len (fun i => if i < cfg.M / 2 then dataBits (1 + i) else false) off =
      readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) len off :=
  (readFinBE_tvPay cfg dataBits len off).symm

theorem list_take_succ_getElem {α : Type} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] :=
  List.take_add_one .. |>.trans (by simp [List.getElem?_eq_getElem hi])

theorem tvJobPref_inv (M : ℕ) (x : Fin M → Bool) (w : List Bool)
    (stored : Array (Array (Array Bool))) {k : ℕ} (jobs : List (Fin k → Bool)) (w0 : ℕ) (i : ℕ)
    (hi : i ≤ jobs.length) :
    let p := tvParams M
    let r := (jobs.take i).foldl (tvJobStep M x w p stored) (true, w0, [])
    r.2.1 ≤ w0 + i * (p.m + tvCertStride p) ∧ r.2.2.length ≤ i ∧
    (r.1 = true → r.2.2.map Prod.fst = jobs.take i) := by
  set p := tvParams M
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only
    rw [list_take_succ_getElem jobs hi, List.foldl_concat]
    obtain ⟨hc, hl, hm⟩ := ih (by omega)
    set r := (jobs.take i).foldl (tvJobStep M x w p stored) (true, w0, [])
    unfold tvJobStep tvJobStepG
    cases hb : r.1
    · simp only [Bool.not_false, ↓reduceIte, Nat.succ_mul]
      exact ⟨by omega, by omega, fun h => by rw [hb] at h; cases h⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.succ_mul, List.length_append,
        List.length_singleton, List.map_append, List.map_singleton]
      rw [tvCert_snd, show tvCertStride (tvParams M) = tvCertStride p from rfl]
      exact ⟨by omega, by omega, fun _ => by rw [hm hb]⟩

end PureBounds

/-! ## Framed-block execution helpers (`MiniStateOk` / `FrameInv`) -/

section DSL

/-- Instruction combinators for `K`-local framed `MiniVM` blocks. -/
def tmSet {K : ℕ} (i : Fin K) (e : MiniExpr K) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)

def tmCall {K : ℕ} (off : ℕ) (es : List (MiniExpr K)) (i : Fin K) : List MiniInstr :=
  seqMini (compileArgs 0 es) (seqMini [⟨.call, off⟩] (setLocalProg 0 i.1))

def tmAlloc {K : ℕ} (i : Fin K) (nE : MiniExpr K) : List MiniInstr :=
  seqMini (nE.compile 0) (seqMini [⟨.alloc, 0⟩] (setLocalProg 0 i.1))

def tmStore {K : ℕ} (aE vE : MiniExpr K) : List MiniInstr :=
  seqMini (aE.compile 0) (seqMini (vE.compile 1) [⟨.store, 0⟩])

def tmIf {K : ℕ} (cE : MiniExpr K) (bZero bNz : List MiniInstr) : List MiniInstr :=
  seqMini (cE.compile 0) (ifJzMini bZero bNz)

def tmWhile {K : ℕ} (cE : MiniExpr K) (body : List MiniInstr) : List MiniInstr :=
  whileMini (cE.compile 0) body

def tmRet {K : ℕ} (e : MiniExpr K) : List MiniInstr :=
  seqMini (e.compile 0) freeFrameProg

/-- Expression loading `mem[ptr + idx]`. -/
def tmIdx {K : ℕ} (p v : MiniExpr K) : MiniExpr K := .load (.bin .add p v)

/-- Expression `(1 - (wLen < cur))`, equal to `1` iff `cur ≤ wLen`. -/
def tmLeWit {K : ℕ} (curE : MiniExpr K) : MiniExpr K :=
  .bin .sub (.const 1) (.bin .lt .witLen curE)

/-- Expression for `tvCertStride p` given parameter-record local `iP`. -/
def tmStrideE {K : ℕ} (iP : Fin K) : MiniExpr K :=
  let mE := slotE iP 3
  let bE := slotE iP 7
  let dE := slotE iP 10
  let tE := slotE iP 20
  let qE := .bin .shl (.const 1) mE
  let coeffE := .bin .mul (.bin .add (.bin .mul (.const 2) bE) (.const 1)) mE
  let perT := .bin .add coeffE (.bin .mul (.bin .mul qE qE) (.bin .add (.const 1) dE))
  .bin .add tE (.bin .mul tE perT)

/-- Convenience predicate combining `MiniExpr.safe` and `MiniExpr.eval`. -/
def TmOk {K : ℕ} (cfg : MiniCfg) (witBits : ℕ → Bool) (mem : List ℕ) (env : Fin K → ℕ)
    (e : MiniExpr K) (v : ℕ) : Prop :=
  e.safe cfg witBits mem env ∧ e.eval cfg witBits mem env = v

section ExprLemmas

variable {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {env : Fin K → ℕ}

theorem tmOk_const {c : ℕ} (h : c < 2 ^ cfg.W) : TmOk cfg witBits mem env (.const c) c :=
  ⟨h, rfl⟩

theorem tmOk_var (i : Fin K) : TmOk cfg witBits mem env (.var i) (env i) := ⟨trivial, rfl⟩

theorem tmOk_dataLen : TmOk cfg witBits mem env .dataLen cfg.M := ⟨trivial, rfl⟩

theorem tmOk_witLen : TmOk cfg witBits mem env .witLen cfg.wLen := ⟨trivial, rfl⟩

theorem tmOk_congr {e : MiniExpr K} {v v' : ℕ} (h : TmOk cfg witBits mem env e v) (he : v = v') :
    TmOk cfg witBits mem env e v' := he ▸ h

theorem tmOk_add {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) (h : v1 + v2 < 2 ^ cfg.W) :
    TmOk cfg witBits mem env (.bin .add e1 e2) (v1 + v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, by simp [MiniBinSafe, h1.2, h2.2, h]⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_sub {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) :
    TmOk cfg witBits mem env (.bin .sub e1 e2) (v1 - v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_mul {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) (h : v1 * v2 < 2 ^ cfg.W) :
    TmOk cfg witBits mem env (.bin .mul e1 e2) (v1 * v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, by simp [MiniBinSafe, h1.2, h2.2, h]⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_lt {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) :
    TmOk cfg witBits mem env (.bin .lt e1 e2) (if v1 < v2 then 1 else 0) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_eq {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) :
    TmOk cfg witBits mem env (.bin .eq e1 e2) (if v1 = v2 then 1 else 0) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_band {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) :
    TmOk cfg witBits mem env (.bin .band e1 e2) (v1 &&& v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_shr {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TmOk cfg witBits mem env e1 v1)
    (h2 : TmOk cfg witBits mem env e2 v2) :
    TmOk cfg witBits mem env (.bin .shr e1 e2) (v1 >>> v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩,
    by simp [MiniExpr.eval, miniBinEval, h1.2, h2.2]⟩

theorem tmOk_shl1 {e2 : MiniExpr K} {v2 : ℕ} (h2 : TmOk cfg witBits mem env e2 v2)
    (h : 2 ^ v2 < 2 ^ cfg.W) : TmOk cfg witBits mem env (.bin .shl (.const 1) e2) (2 ^ v2) := by
  have h1 : 1 < 2 ^ cfg.W := lt_of_le_of_lt (Nat.one_le_two_pow) h
  refine ⟨⟨by simp [isMiniBinOp], h1, h2.1, ?_⟩, ?_⟩
  · change 1 = 0 ∨ 1 <<< e2.eval cfg witBits mem env < 2 ^ cfg.W
    rw [h2.2, Nat.shiftLeft_eq, Nat.one_mul]; exact Or.inr h
  · change 1 <<< e2.eval cfg witBits mem env = 2 ^ v2
    rw [h2.2, Nat.shiftLeft_eq, Nat.one_mul]

theorem tmOk_load {e : MiniExpr K} {a : ℕ} (h : TmOk cfg witBits mem env e a)
    (ha : a < mem.length) (hne : a ≠ cfg.M) :
    TmOk cfg witBits mem env (.load e) (mem.getD a 0) :=
  ⟨⟨h.1, by rw [h.2]; exact ha, by rw [h.2]; exact hne⟩,
    by simp [MiniExpr.eval, h.2]⟩

theorem tmOk_slot {iP : Fin K} {P i : ℕ} {p : TVParams} (hP : env iP = P)
    (hm : TVParamsMemOk cfg mem P p) (hi : i < tvSlots) :
    TmOk cfg witBits mem env (slotE iP i) (p.slot i) :=
  let h := slotE_eval_safe (witBits := witBits) hP hm hi
  ⟨h.2, h.1⟩

theorem tmOk_leWit {e : MiniExpr K} {v : ℕ} (h : TmOk cfg witBits mem env e v) :
    TmOk cfg witBits mem env (tmLeWit e) (if v ≤ cfg.wLen then 1 else 0) := by
  have h1 : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  refine tmOk_congr (tmOk_sub (tmOk_const h1) (tmOk_lt tmOk_witLen h)) ?_
  by_cases hle : cfg.wLen < v <;> simp [hle, show (v ≤ cfg.wLen) ↔ ¬ cfg.wLen < v by omega]

theorem tmOk_stride {iP : Fin K} {P : ℕ} (hP : env iP = P)
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M)) (ha : TvArithHyp cfg.M cfg.W) :
    TmOk cfg witBits mem env (tmStrideE iP) (tvCertStride (tvParams cfg.M)) := by
  have hf := tvFacts_of_hyp ha
  obtain ⟨q1, q2, q3, _, _, _, q7, _, q9, q10, _, q12⟩ := hf.hq
  have hD := hf.hD.1
  have h1W : 1 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have h2W : 2 < 2 ^ cfg.W :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hTle : (tvParams cfg.M).T ≤ (tvParams cfg.M).T *
      ((2 * (tvParams cfg.M).b + 1) * (tvParams cfg.M).m +
        2 ^ (tvParams cfg.M).m * 2 ^ (tvParams cfg.M).m * (1 + (tvParams cfg.M).D)) :=
    Nat.le_mul_of_pos_right _ (by have := Nat.two_pow_pos (tvParams cfg.M).m; nlinarith)
  have hsum : tvCertStride (tvParams cfg.M) < 2 ^ cfg.W :=
    lt_of_le_of_lt (tvCertStride_le cfg.hM4 ha) hf.capsW.2.1
  have h1D : 1 + (tvParams cfg.M).D < 2 ^ cfg.W := by
    have : 1 + (tvParams cfg.M).D ≤ 2 ^ (tvParams cfg.M).m * 2 ^ (tvParams cfg.M).m *
        (1 + (tvParams cfg.M).D) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hmE : TmOk cfg witBits mem env (slotE iP 3) (tvParams cfg.M).m :=
    tmOk_slot (witBits := witBits) hP hm (i := 3) (by decide)
  have hbE : TmOk cfg witBits mem env (slotE iP 7) (tvParams cfg.M).b :=
    tmOk_slot (witBits := witBits) hP hm (i := 7) (by decide)
  have hdE : TmOk cfg witBits mem env (slotE iP 10) (tvParams cfg.M).D :=
    tmOk_slot (witBits := witBits) hP hm (i := 10) (by decide)
  have htE : TmOk cfg witBits mem env (slotE iP 20) (tvParams cfg.M).T :=
    tmOk_slot (witBits := witBits) hP hm (i := 20) (by decide)
  have hqE := tmOk_shl1 hmE q12
  have hc1 := tmOk_mul (tmOk_const h2W) hbE q7
  have hc2 := tmOk_add hc1 (tmOk_const h1W) (by omega)
  have hc3 := tmOk_mul hc2 hmE (by omega)
  have hqq := tmOk_mul hqE hqE q2
  have hqqd := tmOk_mul hqq (tmOk_add (tmOk_const h1W) hdE h1D) q3
  have hper := tmOk_add hc3 hqqd q9
  have htm := tmOk_mul htE hper q10
  exact tmOk_add htE htm hsum

theorem tmStrideE_cost {K : ℕ} (iP : Fin K) :
    (tmStrideE iP).memCost ≤ 200 ∧ (tmStrideE iP).timeCost ≤ 100 := by
  simp only [tmStrideE, slotE, MiniExpr.memCost, MiniExpr.timeCost]; omega

theorem tmOk_args_nil :
    argsSafe cfg witBits mem env ([] : List (MiniExpr K)) ∧
      evalArgs cfg witBits mem env [] = [] := ⟨trivial, rfl⟩

theorem tmOk_args_cons {e : MiniExpr K} {es : List (MiniExpr K)} {v : ℕ} {vs : List ℕ}
    (h : TmOk cfg witBits mem env e v)
    (hs : argsSafe cfg witBits mem env es ∧ evalArgs cfg witBits mem env es = vs) :
    argsSafe cfg witBits mem env (e :: es) ∧ evalArgs cfg witBits mem env (e :: es) = v :: vs :=
  ⟨⟨h.1, hs.1⟩, by simp only [evalArgs, List.map_cons, h.2]; exact congrArg (v :: ·) hs.2⟩

end ExprLemmas

/-- Standard `JI`-style invariant: `FrameInv` plus an extra pure/heap predicate `G env mem`. -/
def TmInv {K : ℕ} (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp : ℕ) (s0 : MiniState) (vs cs : List ℕ) (G : (Fin K → ℕ) → List ℕ → Prop)
    (Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv cfg Mut dataBits witBits fp K s0 (readEnv fp K s) vs cs Δ s ∧
  G (readEnv fp K s) s.mem

theorem tmInv_mono {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {G G' : (Fin K → ℕ) → List ℕ → Prop}
    {Δ Δ' : ℕ} {s : MiniState} (hG : ∀ env m, G env m → G' env m) (hΔ : Δ ≤ Δ')
    (h : TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ s) :
    TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ' s :=
  ⟨⟨h.1.1, h.1.2.1, by have := h.1.2.2; omega⟩, hG _ _ h.2⟩

theorem tmInv_with_pc {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {G : (Fin K → ℕ) → List ℕ → Prop}
    {Δ : ℕ} {s : MiniState} (p : ℕ) (h : TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ s) :
    TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ { s with pc := p } :=
  ⟨frameInv_with_pc p h.1, h.2⟩

theorem tmInv_safe {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {G : (Fin K → ℕ) → List ℕ → Prop}
    {Δ : ℕ} (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem) {s : MiniState}
    (h : TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ s) :
    cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem :=
  ⟨h.1.1.1.hLen, by have := h.1.2.2; omega⟩

theorem tmSet_ok {lib : List MiniInstr} {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {G G' : (Fin K → ℕ) → List ℕ → Prop} {i : Fin K} {e : MiniExpr K} {Δ Δ' : ℕ}
    (hB : s0.mem.length + Δ + e.memCost + 14 ≤ cfg.maxMem) (hΔ : Δ + e.memCost + 10 ≤ Δ')
    (hStep : ∀ env m, G env m →
      e.safe cfg witBits m env ∧
      ∀ s s', s.mem = m → MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s s' →
        G' (Function.update env i (e.eval cfg witBits m env)) s'.mem) :
    MiniStateOk lib (tmSet i e) cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (e.timeCost + 5) := by
  intro code hext
  refine (miniStateOk_setVar (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := K) (s0 := s0) (vs := vs) (cs := cs) (i := i) (e := e)
    (P := TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
    (Q := TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (envOf := readEnv fp K) (Δ := Δ)
    ?_ ?_) hext
  · intro s hs
    exact ⟨hs.1, (hStep _ _ hs.2).1, by have := hs.1.2.2; omega⟩
  · intro s s' hs hf' hfr
    have heq := miniFrameOk_readEnv_eq hf'.1
    exact ⟨⟨by rw [heq]; exact hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
      by rw [heq]; exact (hStep _ _ hs.2).2 s s' rfl hfr⟩

theorem tmCall_ok {sub lib : List MiniInstr} {entryOff K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {PreMem : List ℕ → List ℕ → Prop}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreF : ∀ m0 m1 a, MemMono cfg.M m0 m1 → PreMem m0 a → PreMem m1 a)
    (hPostF : ∀ m0 m1 m2 a res, MemMono cfg.M m0 m1 → PostMem m1 a m2 res → PostMem m0 a m2 res)
    (hPostS : ∀ m0 m1 m2 a res, PostMem m0 a m1 res → PostMem m0 a m2 res)
    (hOne : ∀ m0 a m1 res, PostMem m0 a m1 res → res.length = 1)
    {G G' : (Fin K → ℕ) → List ℕ → Prop} {i : Fin K} {es : List (MiniExpr K)}
    {Δ Δ' maxE maxT : ℕ}
    (hB : s0.mem.length + Δ + argsMemCost es + maxE + 20 ≤ cfg.maxMem)
    (hΔ : Δ + argsMemCost es + maxE + 12 ≤ Δ')
    (hStep : ∀ env m, G env m →
      let a := evalArgs cfg witBits m env es
      argsSafe cfg witBits m env es ∧ PreMem m a ∧ MemExtra a ≤ maxE ∧ TimeCost a ≤ maxT ∧
      ∀ s s' rv, s.mem = m → MemFrame cfg.M (fun x => fp ≤ x ∧ x < fp + K) s s' →
        PostMem m a s'.mem [rv] → G' (Function.update env i rv) s'.mem) :
    MiniStateOk lib (tmCall entryOff es i) cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (argsTimeCost es + maxT + 7) := by
  intro code hext
  refine (miniStateOk_callSet (lib := lib) (cfg := cfg) (Mut := Mut) (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (K := K) (s0 := s0) (vs := vs) (cs := cs) hSub
    (fun m0 m1 a hf hp => hPreF m0.mem m1.mem a (memMono_of_frameFalse hf) hp)
    (fun m a _ _ pc0 _ hp =>
      hPreF m.mem _ a (memMono_of_frameFalse (TransferCert.memFrame_callPush cfg m (pc0 + 1))) hp)
    (fun m0 m1 m2 a res hf01 _ hp => hPostF m0.mem m1.mem m2.mem a res
      (memMono_of_frameFalse hf01) hp)
    (fun m0 m1 m2 a res _ _ _ hp => hPostS m0.mem m1.mem m2.mem a res hp)
    hOne (i := i) (argEs := es)
    (P := TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
    (Q := TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ')
    (envOf := readEnv fp K) (Δ := Δ) (maxExtra := maxE) (maxTime := maxT) ?_ ?_) hext
  · intro s hs
    obtain ⟨has, hpre, hme, hmt, _⟩ := hStep _ _ hs.2
    exact ⟨hs.1, has, hpre, hme, hmt, by have := hs.1.2.2; omega⟩
  · intro s s' rv hs _args hf' hfr hp
    have heq := miniFrameOk_readEnv_eq hf'.1
    exact ⟨⟨by rw [heq]; exact hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
      by rw [heq]; exact (hStep _ _ hs.2).2.2.2.2 s s' rv rfl hfr hp⟩

theorem tmIf_ok {lib bZero bNz : List MiniInstr} {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {G G0 G1 G' : (Fin K → ℕ) → List ℕ → Prop} {cE : MiniExpr K} {Δ Δ0 Δ' b0 b1 : ℕ}
    (hB : s0.mem.length + Δ + cE.memCost + 12 ≤ cfg.maxMem) (hΔ0 : Δ + cE.memCost ≤ Δ0)
    (hB' : s0.mem.length + Δ' + 4 ≤ cfg.maxMem)
    (hCond : ∀ env m, G env m →
      cE.safe cfg witBits m env ∧
      (cE.eval cfg witBits m env = 0 → ∀ m', MemMono cfg.M m m' → G0 env m') ∧
      (cE.eval cfg witBits m env ≠ 0 → ∀ m', MemMono cfg.M m m' → G1 env m'))
    (hZero : MiniStateOk lib bZero cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G0 Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') b0)
    (hNz : MiniStateOk lib bNz cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G1 Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') b1) :
    MiniStateOk lib (tmIf cE bZero bNz) cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (cE.timeCost + max b0 b1 + 2) := by
  intro code hext
  refine (miniStateOk_ifExpr (lib := lib) (bThen := bZero) (bElse := bNz) (cfg := cfg)
    (Mut := Mut) (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K)
    (P := TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
    (Q := TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ')
    (BThen := b0) (BElse := b1) (readEnv fp K) cE vs cs ?_ ?_ ?_
    (fun _ h => tmInv_safe hB' h) (fun _ p h => tmInv_with_pc p h)) hext
  · intro s hs
    exact ⟨hs.1.1, (hCond _ _ hs.2).1, by have := hs.1.2.2; omega⟩
  · refine miniStateOk_mono (fun s ⟨sa, hsa, hev, hfs, hfr, hml⟩ => ?_) (fun _ h => h) le_rfl
      hZero
    have heq := miniFrameOk_readEnv_eq hfs
    exact ⟨⟨by rw [heq]; exact hfs, memFrame_false_to_frameMut hsa.1.2.1 hfr,
      by have := hsa.1.2.2; omega⟩,
      by rw [heq]; exact (hCond _ _ hsa.2).2.1 hev _ (memMono_of_frameFalse hfr)⟩
  · refine miniStateOk_mono (fun s ⟨sa, hsa, hev, hfs, hfr, hml⟩ => ?_) (fun _ h => h) le_rfl hNz
    have heq := miniFrameOk_readEnv_eq hfs
    exact ⟨⟨by rw [heq]; exact hfs, memFrame_false_to_frameMut hsa.1.2.1 hfr,
      by have := hsa.1.2.2; omega⟩,
      by rw [heq]; exact (hCond _ _ hsa.2).2.2 hev _ (memMono_of_frameFalse hfr)⟩

/-- Counted `while` loop (`i` from `0` to `n`) over `TmInv`. -/
theorem tmWhile_ok {lib body : List MiniInstr} {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (n : ℕ) (Inv : ℕ → (Fin K → ℕ) → List ℕ → Prop) (idxVar : Fin K)
    (cE : MiniExpr K) (Δ0 stepM stepT : ℕ)
    (hB : s0.mem.length + Δ0 + n * stepM + cE.memCost + 12 ≤ cfg.maxMem)
    (hC : ∀ i env m, i ≤ n → Inv i env m →
      env idxVar = i ∧ cE.safe cfg witBits m env ∧
      (cE.eval cfg witBits m env = 0 ↔ i = n) ∧
      ∀ m', MemMono cfg.M m m' → Inv i env m')
    (hStep : ∀ i, i < n →
      MiniStateOk lib body cfg dataBits witBits
        (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv i) (Δ0 + i * stepM + cE.memCost))
        (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv (i + 1)) (Δ0 + (i + 1) * stepM)) stepT) :
    MiniStateOk lib (tmWhile cE body) cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv 0) Δ0)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv n) (Δ0 + n * stepM + cE.memCost))
      ((n + 1) * (cE.timeCost + stepT + 2)) := by
  let IAll : MiniState → Prop := fun s =>
    ∃ i, i ≤ n ∧ TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv i) (Δ0 + i * stepM) s
  let BPre : MiniState → Prop := fun s =>
    ∃ i, i < n ∧ TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv i)
      (Δ0 + i * stepM + cE.memCost) s
  let Post : MiniState → Prop :=
    TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv n) (Δ0 + n * stepM + cE.memCost)
  let Var : MiniState → ℕ := fun s => n - readEnv fp K s idxVar
  have hw : MiniExecBlockOk lib (whileMini (cE.compile 0) body) cfg dataBits witBits IAll
      (fun _ s' => Post s') (fun s => (Var s + 1) * (cE.timeCost + stepT + 2)) :=
    miniStateOk_whileExpr (lib := lib) (bodyBlk := body) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K)
    IAll BPre Post Var (readEnv fp K) cE stepT vs cs
    (fun s ⟨i, hi, hs⟩ => ⟨hs.1.1, (hC i _ _ hi hs.2).2.1, by
      have := hs.1.2.2; have := Nat.mul_le_mul_right stepM hi; omega⟩)
    (fun hext off ms b rem hc hrel hlen hpc ⟨i, hi, hs⟩ hcont => by
      have hv1 : readEnv fp K ms idxVar = i := (hC i _ _ hi.le hs.2).1
      exact hStep i hi hext hc hrel hlen hpc hs fun ms' hpc' hs' => by
        have hv2 : readEnv fp K ms' idxVar = i + 1 := (hC (i + 1) _ _ hi hs'.2).1
        exact hcont ms' hpc' ⟨⟨i + 1, hi, hs'⟩, by dsimp only [Var]; omega⟩)
    (fun s s1 ⟨i, hi, hs⟩ hfr hml hfs hev => by
      have hin : i = n := (hC i _ _ hi hs.2).2.2.1.mp hev
      subst hin
      have heq := miniFrameOk_readEnv_eq hfs
      exact ⟨⟨by rw [heq]; exact hfs, memFrame_false_to_frameMut hs.1.2.1 hfr,
        by have := hs.1.2.2; omega⟩,
        by rw [heq]; exact (hC i _ _ hi hs.2).2.2.2 _ (memMono_of_frameFalse hfr)⟩)
    (fun s s1 ⟨i, hi, hs⟩ hfr hml hfs hev => by
      have hne : i ≠ n := mt (hC i _ _ hi hs.2).2.2.1.mpr hev
      have heq := miniFrameOk_readEnv_eq hfs
      have hi1 := (hC i _ _ hi hs.2).1
      refine ⟨⟨i, by omega, ⟨by rw [heq]; exact hfs, memFrame_false_to_frameMut hs.1.2.1 hfr,
        by have := hs.1.2.2; omega⟩,
        by rw [heq]; exact (hC i _ _ hi hs.2).2.2.2 _ (memMono_of_frameFalse hfr)⟩,
        by dsimp only [Var]; rw [heq, hi1]⟩)
    (fun _ _ _ ⟨i, hi, hs⟩ => ⟨hs.1.1.1.hLen, by
      have := hs.1.2.2; have := Nat.mul_le_mul_right stepM hi; omega⟩)
    (fun _ p ⟨i, hi, hs⟩ => ⟨i, hi, tmInv_with_pc p hs⟩)
    (fun _ _ => rfl)
    (fun _ p ⟨i, hi, hs⟩ => ⟨i, hi, tmInv_with_pc p hs⟩)
    (fun _ p hs => tmInv_with_pc p hs)
    (fun s ⟨i, hi, hs⟩ => by have := (hC i _ _ hi.le hs.2).1; dsimp only [Var]; omega)
  intro _code hext
  exact (miniExecBlockOk_mono
    (Pre' := TmInv cfg Mut dataBits witBits fp s0 vs cs (Inv 0) Δ0)
    (Post' := fun _ s' => Post s')
    (Cost' := fun _ => (n + 1) * (cE.timeCost + stepT + 2))
    (fun _ hs => ⟨0, Nat.zero_le n, by simpa using hs⟩)
    (fun _ _ _ h => h)
    (fun s hs => by
      have : Var s ≤ n := Nat.sub_le _ _
      exact Nat.mul_le_mul_right _ (by omega))
    hw) hext

theorem tmStore_ok {lib : List MiniInstr} {K : ℕ} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {G G' : (Fin K → ℕ) → List ℕ → Prop} {aE vE : MiniExpr K} {Δ Δ' : ℕ}
    (hB : s0.mem.length + Δ + aE.memCost + vE.memCost + 12 ≤ cfg.maxMem)
    (hΔ : Δ + aE.memCost + vE.memCost ≤ Δ')
    (hStep : ∀ env m, G env m →
      aE.safe cfg witBits m env ∧ vE.safe cfg witBits m env ∧
      let a := aE.eval cfg witBits m env
      let v := vE.eval cfg witBits m env
      Mut a ∧ ¬ (fp ≤ a ∧ a < fp + K) ∧ s0.mem.length ≤ a ∧ a < m.length ∧
      ∀ m' : List ℕ, m.length ≤ m'.length →
        (∀ idx, idx < m.length → idx ≠ a → idx ≠ cfg.M → m'[idx]? = m[idx]?) →
        m'[a]? = some v → G' env m') :
    MiniStateOk lib (tmStore aE vE) cfg dataBits witBits
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
      (TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (aE.timeCost + vE.timeCost + 1) := by
  intro code hext
  refine (FieldSubroutines.miniStateOk_store (lib := lib) (cfg := cfg) (Mut := Mut)
    (dataBits := dataBits) (witBits := witBits) (fp := fp) (K := K) (s0 := s0) (vs := vs)
    (cs := cs) (addrE := aE) (valE := vE)
    (P := TmInv cfg Mut dataBits witBits fp s0 vs cs G Δ)
    (Q := TmInv cfg Mut dataBits witBits fp s0 vs cs G' Δ') (envOf := readEnv fp K) (Δ := Δ)
    ?_ ?_) hext
  · intro s hs
    obtain ⟨ha, hv, h1, h2, h3, h4, _⟩ := hStep _ _ hs.2
    exact ⟨hs.1, ha, hv, by have := hs.1.2.2; omega, h1, h2, h3, h4⟩
  · intro s s' hs
    dsimp only
    intro hf' _ hpres hval
    have heq := miniFrameOk_readEnv_eq hf'.1
    have hlen' : s.mem.length ≤ s'.mem.length := by
      have ha4 := (hStep _ _ hs.2).2.2.2.2.2.1
      by_cases hlast : s.mem.length - 1 = aE.eval cfg witBits s.mem (readEnv fp K s)
      · exact Nat.le_of_lt_succ (by
          have : aE.eval cfg witBits s.mem (readEnv fp K s) < s'.mem.length := by
            by_contra hc; simp [List.getElem?_eq_none (le_of_not_gt hc)] at hval
          omega)
      · by_cases hm : s.mem.length - 1 = cfg.M
        · have := hf'.1.1.hLen; have := cfg.minAddr_ge; omega
        · have hp := hpres (s.mem.length - 1) (by omega) hlast hm
          have : s.mem.length - 1 < s'.mem.length := by
            by_contra hc
            rw [List.getElem?_eq_none (le_of_not_gt hc),
              List.getElem?_eq_getElem (by omega)] at hp
            cases hp
          omega
    exact ⟨⟨by rw [heq]; exact hf'.1, hf'.2.1, by have := hf'.2.2; omega⟩,
      by rw [heq]; exact (hStep _ _ hs.2).2.2.2.2.2.2 s'.mem hlen' hpres hval⟩

end DSL


section MemHelpers

theorem memMono_stepFrame {M fp K : ℕ} {orig s s' : MiniState}
    (horig : orig.mem.length ≤ fp) (hm : MemMono M orig.mem s.mem)
    (hfr : MemFrame M (fun a => fp ≤ a ∧ a < fp + K) s s') : MemMono M orig.mem s'.mem :=
  ⟨le_trans hm.1 hfr.1, fun a ha hne =>
    (hfr.2 a (lt_of_lt_of_le ha hm.1) (by omega) hne).trans (hm.2 a ha hne)⟩

theorem memMono_stepStore {M n addr : ℕ} {orig m m' : List ℕ}
    (horig : orig.length ≤ n) (haddr : n ≤ addr) (hm : MemMono M orig m)
    (hlen : m.length ≤ m'.length)
    (hpres : ∀ idx, idx < m.length → idx ≠ addr → idx ≠ M → m'[idx]? = m[idx]?) :
    MemMono M orig m' :=
  ⟨le_trans hm.1 hlen, fun a ha hne =>
    (hpres a (lt_of_lt_of_le ha hm.1) (by omega) hne).trans (hm.2 a ha hne)⟩

theorem memFrame_orig_getD {M : ℕ} {m0 m1 : List ℕ} (hm : MemMono M m0 m1) {a : ℕ}
    (ha : a < m0.length) (hne : a ≠ M) : m1.getD a 0 = m0.getD a 0 :=
  memMono_getD hm ha hne

end MemHelpers

end Superlinear.ComputationBridge.TransferMode
