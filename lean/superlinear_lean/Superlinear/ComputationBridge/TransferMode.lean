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
public import Superlinear.ComputationBridge.TransferModeOracle
public import Superlinear.ComputationBridge.TransferMode0
public import Superlinear.ComputationBridge.TransferMode1

@[expose] public section

namespace Superlinear.ComputationBridge.TransferMode

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

section Main

attribute [local irreducible] natRoot200 Nat.clog t5Schedule findIrredF2 readBigEndian
  readFieldElem checkT3MajorityCert findCommonRows extractDiagJobs diagHWithOracle tvAudit
  tvPadOk tvParamsValid tvMode0PayOk tvMode1 transferVerifies tvBody

/-- Mode dispatch given `auditOut :: okStop :: P :: schedOut :: vs` on the stack
(after `auditOk = 1`). -/
def tvMainDispatch (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [[⟨.pushConst, 0⟩], [⟨.load, 0⟩],
     ifJzMini (tvMode0Sub offs) (seqMini [⟨.call, offs.offJobs⟩] (tvMode1Sub offs))]

/-- Post-pre-audit branch given `okStop :: P :: schedOut :: vs` with `okStop = stop + 1`. -/
def tvMainRunAudit (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [[⟨.pick, 2⟩], [⟨.pushConst, 1⟩], [⟨.add, 0⟩], [⟨.load, 0⟩],
     [⟨.pick, 1⟩], [⟨.pushConst, 1⟩], [⟨.sub, 0⟩],
     [⟨.pick, 3⟩],
     [⟨.call, offs.offAudit⟩],
     [⟨.pick, 0⟩], [⟨.load, 0⟩],
     ifJzMini (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])
       (tvMainDispatch offs)]

/-- Branch given `J :: schedOut :: vs` with `J ≤ M`. -/
def tvMainSmallJ (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [[⟨.call, offs.offParams⟩],
     [⟨.pick, 0⟩],
     tvPreAuditSub offs,
     [⟨.pick, 0⟩],
     ifJzMini (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])
       (tvMainRunAudit offs)]

/-- Top-level zero-argument `MiniVM` subroutine returning
`[if transferVerifies cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) then 1 else 0]`. -/
def tvMainCode (offs : TVMainOffsets) : List MiniInstr :=
  seqListMini
    [[⟨.dataLen, 0⟩],
     [⟨.call, coreOffs.offNatRoot200⟩],
     [⟨.call, offs.offT5⟩],
     [⟨.pick, 0⟩], [⟨.load, 0⟩],
     [⟨.dataLen, 0⟩], [⟨.pick, 1⟩], [⟨.lt, 0⟩],
     ifJzMini (tvMainSmallJ offs)
       (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])]

private def StkInv (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (s0 : MiniState) (stk cs : List ℕ) (P : List ℕ → Prop) (Δ : ℕ) (s : MiniState) : Prop :=
  MiniMachineOk cfg Mut dataBits witBits s stk cs ∧
  MemFrame cfg.M (fun _ => False) s0 s ∧
  s.mem.length ≤ s0.mem.length + Δ ∧
  P s.mem

private theorem stk_time_le {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P Q : MiniState → Prop} {t1 t2 : ℕ}
    (h : MiniStateOk lib blk cfg dataBits witBits P Q t1) (ht : t1 ≤ t2) :
    MiniStateOk lib blk cfg dataBits witBits P Q t2 :=
  miniStateOk_mono (fun _ h => h) (fun _ h => h) ht h

private theorem stk_blk_mono {lib blk : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {Pre : MiniState → Prop}
    {Post : MiniState → MiniState → Prop} {c : ℕ}
    (hSub : MiniExecBlockOk lib blk cfg dataBits witBits Pre Post (fun _ => c))
    (P' Q' : MiniState → Prop)
    (hP : ∀ s, P' s → Pre s) (hQ : ∀ s s', P' s → Post s s' → Q' s') :
    MiniStateOk lib blk cfg dataBits witBits P' Q' c :=
  miniExecBlockOk_mono hP hQ (fun _ _ => le_rfl) hSub

private theorem stk_seq_ex {lib b1 b2 : List MiniInstr} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} {P R : MiniState → Prop} {Q : ℕ → MiniState → Prop}
    {t1 t2 : ℕ}
    (h1 : MiniStateOk lib b1 cfg dataBits witBits P (fun s => ∃ rv, Q rv s) t1)
    (h2 : ∀ rv, MiniStateOk lib b2 cfg dataBits witBits (Q rv) R t2) :
    MiniStateOk lib (seqMini b1 b2) cfg dataBits witBits P R (t1 + t2) :=
  miniStateOk_seq h1 fun he _ _ _ _ hc hr hl hp ⟨rv, hs⟩ hct => h2 rv he hc hr hl hp hs hct

private theorem stk_lift {lib blk : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s0 : MiniState} {stk stk' cs : List ℕ}
    {P : List ℕ → Prop} {Δ d c : ℕ}
    (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem)
    (hP : ∀ m m', MemMono cfg.M m m' → P m → P m')
    (hBlk : MiniBlockOk blk cfg dataBits witBits
      (fun s => MiniMachineOk cfg Mut dataBits witBits s stk cs ∧ s.mem.length + 4 ≤ cfg.maxMem)
      (fun s s' => MiniMachineOk cfg Mut dataBits witBits s' stk' cs ∧
        MemFrame cfg.M (fun _ => False) s s' ∧ s'.mem.length = s.mem.length + d) (fun _ => c)) :
    MiniStateOk lib blk cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 stk cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 stk' cs P (Δ + d)) c :=
  miniExecBlockOk_mono
    (fun s ⟨h1, _, h3, _⟩ => ⟨h1, by omega⟩)
    (fun s s' ⟨_, h2, h3, hp⟩ ⟨h1', hf', hl'⟩ =>
      ⟨h1', memFrame_trans h2 hf' (fun _ _ h => h), by omega,
        hP _ _ (memMono_of_frameFalse hf') hp⟩)
    (fun _ _ => le_rfl) (miniExecBlockOk_of_blockOk hBlk)

private theorem stk_load {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s0 : MiniState} {addr val : ℕ} {stk cs : List ℕ}
    {P : List ℕ → Prop} {Δ : ℕ}
    (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem)
    (hP : ∀ m m', MemMono cfg.M m m' → P m → P m')
    (hGet : ∀ m, P m → m[addr]? = some val) :
    MiniStateOk lib [⟨.load, 0⟩] cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 (addr :: stk) cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 (val :: stk) cs P (Δ + 2)) 1 :=
  miniExecBlockOk_mono
    (fun s ⟨h1, _, h3, hp⟩ => ⟨h1, by omega, hGet s.mem hp⟩)
    (fun s s' ⟨_, h2, h3, hp⟩ ⟨h1', hf', hl'⟩ =>
      ⟨h1', memFrame_trans h2 hf' (fun _ _ h => h), by omega,
        hP _ _ (memMono_of_frameFalse hf') hp⟩)
    (fun _ _ => le_rfl) (miniExecBlockOk_of_blockOk (miniBlockOk_load stk cs))

private theorem stk_bin {lib : List MiniInstr} {op : MiniOp}
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .band ∨
      op = .bxor ∨ op = .bor ∨ op = .shl ∨ op = .shr ∨ op = .lt ∨ op = .eq)
    {cfg : MiniCfg} {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {s0 : MiniState}
    {a b : ℕ} {stk cs : List ℕ} {P : List ℕ → Prop} {Δ : ℕ}
    (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem) (hS : MiniBinSafe op cfg.W a b)
    (hP : ∀ m m', MemMono cfg.M m m' → P m → P m') :
    MiniStateOk lib [⟨op, 0⟩] cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 (b :: a :: stk) cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 (miniBinEval op a b :: stk) cs P (Δ + 2)) 1 :=
  miniExecBlockOk_mono
    (fun s ⟨h1, _, h3, _⟩ => ⟨h1, by omega, hS⟩)
    (fun s s' ⟨_, h2, h3, hp⟩ ⟨h1', hf', hl'⟩ =>
      ⟨h1', memFrame_trans h2 hf' (fun _ _ h => h), by omega,
        hP _ _ (memMono_of_frameFalse hf') hp⟩)
    (fun _ _ => le_rfl) (miniExecBlockOk_of_blockOk (miniBlockOk_binOp hop stk cs))

private theorem stk_ifJz {lib b0 b1 : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s0 : MiniState} {v : ℕ} {stk stk' cs : List ℕ}
    {P Q : List ℕ → Prop} {Δ Δ' t0 t1 : ℕ}
    (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem) (hB' : s0.mem.length + Δ' + 4 ≤ cfg.maxMem)
    (hP : ∀ m m', MemMono cfg.M m m' → P m → P m')
    (h0 : v = 0 → MiniStateOk lib b0 cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 stk cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 stk' cs Q Δ') t0)
    (h1 : v ≠ 0 → MiniStateOk lib b1 cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 stk cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 stk' cs Q Δ') t1) :
    MiniStateOk lib (ifJzMini b0 b1) cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 (v :: stk) cs P Δ)
      (StkInv cfg Mut dataBits witBits s0 stk' cs Q Δ') (max t0 t1 + 2) := by
  intro code hext off ms b rem hc hrel hlen hpc hs hcont
  exact miniExecBlockOk_ifJz (lib := lib) (bThen := b0) (bElse := b1) (cfg := cfg)
    (dataBits := dataBits) (witBits := witBits) (Mut := Mut)
    (Pre := StkInv cfg Mut dataBits witBits s0 (v :: stk) cs P Δ)
    (Post := fun _ s' => StkInv cfg Mut dataBits witBits s0 stk' cs Q Δ' s')
    (BThen := fun _ => t0) (BElse := fun _ => t1) (BIf := fun _ => max t0 t1 + 2)
    (fun he' _ s1 _ _ hc' hr' hl' hp' ⟨v', stk0, cs0, sa, hsa, hok', hv0, hseq⟩ hct' => by
      obtain ⟨hpv, hokP, hfP, hlP⟩ := miniMachineOk_pop hsa.1 s1.pc
      obtain ⟨hpv', _, _, _⟩ := miniMachineOk_pop hok' s1.pc
      have hveq : v' = v := hpv'.symm.trans hpv
      have hst : StkInv cfg Mut dataBits witBits s0 stk cs P Δ s1 := by
        rw [hseq]
        exact ⟨hokP, memFrame_trans hsa.2.1 hfP (fun _ _ h => h), by rw [hlP]; exact hsa.2.2.1,
          hP _ _ (memMono_of_frameFalse hfP) hsa.2.2.2⟩
      exact h0 (hveq.symm.trans hv0) he' hc' hr' hl' hp' hst hct')
    (fun he' _ s1 _ _ hc' hr' hl' hp' ⟨v', _, _, sa, hsa, hok', hvn, hseq⟩ hct' => by
      obtain ⟨hpv, hokP, hfP, hlP⟩ := miniMachineOk_pop hsa.1 s1.pc
      obtain ⟨hpv', _, _, _⟩ := miniMachineOk_pop hok' s1.pc
      have hveq : v' = v := hpv'.symm.trans hpv
      have hst : StkInv cfg Mut dataBits witBits s0 stk cs P Δ s1 := by
        rw [hseq]
        exact ⟨hokP, memFrame_trans hsa.2.1 hfP (fun _ _ h => h), by rw [hlP]; exact hsa.2.2.1,
          hP _ _ (memMono_of_frameFalse hfP) hsa.2.2.2⟩
      exact h1 (fun hv => hvn (hveq.trans hv)) he' hc' hr' hl' hp' hst hct')
    (fun s ⟨h1', _, h3', _⟩ => ⟨v, stk, cs, h1', by omega, lt_of_lt_of_le (by omega) cfg.hMaxW.le⟩)
    (fun _ s1 p2 ⟨a, b, c, d⟩ => ⟨miniMachineOk_with_pc p2 a, ⟨b.1, b.2⟩, c, d⟩)
    (fun _ s1 ⟨a, _, c, _⟩ => ⟨a.hLen, by omega⟩)
    (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    hext hc hrel hlen hpc hs fun ms' hpc' ⟨_, _, hq⟩ => hcont ms' hpc' hq

private theorem stk_call {sub lib : List MiniInstr} {entryOff : ℕ} {cfg : MiniCfg}
    {Mut : ℕ → Prop} {dataBits witBits : ℕ → Bool} {s0 : MiniState} {args stk cs : List ℕ}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemE TimeC : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemE TimeC)
    (hPreM : ∀ m0 m1 a, MemMono cfg.M m0 m1 → PreMem m0 a → PreMem m1 a)
    (hPostM : ∀ m0 m1 m2 a r, MemMono cfg.M m0 m1 → PostMem m1 a m2 r → PostMem m0 a m2 r)
    {P : List ℕ → Prop} {Q : ℕ → List ℕ → Prop} {Δ : ℕ}
    (hB : s0.mem.length + Δ + MemE args + 6 ≤ cfg.maxMem)
    (hPre : ∀ m, P m → PreMem m args)
    (hOne : ∀ m0 m1 res, P m0 → MemMono cfg.M m0 m1 → PostMem m0 args m1 res →
      ∃ rv, res = [rv] ∧ Q rv m1) :
    MiniStateOk lib [⟨.call, entryOff⟩] cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 (args ++ stk) cs P Δ)
      (fun s => ∃ rv, StkInv cfg Mut dataBits witBits s0 (rv :: stk) cs (Q rv)
        (Δ + MemE args + 2) s) (TimeC args + 2) :=
  miniExecBlockOk_mono
    (fun s ⟨h1, _, h3, hp⟩ => ⟨h1, hPre s.mem hp, by omega⟩)
    (fun s s' ⟨_, h2, h3, hp⟩ ⟨res, h1', hf', hl', hpo⟩ => by
      obtain ⟨rv, rfl, hq⟩ := hOne s.mem s'.mem res hp (memMono_of_frameFalse hf') hpo
      exact ⟨rv, h1', memFrame_trans h2 hf' (fun _ _ h => h), by omega, hq⟩)
    (fun _ _ => le_rfl)
    (miniBlockOk_call hSub
      (fun m a _ _ pc0 _ hp =>
        hPreM m.mem _ a (memMono_of_frameFalse (TransferCert.memFrame_callPush cfg m (pc0 + 1))) hp)
      (fun m0 m1 m2 a r hf01 _ hp =>
        hPostM m0.mem m1.mem m2.mem a r (memMono_of_frameFalse hf01) hp) args stk cs)

private theorem tv_main_result_eq {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hw : cfg.wLen ≤ transferWitBound cfg.M)
    (hv : tvValid cfg.M (tvParams cfg.M))
    (hpad : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true)
    (hpv : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true) :
    let p := tvParams cfg.M
    let x := tvDataX cfg dataBits
    let w := tvWitList cfg witBits
    let stop :=
      if dataBits 0 then p.J - 1 else min (p.J - 1) (readFinBE (tvPay cfg.M x) p.jReqBits 0)
    transferVerifies cfg.M x w =
      ((tvAudit cfg.M x w p stop).1 &&
        if dataBits 0 then tvMode1Spec cfg dataBits witBits
        else tvMode0Spec cfg dataBits witBits) := by
  have hwL : (tvWitList cfg witBits).length = cfg.wLen := by simp [tvWitList]
  have hwT : transferWitBound cfg.M ≤ transferTimeBound cfg.M := transferWitBound_le_time cfg.hM4
  dsimp only
  rw [transferVerifies_eq_tvBody cfg.M _ _ cfg.hM4 (by omega), if_pos hv]
  have hx0 : tvX (tvDataX cfg dataBits) 0 = dataBits 0 :=
    tvX_tvDataX cfg dataBits (by have := cfg.hM4; omega)
  unfold tvBody
  dsimp only
  rw [hx0, hpad, hpv]
  simp only [Bool.true_and, hwL]
  unfold tvMode1Spec tvMode0Spec
  cases dataBits 0 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_assoc] <;>
    congr 1 <;> congr 1 <;> apply decide_eq_decide.mpr <;>
    exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, le_trans h1 (by omega)⟩⟩

private theorem tvPreAuditSpec_pos {cfg : MiniCfg} {dataBits : ℕ → Bool}
    (h : tvPreAuditSpec cfg dataBits ≠ 0) :
    tvValid cfg.M (tvParams cfg.M) ∧
    tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) = true ∧
    tvPreAuditSpec cfg dataBits - 1 =
      if dataBits 0 then (tvParams cfg.M).J - 1
      else min ((tvParams cfg.M).J - 1)
        (readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) (tvParams cfg.M).jReqBits 0) := by
  unfold tvPreAuditSpec at h ⊢
  dsimp only at h ⊢
  by_cases hc : (decide (tvValid cfg.M (tvParams cfg.M)) &&
      tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) &&
      tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M)) = true
  · rw [if_pos hc] at ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [Nat.add_sub_cancel, tvX_tvDataX cfg dataBits (by have := cfg.hM4; omega)]
    exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · rw [if_neg hc] at h; exact absurd rfl h

private theorem tvPreAuditSpec_zero {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hw : cfg.wLen ≤ transferWitBound cfg.M) (h : tvPreAuditSpec cfg dataBits = 0) :
    transferVerifies cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) = false := by
  have hwL : (tvWitList cfg witBits).length = cfg.wLen := by simp [tvWitList]
  rw [transferVerifies_eq_tvBody cfg.M _ _ cfg.hM4 (by omega)]
  by_cases hv : tvValid cfg.M (tvParams cfg.M)
  · rw [if_pos hv]
    unfold tvPreAuditSpec at h
    dsimp only at h
    by_cases hc : (decide (tvValid cfg.M (tvParams cfg.M)) &&
        tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) &&
        tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M)) = true
    · rw [if_pos hc] at h; exact absurd h (Nat.succ_ne_zero _)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      unfold tvBody; dsimp only
      cases hp : tvPadOk cfg.M (tvDataX cfg dataBits) (tvParams cfg.M)
      · simp
      · have hpv := hc ⟨hv, hp⟩
        cases hq : tvParamsValid cfg.M (tvDataX cfg dataBits) (tvParams cfg.M) <;> simp_all
  · rw [if_neg hv]

private theorem stk_drop_zero {lib : List MiniInstr} {cfg : MiniCfg} {Mut : ℕ → Prop}
    {dataBits witBits : ℕ → Bool} {s0 : MiniState} {stk cs : List ℕ} {P : List ℕ → Prop}
    {Δ : ℕ} (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem)
    (hP : ∀ m m', MemMono cfg.M m m' → P m → P m')
    {n : ℕ} :
    ∀ {xs : List ℕ}, xs.length = n →
      MiniStateOk lib (seqListMini (List.replicate n [⟨.pop, 0⟩] ++ [[⟨.pushConst, 0⟩]]))
        cfg dataBits witBits
        (StkInv cfg Mut dataBits witBits s0 (xs ++ stk) cs P Δ)
        (StkInv cfg Mut dataBits witBits s0 (0 :: stk) cs P (Δ + 2)) (n + 1) := by
  induction n with
  | zero =>
    intro xs hxs; cases xs with
    | cons _ _ => cases hxs
    | nil =>
      simp only [List.replicate, List.nil_append, seqListMini]
      exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq (stk_lift (d := 2) (c := 1) hB hP
          (miniBlockOk_pushConst 0 (Nat.two_pow_pos _) stk cs)) miniStateOk_nil)
  | succ n ih =>
    intro xs hxs; cases xs with
    | nil => cases hxs
    | cons x xs =>
      simp only [List.replicate_succ, List.cons_append, seqListMini]
      exact miniStateOk_mono (fun _ h => h) (fun _ h => h) (by omega)
        (miniStateOk_seq (stk_lift (d := 0) (c := 1) hB hP (miniBlockOk_pop (xs ++ stk) cs))
          (ih (by simpa using hxs)))

private theorem tvMain_budget {M : ℕ} (hM : 4 ≤ M) :
    let N := M + 2
    100000 * N + t5Mem (natRoot200 M) + tvParamsMem M + tvPreAuditMem M +
      max (tvMode0Mem M) (tvMode1Mem M) + 2 * N ^ 500 + 1000 ≤ tvMainMem M ∧
    100000 * N + t5Time (natRoot200 M) + tvParamsTime M + tvPreAuditTime M +
      max (tvMode0Time M) (tvMode1Time M) + 2 * N ^ 500 + 1000 ≤ tvMainTime M := by
  set N := M + 2
  have hN : 6 ≤ N := by omega
  have ht5m := t5Mem_le hM; have ht5t := t5Time_le hM
  obtain ⟨hpm, hpt⟩ := tvParams_cost_le hM
  have h500 : 100000 * N + N ^ 20 + N ^ 80 + 5000 * N ^ 3 + 3 * N ^ 104 + 1000 ≤ N ^ 500 := by
    have h1 := tm_pow_le hN (a := 20) (b := 104) (by decide)
    have h2 := tm_pow_le hN (a := 80) (b := 104) (by decide)
    have h3 : 100000 ≤ N ^ 7 :=
      le_trans (by norm_num : 100000 ≤ 6 ^ 7) (Nat.pow_le_pow_left hN 7)
    have h4 : 100000 * N ≤ N ^ 8 := by
      rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7]; exact Nat.mul_le_mul_right _ h3
    have h5 : 5000 * N ^ 3 ≤ N ^ 10 := by
      have : 5000 ≤ N ^ 7 := by omega
      rw [show N ^ 10 = N ^ 7 * N ^ 3 from pow_add N 7 3]; exact Nat.mul_le_mul_right _ this
    have h6 := tm_pow_le hN (a := 8) (b := 104) (by decide)
    have h7 := tm_pow_le hN (a := 10) (b := 104) (by decide)
    have h1k : 1000 ≤ N ^ 104 := le_trans (by omega : 1000 ≤ N ^ 7) (tm_pow_le hN (by decide))
    have h8 : 6 * N ^ 104 ≤ N ^ 105 := tm_pow_step hN 104
    have h9 : 6 * N ^ 105 ≤ N ^ 106 := tm_pow_step hN 105
    have h10 := tm_pow_le hN (a := 106) (b := 500) (by decide)
    linarith only [h1, h2, h4, h5, h6, h7, h1k, h8, h9, h10]
  have h600 := tm_pow_le hN (a := 500) (b := 600) (by decide)
  have heq5 : (M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
  have heq6 : (M + 2) ^ 600 = N ^ 600 := congrArg (· ^ 600) rfl
  have heq104 : (M + 2) ^ 104 = N ^ 104 := congrArg (· ^ 104) rfl
  have heq3 : (M + 2) ^ 3 = N ^ 3 := congrArg (· ^ 3) rfl
  have hm0 : 3 * N ^ 104 ≤ 2 * N ^ 500 := by
    have h := tm_pow_le hN (a := 104) (b := 500) (by decide)
    have hs : 6 * N ^ 104 ≤ N ^ 105 := tm_pow_step hN 104
    have h' := tm_pow_le hN (a := 105) (b := 500) (by decide)
    linarith only [h, hs, h']
  dsimp only
  unfold tvMainMem tvMainTime tvPreAuditMem tvPreAuditTime tvMode0Mem tvMode0Time
    tvMode1Mem tvMode1Time
  rw [heq5, heq6, heq104, heq3, max_eq_right hm0]
  rw [show (M + 2) ^ 80 = N ^ 80 from congrArg (· ^ 80) rfl] at hpm hpt
  rw [show (M + 2) ^ 20 = N ^ 20 from congrArg (· ^ 20) rfl] at ht5m ht5t
  have hN3 := Nat.zero_le (N ^ 3)
  have h104 := Nat.zero_le (N ^ 104)
  have hN6 := Nat.zero_le (N ^ 600)
  exact ⟨by linarith only [h500, h600, ht5m, hpm, h104, hN6],
         by linarith only [h500, h600, ht5t, hpt, hN3, h104, hN6]⟩

private theorem tv_mem_ok (s mm maxM M N dK t5m pm pam am jm m0 m1 X5 dT5 dP dPA dAu : ℕ)
    (hMN : M + 2 = N) (hdK : dK = 2 + (5 + 4 + 14 * 1 + ((M + 1) * 14000 + 100)) + 2)
    (hdT5 : dT5 = dK + t5m + 2) (hdP : dP = dT5 + 10 + pm + 2)
    (hdPA : dPA = dP + 2 + pam) (hdAu : dAu = dPA + 18 + am + 2)
    (hAM : am ≤ X5) (hJM : jm ≤ X5) (hmax : s + mm + 4 ≤ maxM)
    (hBM : 100000 * N + t5m + pm + pam + max m0 m1 + 2 * X5 + 1000 ≤ mm) :
    (s + dT5 + pm + 20 ≤ maxM ∧ dT5 + 20 ≤ mm) ∧
    (s + dP + pam + 20 ≤ maxM ∧ s + dPA + am + 30 ≤ maxM ∧ dPA + 20 ≤ mm) ∧
    (s + dAu + jm + 20 ≤ maxM ∧ dAu + 20 ≤ mm) ∧
    (dAu + 8 + m0 ≤ mm ∧ dAu + 8 + jm + 2 + m1 ≤ mm) := by
  omega

private theorem tv_t_pack (M N t5t pt pat at_ jt t0 t1 mt X5 : ℕ)
    (hMN : M + 2 = N) (hAT : at_ ≤ X5) (hJT : jt ≤ X5)
    (hBT : 100000 * N + t5t + pt + pat + max t0 t1 + 2 * X5 + 1000 ≤ mt) :
    let a := max t0 (t1 + jt + 4)
    (1 + (1 + (max 5 (a + 10) + 2 + 0)) ≤ a + 20) ∧
    (1 + (pat + (1 + (max 4 (at_ + a + 50) + 2 + 0))) ≤
      mt - (t5t + 2 + 10000 * N) - 20 - (pt + 2)) ∧
    ((pt + 2) + (mt - (t5t + 2 + 10000 * N) - 20 - (pt + 2)) ≤ mt - (t5t + 2 + 10000 * N) - 20) ∧
    (1 + (1 + (1 + (1 + (1 + (max (mt - (t5t + 2 + 10000 * N) - 20) 3 + 2 + 0))))) ≤
      mt - (t5t + 2 + 10000 * N)) ∧
    (1 + (2 + 6 * 1 + (28 + (M + 2) * 7100) + 2 + (t5t + 2 + (mt - (t5t + 2 + 10000 * N)))) ≤
      mt) := by
  omega

/-- **Main theorem.** `tvMainCode offs` (zero arguments) computes `transferVerifies` on
`x i = dataBits i` and `w = tvWitList cfg witBits` in the `miniSubSpec_appendSubLib` shape,
using verbatim `MiniSubSpec` hypotheses for the not-yet-green callees (`t5Schedule`, `tvAudit`,
`extractDiagJobs`, `diagHWithOracle`) and the already-green `TransferSetup` / `TransferCert` /
`CoreSpecs` subroutines. -/
theorem tvMain_execOk {lib t5Sub certSub auditSub jobsSub diagSub : List MiniInstr}
    {offs : TVMainOffsets} {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    {auditMem auditTime jobsMem jobsTime : ℕ} {diagMem diagTime : List ℕ → ℕ}
    (hw : cfg.wLen ≤ transferWitBound cfg.M)
    (hW : (cfg.M + 2) ^ 250 < 2 ^ cfg.W)
    (hC : CoreSpecs lib coreOffs cfg dataBits witBits)
    (hT5 : MiniSubSpec t5Sub lib offs.offT5 cfg dataBits witBits
      (fun _ => T5SchedulePre cfg) (T5SchedulePost cfg)
      (fun a => t5Mem (a.getD 0 0)) (fun a => t5Time (a.getD 0 0)))
    (hParams : MiniSubSpec tvParamsCode lib offs.offParams cfg dataBits witBits
      (TVParamsPre cfg) (TVParamsPost cfg)
      (fun _ => tvParamsMem cfg.M) (fun _ => tvParamsTime cfg.M))
    (hValid : MiniSubSpec tvValidCode lib offs.offValid cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvValid cfg.M (tvParams cfg.M) then 1 else 0])
      (fun _ => tvValidMem) (fun _ => tvValidTime))
    (hPad : MiniSubSpec tvPadOkCode lib offs.offPad cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvPadOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvPadOkMem cfg.M) (fun _ => tvPadOkTime cfg.M))
    (hPValid : MiniSubSpec tvParamsValidCode lib offs.offPValid cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvParamsValid cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvParamsValidMem cfg.M) (fun _ => tvParamsValidTime cfg.M))
    (hM0Pay : MiniSubSpec tvMode0PayOkCode lib offs.offM0Pay cfg dataBits witBits
      (fun mem args => ∃ P, args = [P] ∧ TVParamsMemOk cfg mem P (tvParams cfg.M) ∧
        tvValid cfg.M (tvParams cfg.M))
      (fun _ args _ res => ∃ P, args = [P] ∧
        res = [if tvMode0PayOk cfg.M (tvx cfg dataBits) (tvParams cfg.M) then 1 else 0])
      (fun _ => tvMode0PayOkMem cfg.M) (fun _ => tvMode0PayOkTime cfg.M))
    (hCert : MiniSubSpec certSub lib offs.offCert cfg dataBits witBits
      (TvCertPre cfg dataBits) (TvCertPost cfg dataBits witBits)
      (fun _ => tvCertMem cfg.M) (fun _ => tvCertTime cfg.M))
    (hAudit : MiniSubSpec auditSub lib offs.offAudit cfg dataBits witBits
      (TVAuditPre cfg dataBits) (TVAuditPost cfg dataBits witBits)
      (fun _ => auditMem) (fun _ => auditTime))
    (hJobs : MiniSubSpec jobsSub lib offs.offJobs cfg dataBits witBits
      (fun _ args => args = [])
      (fun _ _ mem' res => ∃ ptr, res = [ptr] ∧
        JobsMemOk cfg mem' ptr (natRoot200 cfg.M)
          (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
      (fun _ => jobsMem) (fun _ => jobsTime))
    (hDiag : MiniSubSpec diagSub lib offs.offDiagH cfg dataBits witBits
      (fun m0 a => DiagHPre cfg (CertsCtxOk cfg (tvMainJobCerts cfg dataBits witBits)) m0 a)
      (fun _ a _ res => DiagHPost (tvQOracle (tvMainJobCerts cfg dataBits witBits)) dataBits a res)
      diagMem diagTime)
    (hAM : auditMem ≤ (cfg.M + 2) ^ 500) (hAT : auditTime ≤ (cfg.M + 2) ^ 500)
    (hJM : jobsMem ≤ (cfg.M + 2) ^ 500) (hJT : jobsTime ≤ (cfg.M + 2) ^ 500)
    (hDM : ∀ ctx, diagMem [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500)
    (hDT : ∀ ctx, diagTime [cfg.M, 1, ctx] ≤ (cfg.M + 2) ^ 500) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvMainCode offs) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          args = [] ∧ s.mem.length + tvMainMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvMainMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧
          res = [if transferVerifies cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
            then 1 else 0])
        (fun _ => tvMainTime cfg.M) := by
  intro Mut args vs r cs code hext off s0 b rem hc hrel hlen hpc ⟨hok0, hargs, hmax0⟩ hcont
  subst hargs
  set N := cfg.M + 2
  set cs' := r :: cs
  set resV := if transferVerifies cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) then 1 else 0
  let k := natRoot200 cfg.M
  set J := (t5Schedule k).length
  have hM := cfg.hM4
  have hWf := tvMainWidth_facts hW
  obtain ⟨hBM, hBT⟩ := tvMain_budget hM
  have hcW : ∀ u, u ≤ 1 → u < 2 ^ cfg.W := fun u hu =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hN5eq : (cfg.M + 2) ^ 500 = N ^ 500 := congrArg (· ^ 500) rfl
  have hNeq : cfg.M + 2 = N := rfl
  have hkeq : natRoot200 cfg.M = k := rfl
  rw [hN5eq, hNeq, hkeq] at hBM hBT
  have hD0 : ∀ m, MemMono cfg.M s0.mem m → m[0]? = some (if dataBits 0 then 1 else 0) :=
    fun m hm => (hm.2 0 (by have := hok0.hLen; have := cfg.minAddr_ge; omega) (by omega)).trans
      (hok0.hData 0 (by omega))
  let TrueM : List ℕ → Prop := fun m => MemMono cfg.M s0.mem m
  have hTrueM : ∀ m m', MemMono cfg.M m m' → TrueM m → TrueM m' := fun _ _ h1 h2 =>
    memMono_trans h2 h1
  let sL {blk stk stk' P Δ d c} :=
    @stk_lift lib blk cfg Mut dataBits witBits s0 stk stk' cs' P Δ d c
  let sD {P : List ℕ → Prop} (Δ : ℕ) {n : ℕ} {xs : List ℕ}
      (hB : s0.mem.length + Δ + 4 ≤ cfg.maxMem)
      (hΔ : Δ + 2 ≤ tvMainMem cfg.M) (hP : ∀ m m', MemMono cfg.M m m' → P m → P m')
      (hxs : xs.length = n) :
      MiniStateOk lib (seqListMini (List.replicate n [⟨.pop, 0⟩] ++ [[⟨.pushConst, 0⟩]]))
        cfg dataBits witBits
        (StkInv cfg Mut dataBits witBits s0 (xs ++ vs) cs' P Δ)
        (StkInv cfg Mut dataBits witBits s0 (0 :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
        (n + 1) :=
    miniStateOk_mono (fun _ h => h)
      (fun _ ⟨a, b', c', _⟩ => ⟨a, b', by linarith only [c', hΔ], trivial⟩) le_rfl
      (stk_drop_zero hB hP hxs)
  let dK := 2 + (5 + 4 + 14 * 1 + ((cfg.M + 1) * 14000 + 100)) + 2
  let dT5 := dK + t5Mem k + 2
  let dP := dT5 + 10 + tvParamsMem cfg.M + 2
  let dPA := dP + 2 + tvPreAuditMem cfg.M
  let dAu := dPA + 18 + auditMem + 2
  obtain ⟨⟨hBt5, hDt5⟩, ⟨hBp, hBpa, hDpa⟩, ⟨hBau, hDau⟩, ⟨hDm0, hDm1⟩⟩ :=
    tv_mem_ok s0.mem.length (tvMainMem cfg.M) cfg.maxMem cfg.M N dK (t5Mem k) (tvParamsMem cfg.M)
      (tvPreAuditMem cfg.M) auditMem jobsMem (tvMode0Mem cfg.M) (tvMode1Mem cfg.M) (N ^ 500)
      dT5 dP dPA dAu rfl rfl rfl rfl rfl rfl hAM hJM hmax0 hBM
  obtain ⟨hTAu, hTP, hTSm, hTT5, hTAll⟩ :=
    tv_t_pack cfg.M N (t5Time k) (tvParamsTime cfg.M) (tvPreAuditTime cfg.M) auditTime jobsTime
      (tvMode0Time cfg.M) (tvMode1Time cfg.M) (tvMainTime cfg.M) (N ^ 500) rfl hAT hJT hBT
  have hM0_0 := Nat.zero_le (tvMainMem cfg.M)
  have hPM_0 := Nat.zero_le (tvParamsMem cfg.M)
  have hAM_0 := Nat.zero_le auditMem
  have hJM_0 := Nat.zero_le jobsMem
  have hT5_0 := Nat.zero_le (t5Mem k)
  have h0 : MiniStateOk lib [⟨.dataLen, 0⟩] cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 vs cs' TrueM 0)
      (StkInv cfg Mut dataBits witBits s0 (cfg.M :: vs) cs' TrueM 2) 1 :=
    stk_lift (by linarith only [hmax0, hM0_0]) hTrueM (miniBlockOk_dataLen vs cs')
  have h1 : MiniStateOk _ _ _ _ _ _ _ _ := stk_call (s0 := s0) (Mut := Mut) (args := [cfg.M])
    (stk := vs) (cs := cs') (P := TrueM) (Q := fun rv m => TrueM m ∧ rv = k) (Δ := 2)
    hC.specNatRoot200 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (by simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [dT5, dK] at hBt5; linarith only [hBt5, hPM_0, hT5_0])
    (fun _ _ => ⟨cfg.M, rfl, hWf.2.2.2.2.2.2⟩)
    (fun _ _ res hm hmm ⟨_, ha, hr⟩ => by
      injection ha with hMe _; subst hMe; exact ⟨k, hr, hTrueM _ _ hmm hm, rfl⟩)
  have h2 : MiniStateOk _ _ _ _ _ _ _ _ := stk_call (s0 := s0) (Mut := Mut) (args := [k])
    (stk := vs) (cs := cs') (P := TrueM)
    (Q := fun so m => TrueM m ∧ ∃ opsPtr, ArrOk cfg m so [J, opsPtr] ∧
      T5OpsMemOk cfg m opsPtr (t5Schedule k)) (Δ := dK) hT5
    (fun _ _ _ _ h => h)
    (fun m0 m1 m2 a r0 hm ⟨k', so, op, ha, hr, hlo, hlp, harr, hops, hreb⟩ =>
      ⟨k', so, op, ha, hr, le_trans hm.1 hlo, le_trans hm.1 hlp, harr, hops,
        fun j hj jP mI he => le_trans hm.1 (hreb j hj jP mI he)⟩)
    (by simp only [List.getD_cons_zero]; dsimp only [dT5] at hBt5; linarith only [hBt5, hPM_0])
    (fun _ _ => ⟨k, rfl, hWf.2.2.1⟩)
    (fun _ _ res hm hmm ⟨k', so, op, ha, hr, _, _, harr, hops, _⟩ => by
      injection ha with hke _; subst hke; exact ⟨so, hr, hTrueM _ _ hmm hm, op, harr, hops⟩)
  have hAfterT5 : ∀ so opsPtr : ℕ, so + 1 < 2 ^ cfg.W →
      let PS (m : List ℕ) : Prop :=
        TrueM m ∧ ArrOk cfg m so [J, opsPtr] ∧ T5OpsMemOk cfg m opsPtr (t5Schedule k)
      have hPS : ∀ m m', MemMono cfg.M m m' → PS m → PS m' := fun _ _ hm ⟨ht, ha, ho⟩ =>
        ⟨hTrueM _ _ hm ht, arrOk_mono (fun _ => hm.1) (fun a h1 h2 =>
          hm.2 a (lt_of_lt_of_le h1 ha.1) h2) ha, t5OpsMemOk_mono hm ho⟩
      MiniStateOk lib (seqListMini [[⟨.pick, 0⟩], [⟨.load, 0⟩], [⟨.dataLen, 0⟩], [⟨.pick, 1⟩],
        [⟨.lt, 0⟩], ifJzMini (tvMainSmallJ offs)
          (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])])
        cfg dataBits witBits
        (StkInv cfg Mut dataBits witBits s0 (so :: vs) cs' PS dT5)
        (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
        (tvMainTime cfg.M - (t5Time k + 2 + 10000 * N)) := by
    intro so opsPtr hsoW
    let PS (m : List ℕ) : Prop :=
      TrueM m ∧ ArrOk cfg m so [J, opsPtr] ∧ T5OpsMemOk cfg m opsPtr (t5Schedule k)
    have hPS : ∀ m m', MemMono cfg.M m m' → PS m → PS m' := fun _ _ hm ⟨ht, ha, ho⟩ =>
      ⟨hTrueM _ _ hm ht, arrOk_mono (fun _ => hm.1) (fun a h1 h2 =>
        hm.2 a (lt_of_lt_of_le h1 ha.1) h2) ha, t5OpsMemOk_mono hm ho⟩
    have hp0 : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dT5)
      (by linarith only [hBt5, hPM_0]) hPS (miniBlockOk_pick 0 (so :: vs) cs')
    have hl0 : MiniStateOk _ _ _ _ _ _ _ _ := stk_load (lib := lib) (Mut := Mut) (s0 := s0)
      (dataBits := dataBits) (witBits := witBits) (addr := so) (val := J) (stk := so :: vs)
      (cs := cs') (Δ := dT5 + 2) (by linarith only [hBt5, hPM_0]) hPS
      (fun m ⟨_, ha, _⟩ => by simpa using (arrOk_get ha (j := 0) (by simp)).2.2.2)
    have hdL : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dT5 + 4)
      (by linarith only [hBt5, hPM_0]) hPS (miniBlockOk_dataLen (J :: so :: vs) cs')
    have hp1 : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dT5 + 6)
      (by linarith only [hBt5, hPM_0]) hPS (miniBlockOk_pick 1 (cfg.M :: J :: so :: vs) cs')
    have hlt : MiniStateOk _ _ _ _ _ _ _ _ := stk_bin (lib := lib) (Mut := Mut) (s0 := s0)
      (dataBits := dataBits) (witBits := witBits) (op := .lt) (by simp) (a := cfg.M) (b := J)
      (stk := J :: so :: vs) (cs := cs') (Δ := dT5 + 8) (by linarith only [hBt5, hPM_0]) trivial
      hPS
    have hSmall : (if cfg.M < J then 1 else 0) = 0 →
        MiniStateOk lib (tvMainSmallJ offs) cfg dataBits witBits
          (StkInv cfg Mut dataBits witBits s0 (J :: so :: vs) cs' PS (dT5 + 10))
          (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
          (tvMainTime cfg.M - (t5Time k + 2 + 10000 * N) - 20) := by
      intro hlt0
      have hJle : J ≤ cfg.M := by by_cases h : cfg.M < J <;> simp [h] at hlt0 ⊢; linarith only [h]
      have hJW : (J + 2) * N ^ 16 < 2 ^ cfg.W :=
        lt_of_le_of_lt (by
          rw [show N ^ 17 = N * N ^ 16 from pow_succ' N 16]
          exact Nat.mul_le_mul_right _ (by linarith only [hJle, hNeq])) hWf.2.2.2.1
      have hCP : MiniStateOk _ _ _ _ _ _ _ _ := stk_call (s0 := s0) (Mut := Mut) (args := [J])
        (stk := so :: vs) (cs := cs') (P := PS)
        (Q := fun P m => PS m ∧ TVParamsMemOk cfg m P (tvParams cfg.M)) (Δ := dT5 + 10)
        hParams (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
        (by linarith only [hBt5])
        (fun _ _ => ⟨J, rfl, rfl, hJW⟩)
        (fun _ _ res hm hmm ⟨_, P', _, hr, hPm⟩ => ⟨P', hr, hPS _ _ hmm hm, hPm⟩)
      have hAfterP : ∀ P : ℕ,
          let PP (m : List ℕ) : Prop := PS m ∧ TVParamsMemOk cfg m P (tvParams cfg.M)
          have hPP : ∀ m m', MemMono cfg.M m m' → PP m → PP m' := fun _ _ hm ⟨h1', h2'⟩ =>
            ⟨hPS _ _ hm h1', tvParamsMemOk_mono hm h2'⟩
          MiniStateOk lib (seqListMini [[⟨.pick, 0⟩], tvPreAuditSub offs, [⟨.pick, 0⟩],
            ifJzMini (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])
              (tvMainRunAudit offs)]) cfg dataBits witBits
            (StkInv cfg Mut dataBits witBits s0 (P :: so :: vs) cs' PP dP)
            (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
            (tvMainTime cfg.M - (t5Time k + 2 + 10000 * N) - 20 - (tvParamsTime cfg.M + 2)) := by
        intro P
        let PP (m : List ℕ) : Prop := PS m ∧ TVParamsMemOk cfg m P (tvParams cfg.M)
        have hPP : ∀ m m', MemMono cfg.M m m' → PP m → PP m' := fun _ _ hm ⟨h1', h2'⟩ =>
          ⟨hPS _ _ hm h1', tvParamsMemOk_mono hm h2'⟩
        have hpk0 : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dP)
          (by have := Nat.zero_le (tvPreAuditMem cfg.M); linarith only [hBp, this]) hPP
          (miniBlockOk_pick 0 (P :: so :: vs) cs')
        set okS := tvPreAuditSpec cfg dataBits
        have hPA : MiniStateOk lib (tvPreAuditSub offs) cfg dataBits witBits
            (StkInv cfg Mut dataBits witBits s0 (P :: P :: so :: vs) cs' PP (dP + 2))
            (StkInv cfg Mut dataBits witBits s0 (okS :: P :: so :: vs) cs' PP
              (dP + 2 + tvPreAuditMem cfg.M)) (tvPreAuditTime cfg.M) :=
          miniExecBlockOk_mono
            (fun s ⟨h1', _, h3', hp⟩ => ⟨h1', ⟨P, rfl, hp.2⟩, by linarith only [h3', hBp]⟩)
            (fun s s' ⟨_, h2', h3', hp⟩ ⟨res, h1', hf', hl', _, ⟨_, _, hr⟩⟩ => by
              rw [hr] at h1'; exact ⟨h1', memFrame_trans h2' hf' (fun _ _ h => h),
                by linarith only [h3', hl'], hPP _ _ (memMono_of_frameFalse hf') hp⟩)
            (fun _ _ => le_rfl)
            (tvPreAudit_execOk hC hValid hPad hPValid hW Mut [P] (P :: so :: vs) r cs)
        have hpkS : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dPA)
          (by linarith only [hBpa, hAM_0]) hPP
          (miniBlockOk_pick 0 (okS :: P :: so :: vs) cs')
        have hRunA : okS ≠ 0 →
            MiniStateOk lib (tvMainRunAudit offs) cfg dataBits witBits
              (StkInv cfg Mut dataBits witBits s0 (okS :: P :: so :: vs) cs' PP (dPA + 2))
              (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                (tvMainMem cfg.M))
              (auditTime + max (tvMode0Time cfg.M) (tvMode1Time cfg.M + jobsTime + 4) + 50) := by
          intro hnz
          obtain ⟨hv, hpad, hpv, hstopEq⟩ := tvPreAuditSpec_pos hnz
          set stop := okS - 1
          have hJpos := hv.2.2.1
          have hstopLt : stop < (tvParams cfg.M).J := by
            rw [hstopEq]; cases dataBits 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hJpos Nat.one_pos)
            · exact Nat.sub_lt hJpos Nat.one_pos
          have heqM := tv_main_result_eq (dataBits := dataBits) (witBits := witBits) hw hv hpad hpv
          have hp2 : MiniStateOk _ _ _ _ _ _ _ _ := sL
            (Δ := dPA + 2) (by linarith only [hBpa, hAM_0]) hPP
            (miniBlockOk_pick 2 (okS :: P :: so :: vs) cs')
          have hc1 : MiniStateOk _ _ _ _ _ _ _ _ := sL
            (Δ := dPA + 4) (by linarith only [hBpa, hAM_0]) hPP
            (miniBlockOk_pushConst 1 (hcW 1 (by decide)) (so :: okS :: P :: so :: vs) cs')
          have ha1 : MiniStateOk _ _ _ _ _ _ _ _ := stk_bin (lib := lib) (Mut := Mut) (s0 := s0)
            (dataBits := dataBits) (witBits := witBits) (op := .add) (by simp) (a := so) (b := 1)
            (stk := okS :: P :: so :: vs) (cs := cs') (Δ := dPA + 6)
            (by linarith only [hBpa, hAM_0]) hsoW hPP
          have hl1 : MiniStateOk _ _ _ _ _ _ _ _ := stk_load (lib := lib) (Mut := Mut) (s0 := s0)
            (dataBits := dataBits) (witBits := witBits) (addr := so + 1) (val := opsPtr)
            (stk := okS :: P :: so :: vs) (cs := cs') (Δ := dPA + 8)
            (by linarith only [hBpa, hAM_0]) hPP
            (fun m ⟨⟨_, ha, _⟩, _⟩ => by simpa using (arrOk_get ha (j := 1) (by simp)).2.2.2)
          have hp1' : MiniStateOk _ _ _ _ _ _ _ _ := sL
            (Δ := dPA + 10) (by linarith only [hBpa, hAM_0]) hPP
            (miniBlockOk_pick 1 (opsPtr :: okS :: P :: so :: vs) cs')
          have hc1' : MiniStateOk _ _ _ _ _ _ _ _ := sL
            (Δ := dPA + 12) (by linarith only [hBpa, hAM_0]) hPP
            (miniBlockOk_pushConst 1 (hcW 1 (by decide)) (okS :: opsPtr :: okS :: P :: so :: vs)
              cs')
          have hs1 : MiniStateOk _ _ _ _ _ _ _ _ := stk_bin (lib := lib) (Mut := Mut) (s0 := s0)
            (dataBits := dataBits) (witBits := witBits) (op := .sub) (by simp) (a := okS) (b := 1)
            (stk := opsPtr :: okS :: P :: so :: vs) (cs := cs') (Δ := dPA + 14)
            (by linarith only [hBpa, hAM_0]) trivial hPP
          have hp3 : MiniStateOk _ _ _ _ _ _ _ _ := sL
            (Δ := dPA + 16) (by linarith only [hBpa, hAM_0]) hPP
            (miniBlockOk_pick 3 (stop :: opsPtr :: okS :: P :: so :: vs) cs')
          set ra := tvAudit cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits) (tvParams cfg.M)
            stop
          have hCA : MiniStateOk _ _ _ _ _ _ _ _ := stk_call (s0 := s0) (Mut := Mut)
            (args := [P, stop, opsPtr]) (stk := okS :: P :: so :: vs) (cs := cs')
            (P := PP)
            (Q := fun ao m => PP m ∧ ao + 3 < 2 ^ cfg.W ∧
              (∀ u, u < 3 → ao + u < m.length ∧ ao + u ≠ cfg.M) ∧
              m.getD ao 0 = (if ra.1 then 1 else 0) ∧ m.getD (ao + 1) 0 = ra.2.1 ∧
              StoredTblsMemOk cfg m (m.getD (ao + 2) 0) (stop + 1) (tvParams cfg.M).tblEntries
                ra.2.2)
            (Δ := dPA + 18) hAudit
            (fun _ _ _ hm ⟨P', st', op', ha, hP', hv', hst', hpv', ho'⟩ =>
              ⟨P', st', op', ha, tvParamsMemOk_mono hm hP', hv', hst', hpv',
                t5OpsMemOk_mono hm ho'⟩)
            (fun _ _ _ _ _ _ h => h)
            (by linarith only [hBpa])
            (fun m ⟨⟨_, _, hops⟩, hPm⟩ => ⟨P, stop, opsPtr, rfl, hPm, hv, hstopLt, hpv, hops⟩)
            (fun _ m1 res hm hmm ⟨_, _, _, ao, ha, hr, h1', h2', h3', h4', h5'⟩ => by
              simp only [List.cons.injEq, and_true] at ha
              rcases ha with ⟨rfl, rfl, rfl⟩
              exact ⟨ao, hr, hPP _ _ hmm hm, h1', h2', h3', h4', h5'⟩)
          have hAfterAu : ∀ ao : ℕ,
              let PA (m : List ℕ) : Prop := PP m ∧ ao + 3 < 2 ^ cfg.W ∧
                (∀ u, u < 3 → ao + u < m.length ∧ ao + u ≠ cfg.M) ∧
                m.getD ao 0 = (if ra.1 then 1 else 0) ∧ m.getD (ao + 1) 0 = ra.2.1 ∧
                StoredTblsMemOk cfg m (m.getD (ao + 2) 0) (stop + 1) (tvParams cfg.M).tblEntries
                  ra.2.2
              MiniStateOk lib (seqListMini [[⟨.pick, 0⟩], [⟨.load, 0⟩],
                ifJzMini (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩],
                  [⟨.pushConst, 0⟩]]) (tvMainDispatch offs)]) cfg dataBits witBits
                (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA dAu)
                (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                  (tvMainMem cfg.M))
                (max (tvMode0Time cfg.M) (tvMode1Time cfg.M + jobsTime + 4) + 20) := by
            intro ao
            let PA (m : List ℕ) : Prop := PP m ∧ ao + 3 < 2 ^ cfg.W ∧
              (∀ u, u < 3 → ao + u < m.length ∧ ao + u ≠ cfg.M) ∧
              m.getD ao 0 = (if ra.1 then 1 else 0) ∧ m.getD (ao + 1) 0 = ra.2.1 ∧
              StoredTblsMemOk cfg m (m.getD (ao + 2) 0) (stop + 1) (tvParams cfg.M).tblEntries
                ra.2.2
            have hPA' : ∀ m m', MemMono cfg.M m m' → PA m → PA m' :=
              fun _ _ hm ⟨h1', h2', h3', h4', h5', h6'⟩ =>
                ⟨hPP _ _ hm h1', h2', fun u hu => ⟨lt_of_lt_of_le (h3' u hu).1 hm.1, (h3' u hu).2⟩,
                  by simpa using (memMono_getD hm (h3' 0 (by decide)).1
                    (h3' 0 (by decide)).2).trans h4',
                  (memMono_getD hm (h3' 1 (by decide)).1 (h3' 1 (by decide)).2).trans h5',
                  by rw [memMono_getD hm (h3' 2 (by decide)).1 (h3' 2 (by decide)).2]
                     exact storedTblsMemOk_mono hm h6'⟩
            have hpkA : MiniStateOk _ _ _ _ _ _ _ _ := sL (Δ := dAu)
              (by linarith only [hBau, hJM_0]) hPA'
              (miniBlockOk_pick 0 (ao :: okS :: P :: so :: vs) cs')
            have hlA : MiniStateOk _ _ _ _ _ _ _ _ := stk_load (lib := lib) (Mut := Mut) (s0 := s0)
              (dataBits := dataBits) (witBits := witBits) (addr := ao)
              (val := if ra.1 then 1 else 0) (stk := ao :: okS :: P :: so :: vs) (cs := cs')
              (Δ := dAu + 2) (by linarith only [hBau, hJM_0]) hPA'
              (fun m ⟨_, _, hu, h0', _, _⟩ => by
                have hlt0 : ao < m.length := by simpa using (hu 0 (by decide)).1
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0, Option.getD_some]
                  at h0'
                rw [List.getElem?_eq_getElem hlt0, h0'])
            have hAu0 : (if ra.1 then 1 else 0) = 0 →
                MiniStateOk lib (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩],
                  [⟨.pushConst, 0⟩]]) cfg dataBits witBits
                  (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA (dAu + 4))
                  (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                    (tvMainMem cfg.M)) 5 := by
              intro hrf
              have hraf : ra.1 = false := by cases h : ra.1 <;> simp [h] at hrf ⊢
              have hr0 : resV = 0 := by
                dsimp only [resV]; rw [heqM, ← hstopEq]; change (if ra.1 && _ then 1 else 0) = 0
                simp [hraf]
              rw [hr0]
              intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
              exact sD (dAu + 4) (by linarith only [hBau, hJM_0])
                (by linarith only [hDau]) hPA' (xs := [ao, okS, P, so]) rfl
                he hc' hr' hl' hp' hs' hct'
            have hAu1 : (if ra.1 then 1 else 0) ≠ 0 →
                MiniStateOk lib (tvMainDispatch offs) cfg dataBits witBits
                  (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA (dAu + 4))
                  (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                    (tvMainMem cfg.M))
                  (max (tvMode0Time cfg.M) (tvMode1Time cfg.M + jobsTime + 4) + 10) := by
              intro hrt
              have hrat : ra.1 = true := by cases h : ra.1 <;> simp [h] at hrt ⊢
              have hc0 : MiniStateOk _ _ _ _ _ _ _ _ := sL
                (Δ := dAu + 4) (by linarith only [hBau, hJM_0]) hPA'
                (miniBlockOk_pushConst 0 (hcW 0 (by decide)) (ao :: okS :: P :: so :: vs) cs')
              have hl0' : MiniStateOk _ _ _ _ _ _ _ _ := stk_load (lib := lib) (Mut := Mut)
                (s0 := s0) (dataBits := dataBits) (witBits := witBits) (addr := 0)
                (val := if dataBits 0 then 1 else 0) (stk := ao :: okS :: P :: so :: vs)
                (cs := cs') (Δ := dAu + 6) (by linarith only [hBau, hJM_0]) hPA'
                (fun m ⟨⟨⟨ht, _, _⟩, _⟩, _⟩ => hD0 m ht)
              have hM0 : (if dataBits 0 then 1 else 0) = 0 →
                  MiniStateOk lib (tvMode0Sub offs) cfg dataBits witBits
                    (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA
                      (dAu + 8))
                    (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                      (tvMainMem cfg.M)) (tvMode0Time cfg.M) := by
                intro hd0
                have hdb : dataBits 0 = false := by cases h : dataBits 0 <;> simp [h] at hd0 ⊢
                have hst0 : stop = min ((tvParams cfg.M).J - 1)
                    (readFinBE (tvPay cfg.M (tvDataX cfg dataBits)) (tvParams cfg.M).jReqBits 0) :=
                  by rw [hstopEq, hdb]; rfl
                have hr0 : resV = if tvMode0Spec cfg dataBits witBits then 1 else 0 := by
                  dsimp only [resV]; rw [heqM, ← hstopEq]
                  change (if ra.1 && (if dataBits 0 then _ else _) then 1 else 0) = _
                  simp [hrat, hdb]
                rw [hr0]
                intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
                exact stk_blk_mono
                  (tvMode0_execOk hC hM0Pay hCert hW Mut [ao, okS, P, so] vs r cs)
                  (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA (dAu + 8))
                  (StkInv cfg Mut dataBits witBits s0
                    ((if tvMode0Spec cfg dataBits witBits then 1 else 0) :: vs) cs' (fun _ => True)
                    (tvMainMem cfg.M))
                  (fun s ⟨h1', _, h3', ⟨_, hPm⟩, haW, haU, _, ha1', haT⟩ =>
                    ⟨h1', ⟨ao, okS, P, so, rfl, hPm, hv, hpv, haW, haU,
                      by rw [← hst0]; exact ha1', by rw [← hst0]; exact haT⟩,
                      by linarith only [h3', hDm0, hmax0]⟩)
                  (fun s s' ⟨_, h2', h3', _⟩ ⟨res, h1', hf', hl', _, ⟨_, _, _, _, _, hr⟩⟩ => by
                    rw [hr] at h1'; exact ⟨h1', memFrame_trans h2' hf' (fun _ _ h => h),
                      by linarith only [h3', hl', hDm0], trivial⟩)
                  he hc' hr' hl' hp' hs' hct'
              have hM1 : (if dataBits 0 then 1 else 0) ≠ 0 →
                  MiniStateOk lib (seqMini [⟨.call, offs.offJobs⟩] (tvMode1Sub offs))
                    cfg dataBits witBits
                    (StkInv cfg Mut dataBits witBits s0 (ao :: okS :: P :: so :: vs) cs' PA
                      (dAu + 8))
                    (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                      (tvMainMem cfg.M)) (tvMode1Time cfg.M + jobsTime + 4) := by
                intro hd1
                have hdb : dataBits 0 = true := by cases h : dataBits 0 <;> simp [h] at hd1 ⊢
                have hst1 : stop = (tvParams cfg.M).J - 1 := by rw [hstopEq, hdb]; rfl
                have hr1 : resV = if tvMode1Spec cfg dataBits witBits then 1 else 0 := by
                  dsimp only [resV]; rw [heqM, ← hstopEq]
                  change (if ra.1 && (if dataBits 0 then _ else _) then 1 else 0) = _
                  simp [hrat, hdb]
                rw [hr1]
                have hCJ : MiniStateOk _ _ _ _ _ _ _ _ := stk_call (s0 := s0) (Mut := Mut)
                  (args := []) (stk := ao :: okS :: P :: so :: vs) (cs := cs')
                  (P := PA) (Q := fun jp m => PA m ∧ JobsMemOk cfg m jp (natRoot200 cfg.M)
                    (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1)))) (Δ := dAu + 8) hJobs
                  (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
                  (by linarith only [hBau]) (fun _ _ => rfl)
                  (fun _ _ res hm hmm ⟨jp, hr, hjm⟩ => ⟨jp, hr, hPA' _ _ hmm hm, hjm⟩)
                intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
                exact stk_time_le (t2 := tvMode1Time cfg.M + jobsTime + 4)
                  (stk_seq_ex hCJ fun jp =>
                    stk_blk_mono
                      (tvMode1_execOk hC hCert hDiag (fun ctx => hN5eq.symm ▸ hDM ctx)
                        (fun ctx => hN5eq.symm ▸ hDT ctx) hW Mut [jp, ao, okS, P, so] vs r cs)
                      (StkInv cfg Mut dataBits witBits s0 (jp :: ao :: okS :: P :: so :: vs) cs'
                        (fun m => PA m ∧ JobsMemOk cfg m jp (natRoot200 cfg.M)
                          (extractDiagJobs cfg.M (fun j => dataBits (1 + j.1))))
                        (dAu + 8 + jobsMem + 2))
                      (StkInv cfg Mut dataBits witBits s0
                        ((if tvMode1Spec cfg dataBits witBits then 1 else 0) :: vs) cs'
                        (fun _ => True) (tvMainMem cfg.M))
                      (fun s ⟨h1', _, h3', ⟨⟨_, hPm⟩, haW, haU, _, ha1', haT⟩, hjm⟩ =>
                        ⟨h1', ⟨jp, ao, okS, P, so, rfl, hjm, hPm, hv, hpv, haW, haU,
                          by rw [← hst1]; exact ha1', by rw [← hst1]; exact haT⟩,
                          by linarith only [h3', hDm1, hmax0]⟩)
                      (fun s s' ⟨_, h2', h3', _⟩
                          ⟨res, h1', hf', hl', _, ⟨_, _, _, _, _, _, hr⟩⟩ => by
                        rw [hr] at h1'; exact ⟨h1', memFrame_trans h2' hf' (fun _ _ h => h),
                          by linarith only [h3', hl', hDm1], trivial⟩))
                  (by linarith only) he hc' hr' hl' hp' hs' hct'
              intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
              exact stk_time_le
                (t2 := max (tvMode0Time cfg.M) (tvMode1Time cfg.M + jobsTime + 4) + 10)
                (miniStateOk_seq hc0 (miniStateOk_seq hl0'
                  (miniStateOk_seq (stk_ifJz (by linarith only [hBau, hJM_0])
                    hmax0 hPA' hM0 hM1) miniStateOk_nil)))
                (by linarith only) he hc' hr' hl' hp' hs' hct'
            dsimp only; intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
            exact stk_time_le
              (miniStateOk_seq hpkA (miniStateOk_seq hlA
                (miniStateOk_seq (stk_ifJz (by linarith only [hBau, hJM_0])
                  hmax0 hPA' hAu0 hAu1) miniStateOk_nil))) hTAu he hc' hr' hl' hp' hs' hct'
          intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
          exact stk_time_le
            (t2 := auditTime + max (tvMode0Time cfg.M) (tvMode1Time cfg.M + jobsTime + 4) + 50)
            (miniStateOk_seq hp2 (miniStateOk_seq hc1 (miniStateOk_seq ha1 (miniStateOk_seq hl1
              (miniStateOk_seq hp1' (miniStateOk_seq hc1' (miniStateOk_seq hs1
                (miniStateOk_seq hp3 (stk_seq_ex hCA hAfterAu)))))))))
            (by linarith only) he hc' hr' hl' hp' hs' hct'
        have hZeroA : okS = 0 →
            MiniStateOk lib (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pop, 0⟩],
              [⟨.pushConst, 0⟩]]) cfg dataBits witBits
              (StkInv cfg Mut dataBits witBits s0 (okS :: P :: so :: vs) cs' PP (dPA + 2))
              (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True)
                (tvMainMem cfg.M)) 4 := by
          intro hz
          have hr0 : resV = 0 := by simp [resV, tvPreAuditSpec_zero hw hz]
          rw [hr0]
          intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
          exact sD (dPA + 2) (by linarith only [hBpa, hAM_0])
            (by linarith only [hDpa]) hPP (xs := [okS, P, so]) rfl he hc' hr' hl' hp' hs' hct'
        dsimp only; intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
        exact stk_time_le
          (miniStateOk_seq hpk0 (miniStateOk_seq hPA (miniStateOk_seq hpkS
            (miniStateOk_seq (stk_ifJz (by linarith only [hBpa, hAM_0]) hmax0 hPP
              hZeroA hRunA) miniStateOk_nil)))) hTP he hc' hr' hl' hp' hs' hct'
      intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
      exact stk_time_le (stk_seq_ex hCP hAfterP) hTSm he hc' hr' hl' hp' hs' hct'
    have hBig : (if cfg.M < J then 1 else 0) ≠ 0 →
        MiniStateOk lib (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])
          cfg dataBits witBits
          (StkInv cfg Mut dataBits witBits s0 (J :: so :: vs) cs' PS (dT5 + 10))
          (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
          3 := by
      intro hgt
      have hJgt : cfg.M < J := by
        by_cases h : cfg.M < J
        · exact h
        · simp [h] at hgt
      have hr0 : resV = 0 := by
        have hwL : (tvWitList cfg witBits).length = cfg.wLen := by simp [tvWitList]
        have hnv : ¬ tvValid cfg.M (tvParams cfg.M) := fun hv => by
          have := tvValid_J_le hv; change J ≤ cfg.M at this; linarith only [this, hJgt]
        simp [resV,
          transferVerifies_eq_tvBody cfg.M (tvDataX cfg dataBits) (tvWitList cfg witBits)
            hM (by linarith only [hw, hwL]), hnv]
      rw [hr0]
      intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
      exact sD (dT5 + 10) (by linarith only [hBt5, hPM_0])
        (by linarith only [hDt5]) hPS (xs := [J, so]) rfl he hc' hr' hl' hp' hs' hct'
    dsimp only; intro _c he _ _ _ _ hc' hr' hl' hp' hs' hct'
    exact stk_time_le
      (miniStateOk_seq hp0 (miniStateOk_seq hl0 (miniStateOk_seq hdL (miniStateOk_seq hp1
        (miniStateOk_seq hlt (miniStateOk_seq (stk_ifJz (by linarith only [hBt5, hPM_0]) hmax0
          hPS hSmall hBig) miniStateOk_nil)))))) hTT5 he hc' hr' hl' hp' hs' hct'
  have hSeqT5 : MiniStateOk lib (seqListMini ([⟨.call, offs.offT5⟩] ::
      [[⟨.pick, 0⟩], [⟨.load, 0⟩], [⟨.dataLen, 0⟩], [⟨.pick, 1⟩], [⟨.lt, 0⟩],
       ifJzMini (tvMainSmallJ offs)
         (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])]))
      cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 (k :: vs) cs' TrueM dK)
      (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
      (t5Time k + 2 + (tvMainTime cfg.M - (t5Time k + 2 + 10000 * N))) :=
    miniStateOk_seq (miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by simp only [List.getD_cons_zero]; exact le_rfl) h2)
      (fun he'' _ _ _ _ hc'' hr'' hl'' hp'' ⟨so, a, b', c', ht', opsPtr, harr, hops⟩ hct'' =>
        hAfterT5 so opsPtr (by have := harr.2.1; simp at this; omega)
          he'' hc'' hr'' hl'' hp'' ⟨a, b', c', ht', harr, hops⟩ hct'')
  have hAfterK : MiniStateOk lib (seqListMini ([⟨.call, offs.offT5⟩] ::
      [[⟨.pick, 0⟩], [⟨.load, 0⟩], [⟨.dataLen, 0⟩], [⟨.pick, 1⟩], [⟨.lt, 0⟩],
       ifJzMini (tvMainSmallJ offs)
         (seqListMini [[⟨.pop, 0⟩], [⟨.pop, 0⟩], [⟨.pushConst, 0⟩]])]))
      cfg dataBits witBits
      (fun s => ∃ rv, StkInv cfg Mut dataBits witBits s0 (rv :: vs) cs'
        (fun m => TrueM m ∧ rv = k)
        (2 + (5 + 4 + 14 * 1 + (([cfg.M].getD 0 0 + 1) * 14000 + 100)) + 2) s)
      (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
      (t5Time k + 2 + (tvMainTime cfg.M - (t5Time k + 2 + 10000 * N))) :=
    fun he' _ _ _ _ hc' hr' hl' hp' ⟨_, h1', h2', h3', ht, hrv⟩ hct' => by
      rw [hrv] at h1'; simp only [List.getD_cons_zero] at h3'
      exact hSeqT5 he' hc' hr' hl' hp' ⟨h1', h2', h3', ht⟩ hct'
  have hAll : MiniStateOk lib (tvMainCode offs) cfg dataBits witBits
      (StkInv cfg Mut dataBits witBits s0 vs cs' TrueM 0)
      (StkInv cfg Mut dataBits witBits s0 (resV :: vs) cs' (fun _ => True) (tvMainMem cfg.M))
      (tvMainTime cfg.M) :=
    miniStateOk_mono (fun _ h => h) (fun _ h => h)
      (by simp only [List.getD_cons_zero]; exact hTAll)
      (miniStateOk_seq h0 (miniStateOk_seq h1 hAfterK))
  exact hAll hext hc hrel hlen hpc
    ⟨hok0, memFrame_refl cfg.M _ s0, le_rfl, ⟨le_rfl, fun _ _ _ => rfl⟩⟩
    fun s' hpc' ⟨h1', h2', h3', _⟩ =>
      hcont s' hpc' ⟨[resV], h1', h2', h3', by linarith only [h3', hmax0], rfl⟩

end Main

end Superlinear.ComputationBridge.TransferMode
