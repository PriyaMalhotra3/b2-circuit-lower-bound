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

public import Superlinear.ComputationBridge.UniversalNPAndDiag
public import Superlinear.CompressionBridge.DiagRAMDecoupling

/-!
# RAM Compiler Core: `RStmt`, `diagProgWrapper`, `rCollectChoices`, `packJobs`
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear.ComputationBridge

/-! ### Part 1: Structured 16-Register `RAMInstr` Compiler (`stepRAMMicro`) -/

/-- Encode a `RAMOpcode` to its consecutive `0 .. 16` opcode word matching `decodeRAMOpcode`. -/
def encodeRAMOpcode : RAMOpcode → ℕ
  | RAMOpcode.loadImm => 0
  | RAMOpcode.copy => 1
  | RAMOpcode.add => 2
  | RAMOpcode.sub => 3
  | RAMOpcode.band => 4
  | RAMOpcode.bxor => 5
  | RAMOpcode.shl => 6
  | RAMOpcode.shr => 7
  | RAMOpcode.ult => 8
  | RAMOpcode.loadDescr => 9
  | RAMOpcode.loadWork => 10
  | RAMOpcode.storeWork => 11
  | RAMOpcode.storeOut => 12
  | RAMOpcode.jz => 13
  | RAMOpcode.choice => 14
  | RAMOpcode.accept => 15
  | RAMOpcode.reject => 16

lemma decodeRAMOpcode_encode (op : RAMOpcode) :
    decodeRAMOpcode (encodeRAMOpcode op) = some op := by
  cases op <;> rfl

/-- Encode a 5-word `RAMInstr` into `[op, x, y, z, imm]`. -/
def encodeRAMInstr (i : RAMInstr) : List ℕ :=
  [encodeRAMOpcode i.op, i.x.val, i.y.val, i.z.val, i.imm]

/-- Encode a list of `RAMInstr`s into consecutive `5`-word records. -/
def encodeRAMInstrs (prog : List RAMInstr) : List ℕ :=
  prog.flatMap encodeRAMInstr

lemma encodeRAMInstr_length (i : RAMInstr) : (encodeRAMInstr i).length = 5 := rfl

lemma encodeRAMInstrs_length (prog : List RAMInstr) :
    (encodeRAMInstrs prog).length = 5 * prog.length := by
  induction prog with
  | nil => simp [encodeRAMInstrs]
  | cons i rest ih =>
    simp only [encodeRAMInstrs, List.flatMap_cons, List.length_append, encodeRAMInstr_length,
      List.length_cons] at ih ⊢
    rw [ih]
    omega

/-- Scratch registers reserved by the `RStmt` compiler (`rZero = 15`, `rTmp = 14`). -/
def rZeroReg : Fin 16 := 15
def rTmpReg : Fin 16 := 14

/-- Structured imperative RAM program AST over registers `0 .. 13` (`rZeroReg = 15` stays `0`). -/
inductive RStmt : Type
  | nop
  | single (op : RAMOpcode) (x y z : Fin 16) (imm : ℕ)
  | seq (s₁ s₂ : RStmt)
  | ifZero (rx : Fin 16) (sThen sElse : RStmt)
  | whileLt (rIdx rBound : Fin 16) (sBody : RStmt)

/-- Instruction count of an `RStmt` independent of base address. -/
def RStmt.instrCount : RStmt → ℕ
  | .nop => 0
  | .single _ _ _ _ _ => 1
  | .seq s₁ s₂ => s₁.instrCount + s₂.instrCount
  | .ifZero _ sThen sElse => 1 + sElse.instrCount + 1 + sThen.instrCount
  | .whileLt _ _ sBody => 2 + sBody.instrCount + 1

/-- Compile an `RStmt` starting at word address `baseWord` into `List RAMInstr`. -/
def compileRStmt (baseWord : ℕ) : RStmt → List RAMInstr
  | .nop => []
  | .single op x y z imm => [⟨op, x, y, z, imm⟩]
  | .seq s₁ s₂ =>
    compileRStmt baseWord s₁ ++ compileRStmt (baseWord + 5 * s₁.instrCount) s₂
  | .ifZero rx sThen sElse =>
    let elseStart := baseWord + 5
    let jmpEndAddr := elseStart + 5 * sElse.instrCount
    let thenStart := jmpEndAddr + 5
    let endAddr := thenStart + 5 * sThen.instrCount
    [⟨RAMOpcode.jz, rx, 0, 0, thenStart⟩] ++
      compileRStmt elseStart sElse ++
      [⟨RAMOpcode.jz, rZeroReg, 0, 0, endAddr⟩] ++
      compileRStmt thenStart sThen
  | .whileLt rIdx rBound sBody =>
    let bodyStart := baseWord + 10
    let endAddr := bodyStart + 5 * sBody.instrCount + 5
    [⟨RAMOpcode.ult, rTmpReg, rIdx, rBound, 0⟩,
     ⟨RAMOpcode.jz, rTmpReg, 0, 0, endAddr⟩] ++
      compileRStmt bodyStart sBody ++
      [⟨RAMOpcode.jz, rZeroReg, 0, 0, baseWord⟩]

lemma compileRStmt_length (baseWord : ℕ) (s : RStmt) :
    (compileRStmt baseWord s).length = s.instrCount := by
  induction s generalizing baseWord with
  | nop => rfl
  | single _ _ _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [compileRStmt, RStmt.instrCount, List.length_append, ih₁, ih₂]
  | ifZero rx sThen sElse ihT ihE =>
    simp only [compileRStmt, RStmt.instrCount, List.length_append, List.length_cons,
      List.length_nil, ihT, ihE]
    try omega
  | whileLt rIdx rBound sBody ihB =>
    simp only [compileRStmt, RStmt.instrCount, List.length_append, List.length_cons,
      List.length_nil, ihB]
    try omega

/-- Sequential machine state for executing `RStmt` programs without bitonic/XOR boilerplate. -/
structure SeqMachine where
  regs : Fin 16 → ℕ
  pc : ℕ
  padded : Bool
  halted : Option Bool
  workMem : ℕ → ℕ
  outMem : ℕ → ℕ

/-- Execute one single non-control `RAMOpcode` deterministically given `choiceBit`. -/
def execSingleOp (w R A u : ℕ) (Dc : ℕ → ℕ) (op : RAMOpcode) (x y z : Fin 16) (imm : ℕ)
    (choiceBit : Bool) (m : SeqMachine) : Option SeqMachine :=
  if m.padded ∨ m.halted.isSome then none
  else
    let b := ramWordMask w imm
    let pcNext := m.pc + 5
    let adv (regs' : Fin 16 → ℕ) (pc' : ℕ) (wm' om' : ℕ → ℕ) : Option SeqMachine :=
      if pc' < 2 ^ w then some ⟨regs', pc', false, none, wm', om'⟩ else none
    match op with
    | .loadImm =>
      if choiceBit = false then adv (Function.update m.regs x b) pcNext m.workMem m.outMem
      else none
    | .copy =>
      if choiceBit = false then
        adv (Function.update m.regs x (m.regs y)) pcNext m.workMem m.outMem
      else none
    | .add =>
      if choiceBit = false then
        adv (Function.update m.regs x (ramWordMask w (m.regs y + m.regs z)))
          pcNext m.workMem m.outMem
      else none
    | .sub =>
      if choiceBit = false then
        let d := ramWordMask w (m.regs y + (2 ^ w - ramWordMask w (m.regs z)))
        adv (Function.update m.regs x d) pcNext m.workMem m.outMem
      else none
    | .band =>
      if choiceBit = false then
        adv (Function.update m.regs x (m.regs y &&& m.regs z)) pcNext m.workMem m.outMem
      else none
    | .bxor =>
      if choiceBit = false then
        adv (Function.update m.regs x (m.regs y ^^^ m.regs z)) pcNext m.workMem m.outMem
      else none
    | .shl =>
      if choiceBit = false then
        let s := m.regs z
        let v := if s < w then ramWordMask w (m.regs y <<< s) else 0
        adv (Function.update m.regs x v) pcNext m.workMem m.outMem
      else none
    | .shr =>
      if choiceBit = false then
        let s := m.regs z
        let v := if s < w then ramWordMask w (m.regs y >>> s) else 0
        adv (Function.update m.regs x v) pcNext m.workMem m.outMem
      else none
    | .ult =>
      if choiceBit = false then
        let v := if m.regs y < m.regs z then 1 else 0
        adv (Function.update m.regs x v) pcNext m.workMem m.outMem
      else none
    | .loadDescr =>
      let addr := m.regs y
      if addr < R * A ∧ choiceBit = false then
        adv (Function.update m.regs x (ramWordMask w (Dc addr))) pcNext m.workMem m.outMem
      else none
    | .loadWork =>
      let addr := ramWordMask w (m.regs y)
      if choiceBit = false then
        adv (Function.update m.regs x (ramWordMask w (m.workMem addr))) pcNext m.workMem m.outMem
      else none
    | .storeWork =>
      let addr := ramWordMask w (m.regs y)
      let v := ramWordMask w (m.regs x)
      if choiceBit = false then
        adv m.regs pcNext (Function.update m.workMem addr v) m.outMem
      else none
    | .storeOut =>
      let addr := m.regs y
      let v := m.regs x
      if addr < R * u / 16 ∧ v < 2 ∧ choiceBit = false then
        adv m.regs pcNext m.workMem (Function.update m.outMem addr v)
      else none
    | .jz =>
      if choiceBit = false then
        let tgt := if m.regs x = 0 then b else pcNext
        adv m.regs tgt m.workMem m.outMem
      else none
    | .choice =>
      let v := if choiceBit then 1 else 0
      adv (Function.update m.regs x v) pcNext m.workMem m.outMem
    | .accept =>
      if choiceBit = false then
        some ⟨fun _ => 0, 0, true, some true, m.workMem, m.outMem⟩
      else none
    | .reject => none

/-- Step-counting sequential semantics matching chronological `stepRAMMicro` execution. -/
def runRAMSteps (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ℕ → ℕ → RAMState → (ℕ → ℕ) → (ℕ → ℕ) → Option (ℕ → ℕ)
  | 0, _, st, _, om => if st.halted = some true then some om else none
  | rem + 1, r, st, wm, om =>
    let choiceBit := ch r
    if st.padded then
      match stepRAMMicro w R A u r choiceBit 0 st with
      | none => none
      | some (st', _) => runRAMSteps w R A u Dc ch rem (r + 1) st' wm om
    else if st.halted.isSome then none
    else if st.phase.val < 5 then
      let fetchAddr := st.pc + st.phase.val
      match stepRAMMicro w R A u r choiceBit (Dc fetchAddr) st with
      | none => none
      | some (st', _) => runRAMSteps w R A u Dc ch rem (r + 1) st' wm om
    else
      match decodeRAMOpcode (st.buf 0) with
      | none => none
      | some op =>
        if _hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
          let ry : Fin 16 := ⟨st.buf 2, _hxyz.2.1⟩
          let readVal := match op with
            | .loadDescr => Dc (st.regs ry)
            | .loadWork => wm (ramWordMask w (st.regs ry))
            | _ => 0
          match stepRAMMicro w R A u r choiceBit readVal st with
          | none => none
          | some (st', p0) =>
            let wm' :=
              if p0.reg = .work ∧ p0.isWrite then Function.update wm p0.addr p0.val else wm
            let om' :=
              if p0.reg = .out ∧ p0.isWrite then Function.update om p0.addr p0.val else om
            runRAMSteps w R A u Dc ch rem (r + 1) st' wm' om'
        else none

/-- Predicate asserting that `prog` is encoded starting at `baseWord` in `Dc` within `R * A`. -/
def ProgramLoaded (R A baseWord : ℕ) (Dc : ℕ → ℕ) (prog : List RAMInstr) : Prop :=
  baseWord + 5 * prog.length ≤ R * A ∧
  ∀ idx : ℕ, (h : idx < prog.length) →
    Dc (baseWord + 5 * idx) = encodeRAMOpcode prog[idx].op ∧
    Dc (baseWord + 5 * idx + 1) = prog[idx].x.val ∧
    Dc (baseWord + 5 * idx + 2) = prog[idx].y.val ∧
    Dc (baseWord + 5 * idx + 3) = prog[idx].z.val ∧
    Dc (baseWord + 5 * idx + 4) = prog[idx].imm

lemma programLoaded_mono {R A baseWord : ℕ} {Dc : ℕ → ℕ} {l₁ l₂ : List RAMInstr}
    (h : ProgramLoaded R A baseWord Dc (l₁ ++ l₂)) :
    ProgramLoaded R A baseWord Dc l₁ ∧
    ProgramLoaded R A (baseWord + 5 * l₁.length) Dc l₂ := by
  rcases h with ⟨hlen, hget⟩
  rw [List.length_append] at hlen
  refine ⟨⟨by omega, fun idx hi => ?_⟩, ⟨by omega, fun idx hi => ?_⟩⟩
  · have hi' : idx < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    have hg := hget idx hi'
    rw [List.getElem_append_left hi] at hg
    exact hg
  · have hi' : l₁.length + idx < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    have hg := hget (l₁.length + idx) hi'
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hg
    simp only [Nat.add_sub_cancel_left] at hg
    simpa [Nat.mul_add, Nat.add_assoc] using hg

/-- Post-accept padding execution: succeeds with `om` iff all remaining `ch` bits are `false`. -/
lemma runRAMSteps_padded_accept (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ∀ rem r regs pc ph buf wm om,
      runRAMSteps w R A u Dc ch rem r ⟨regs, pc, ph, buf, true, some true⟩ wm om =
        if ∀ k < rem, ch (r + k) = false then some om else none := by
  intro rem
  induction rem with
  | zero =>
    intro r regs pc ph buf wm om
    simp [runRAMSteps]
  | succ rem ih =>
    intro r regs pc ph buf wm om
    unfold runRAMSteps
    simp only [↓reduceIte, stepRAMMicro]
    by_cases hch : ch r = false
    · have hcht : (True ∧ ch r = false) = True := by simp [hch]
      simp only [hcht, ↓reduceIte, ih (r + 1)]
      by_cases h1 : ∀ k < rem, ch (r + 1 + k) = false <;>
        by_cases h2 : ∀ k < rem + 1, ch (r + k) = false
      · rw [if_pos h1, if_pos h2]
      · exfalso; apply h2
        intro k hk
        cases k with
        | zero => simpa using hch
        | succ k' => simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h1 k' (by omega)
      · exfalso; apply h1
        intro k' hk'
        simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h2 (k' + 1) (by omega)
      · rw [if_neg h1, if_neg h2]
    · have hchf : (True ∧ ch r = false) = False := by simp [hch]
      simp only [hchf, ↓reduceIte]
      by_cases h2 : ∀ k < rem + 1, ch (r + k) = false
      · exfalso; exact hch (by simpa using h2 0 (Nat.zero_lt_succ _))
      · rw [if_neg h2]

lemma stepRAMMicro_fetch_lt5 {w R A u r : ℕ} {ch : Bool} {rv : ℕ}
    {regs : Fin 16 → ℕ} {pc : ℕ} {ph : Fin 6} {buf : Fin 5 → ℕ}
    (hph : ph.val < 5) :
    stepRAMMicro w R A u r ch rv ⟨regs, pc, ph, buf, false, none⟩ =
      if pc + ph.val < R * A ∧ ch = false then
        some (⟨regs, pc, ⟨ph.val + 1, by omega⟩, Function.update buf ⟨ph.val, hph⟩ rv,
          false, none⟩, ⟨MemRegion.descr, pc + ph.val, r, false, rv⟩)
      else none := by
  unfold stepRAMMicro
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hph, ↓reduceDIte]

/-- Six-step fetch-and-execute lemma for a single `RAMInstr` at `m.pc`. -/
lemma runRAMSteps_execOneInstr {w R A u : ℕ} {Dc : ℕ → ℕ} {ch : ℕ → Bool}
    {rem r : ℕ} {m : SeqMachine} {i : RAMInstr}
    (hm_pad : m.padded = false) (hm_halt : m.halted = none)
    (hpc_ra : m.pc + 5 ≤ R * A)
    (hDc0 : Dc (m.pc) = encodeRAMOpcode i.op)
    (hDc1 : Dc (m.pc + 1) = i.x.val)
    (hDc2 : Dc (m.pc + 2) = i.y.val)
    (hDc3 : Dc (m.pc + 3) = i.z.val)
    (hDc4 : Dc (m.pc + 4) = i.imm) :
    runRAMSteps w R A u Dc ch (rem + 6) r
        ⟨m.regs, m.pc, 0, fun _ => 0, false, none⟩ m.workMem m.outMem =
      if ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false then
        match execSingleOp w R A u Dc i.op i.x i.y i.z i.imm (ch (r + 5)) m with
        | none => none
        | some m' =>
          if m'.padded then
            if ∀ k < rem, ch (r + 6 + k) = false then some m'.outMem else none
          else
            runRAMSteps w R A u Dc ch rem (r + 6)
              ⟨m'.regs, m'.pc, 0, fun _ => 0, false, none⟩ m'.workMem m'.outMem
      else none := by
  have h5_step : ∀ {ph : Fin 6} {buf : Fin 5 → ℕ}, (hph : ph.val < 5) →
      runRAMSteps w R A u Dc ch (rem + (5 - ph.val) + 1) (r + ph.val)
        ⟨m.regs, m.pc, ph, buf, false, none⟩ m.workMem m.outMem =
      if ch (r + ph.val) = false then
        runRAMSteps w R A u Dc ch (rem + (5 - (ph.val + 1)) + 1) (r + (ph.val + 1))
          ⟨m.regs, m.pc, ⟨ph.val + 1, by omega⟩,
            Function.update buf ⟨ph.val, hph⟩ (Dc (m.pc + ph.val)), false, none⟩
          m.workMem m.outMem
      else none := by
    intro ph buf hph
    have hrem : rem + (5 - ph.val) + 1 = (rem + (5 - (ph.val + 1)) + 1) + 1 := by omega
    conv_lhs => rw [hrem]; unfold runRAMSteps
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hph]
    rw [stepRAMMicro_fetch_lt5 hph]
    have hlt : m.pc + ph.val < R * A := by omega
    by_cases hch : ch (r + ph.val) = false
    · rw [if_pos ⟨hlt, hch⟩, if_pos hch]
      dsimp only
      rw [show r + ph.val + 1 = r + (ph.val + 1) by omega]
    · rw [if_neg (by simp [hch]), if_neg hch]
  have hs0 := h5_step (ph := ⟨0, by decide⟩) (buf := fun _ => 0) (by decide)
  have hs1 := h5_step (ph := ⟨1, by decide⟩)
    (buf := Function.update (fun _ => 0) ⟨0, by decide⟩ (Dc m.pc)) (by decide)
  have hs2 := h5_step (ph := ⟨2, by decide⟩) (buf := Function.update
    (Function.update (fun _ => 0) ⟨0, by decide⟩ (Dc m.pc)) ⟨1, by decide⟩ (Dc (m.pc + 1)))
    (by decide)
  have hs3 := h5_step (ph := ⟨3, by decide⟩) (buf := Function.update (Function.update
    (Function.update (fun _ => 0) ⟨0, by decide⟩ (Dc m.pc)) ⟨1, by decide⟩ (Dc (m.pc + 1)))
    ⟨2, by decide⟩ (Dc (m.pc + 2))) (by decide)
  have hs4 := h5_step (ph := ⟨4, by decide⟩) (buf := Function.update (Function.update
    (Function.update (Function.update (fun _ => 0) ⟨0, by decide⟩ (Dc m.pc))
    ⟨1, by decide⟩ (Dc (m.pc + 1))) ⟨2, by decide⟩ (Dc (m.pc + 2)))
    ⟨3, by decide⟩ (Dc (m.pc + 3))) (by decide)
  simp only [Nat.sub_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceSub]
    at hs0 hs1 hs2 hs3 hs4
  have htop : runRAMSteps w R A u Dc ch (rem + 6) r
      ⟨m.regs, m.pc, 0, fun _ => 0, false, none⟩ m.workMem m.outMem =
      runRAMSteps w R A u Dc ch (rem + 5 + 1) r
        ⟨m.regs, m.pc, 0, fun _ => 0, false, none⟩ m.workMem m.outMem := by
    rw [show rem + 6 = rem + 5 + 1 by omega]
  rw [htop]
  erw [hs0]
  by_cases hc0 : ch r = false
  · simp only [hc0, ↓reduceIte]
    erw [hs1]
    by_cases hc1 : ch (r + 1) = false
    · simp only [hc1, ↓reduceIte]
      erw [hs2]
      by_cases hc2 : ch (r + 2) = false
      · simp only [hc2, ↓reduceIte]
        erw [hs3]
        by_cases hc3 : ch (r + 3) = false
        · simp only [hc3, ↓reduceIte]
          erw [hs4]
          by_cases hc4 : ch (r + 4) = false
          · simp only [hc4, ↓reduceIte]
            clear hs0 hs1 hs2 hs3 hs4
            let buf5 : Fin 5 → ℕ := Function.update (Function.update (Function.update
              (Function.update (Function.update (fun _ => 0) 0 (Dc m.pc)) 1 (Dc (m.pc + 1)))
              2 (Dc (m.pc + 2))) 3 (Dc (m.pc + 3))) 4 (Dc (m.pc + 4))
            have hb0 : buf5 0 = encodeRAMOpcode i.op := by simp [buf5, hDc0]
            have hb1 : buf5 1 = i.x.val := by simp [buf5, hDc1]
            have hb2 : buf5 2 = i.y.val := by simp [buf5, hDc2]
            have hb3 : buf5 3 = i.z.val := by simp [buf5, hDc3]
            have hb4 : buf5 4 = i.imm := by simp [buf5, hDc4]
            have hrem1 : rem + 0 + 1 = rem + 1 := by omega
            change runRAMSteps w R A u Dc ch (rem + 0 + 1) (r + 5)
              ⟨m.regs, m.pc, 5, buf5, false, none⟩ m.workMem m.outMem = _
            rw [hrem1]
            conv_lhs => unfold runRAMSteps
            have hlt5 : ¬ ((5 : Fin 6).val < 5) := by decide
            simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hlt5]
            have hdec5 : decodeRAMOpcode (buf5 0) = some i.op := by
              rw [hb0]; exact decodeRAMOpcode_encode i.op
            have hxyz : buf5 1 < 16 ∧ buf5 2 < 16 ∧ buf5 3 < 16 := by
              rw [hb1, hb2, hb3]; exact ⟨i.x.isLt, i.y.isLt, i.z.isLt⟩
            rw [hdec5]
            dsimp only
            rw [dif_pos hxyz]
            have hyfin : (⟨buf5 2, hxyz.2.1⟩ : Fin 16) = i.y := Fin.ext hb2
            have hxfin : (⟨buf5 1, hxyz.1⟩ : Fin 16) = i.x := Fin.ext hb1
            have hzfin : (⟨buf5 3, hxyz.2.2⟩ : Fin 16) = i.z := Fin.ext hb3
            unfold stepRAMMicro execSingleOp
            simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Option.isSome_none,
              hlt5, hdec5, dif_pos hxyz, hm_pad, hm_halt, or_self]
            rw [hb4, hyfin, hxfin, hzfin]
            have hr6 : r + 5 + 1 = r + 6 := by omega
            cases hiop : i.op
            · -- loadImm
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- copy
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- add
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- sub
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- band
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- bxor
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- shl
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                by_cases hsh : m.regs i.z < w <;> simp [hc5, hpc, hsh, hr6]
            · -- shr
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                by_cases hsh : m.regs i.z < w <;> simp [hc5, hpc, hsh, hr6]
            · -- ult
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                by_cases hlt : m.regs i.y < m.regs i.z <;> simp [hc5, hpc, hlt, hr6]
            · -- loadDescr
              by_cases hc5 : ch (r + 5) = false <;> by_cases ha : m.regs i.y < R * A <;>
                by_cases hpc : m.pc + 5 < 2 ^ w <;> simp [hc5, ha, hpc, hr6]
            · -- loadWork
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- storeWork
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- storeOut
              by_cases hc5 : ch (r + 5) = false <;>
                by_cases ha : m.regs i.y < R * u / 16 <;>
                by_cases hv : m.regs i.x < 2 <;>
                by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, ha, hv, hpc, hr6]
            · -- jz
              by_cases hc5 : ch (r + 5) = false <;> by_cases hrz : m.regs i.x = 0 <;>
                by_cases hpc : m.pc + 5 < 2 ^ w <;>
                by_cases hbm : ramWordMask w i.imm < 2 ^ w <;>
                simp [hc5, hrz, hpc, hbm, hr6]
            · -- choice
              by_cases hc5 : ch (r + 5) = false <;> by_cases hpc : m.pc + 5 < 2 ^ w <;>
                simp [hc5, hpc, hr6]
            · -- accept
              by_cases hc5 : ch (r + 5) = false
              · simp only [hc5, ↓reduceIte, hr6]
                exact runRAMSteps_padded_accept w R A u Dc ch rem (r + 6) _ 0 0 _ m.workMem m.outMem
              · simp [hc5]
            · -- reject
              simp
          · simp [hc4]
        · simp [hc3]
      · simp [hc2]
    · simp [hc1]
  · simp [hc0]

/-- Structured outcome of executing a `RStmt`: either halted with `outMem`, or exited normally
to `(m', r', rem')`. -/
inductive ROutcome where
  | halted (outMem : ℕ → ℕ)
  | exited (m : SeqMachine) (r rem : ℕ)

/-- Big-step deterministic evaluator for `RStmt` matching `runRAMSteps` directly. -/
def evalRStmt (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    RStmt → SeqMachine → ℕ → ℕ → Option ROutcome
  | .nop, m, r, rem => some (.exited m r rem)
  | .single op x y z imm, m, r, rem =>
    if rem < 6 then none
    else if ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false then
      match execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
      | none => none
      | some m' =>
        if m'.padded then
          if ∀ k < rem - 6, ch (r + 6 + k) = false then some (.halted m'.outMem) else none
        else some (.exited m' (r + 6) (rem - 6))
    else none
  | .seq s₁ s₂, m, r, rem =>
    match evalRStmt w R A u Dc ch s₁ m r rem with
    | none => none
    | some (.halted om) => some (.halted om)
    | some (.exited m' r' rem') =>
      if _hle : rem' ≤ rem then evalRStmt w R A u Dc ch s₂ m' r' rem' else none
  | .ifZero rx sThen sElse, m, r, rem =>
    let elseStart := m.pc + 5
    let thenStart := elseStart + 5 * sElse.instrCount + 5
    let endAddr := thenStart + 5 * sThen.instrCount
    if rem < 6 ∨ m.padded ∨ m.halted.isSome ∨ ¬ (endAddr < 2 ^ w) then none
    else if ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false then
      if m.regs rx = 0 then
        evalRStmt w R A u Dc ch sThen { m with pc := thenStart } (r + 6) (rem - 6)
      else
        match evalRStmt w R A u Dc ch sElse { m with pc := elseStart } (r + 6) (rem - 6) with
        | none => none
        | some (.halted om) => some (.halted om)
        | some (.exited m' r' rem') =>
          if rem' < 6 ∨ m'.padded ∨ m'.halted.isSome ∨ m'.regs rZeroReg ≠ 0 then none
          else if ch r' = false ∧ ch (r' + 1) = false ∧ ch (r' + 2) = false ∧
              ch (r' + 3) = false ∧ ch (r' + 4) = false ∧ ch (r' + 5) = false then
            some (.exited { m' with pc := endAddr } (r' + 6) (rem' - 6))
          else none
    else none
  | .whileLt rIdx rBound sBody, m, r, rem =>
    let bodyStart := m.pc + 10
    let endAddr := bodyStart + 5 * sBody.instrCount + 5
    if hrem : rem < 12 ∨ m.padded ∨ m.halted.isSome ∨ ¬ (endAddr < 2 ^ w) then none
    else if ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
        ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
        ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false then
      if m.regs rIdx < m.regs rBound then
        let m1 : SeqMachine :=
          { m with regs := Function.update m.regs rTmpReg 1, pc := bodyStart }
        match hsub : evalRStmt w R A u Dc ch sBody m1 (r + 12) (rem - 12) with
        | none => none
        | some (.halted om) => some (.halted om)
        | some (.exited m' r' rem') =>
          if rem' < 6 ∨ m'.padded ∨ m'.halted.isSome ∨ m'.regs rZeroReg ≠ 0 ∨
              rem < rem' + 12 then none
          else if ch r' = false ∧ ch (r' + 1) = false ∧ ch (r' + 2) = false ∧
              ch (r' + 3) = false ∧ ch (r' + 4) = false ∧ ch (r' + 5) = false then
            evalRStmt w R A u Dc ch (.whileLt rIdx rBound sBody)
              { m' with pc := m.pc } (r' + 6) (rem' - 6)
          else none
      else
        let mExit : SeqMachine :=
          { m with regs := Function.update m.regs rTmpReg 0, pc := endAddr }
        some (.exited mExit (r + 12) (rem - 12))
    else none
termination_by s _ _ rem => (rem, sizeOf s)
decreasing_by
  all_goals
    simp only [Prod.lex_def]
    first
    | left; omega
    | right; exact ⟨trivial, by simp; try omega⟩
    | (rcases Nat.lt_or_eq_of_le ‹rem' ≤ rem› with hlt | heq
       · left; exact hlt
       · right; exact ⟨heq, by simp; try omega⟩)

lemma evalRStmt_progress (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ∀ (rem : ℕ) (s : RStmt) (m m' : SeqMachine) (r r' rem' : ℕ),
      evalRStmt w R A u Dc ch s m r rem = some (.exited m' r' rem') →
      rem' ≤ rem ∧ r' = r + (rem - rem') := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro s
    induction s with
    | nop =>
      intro m m' r r' rem' hev
      simp only [evalRStmt, Option.some.injEq, ROutcome.exited.injEq] at hev
      rcases hev with ⟨_, rfl, rfl⟩
      exact ⟨le_rfl, by omega⟩
    | single op x y z imm =>
      intro m m' r r' rem' hev
      unfold evalRStmt at hev
      by_cases h6 : rem < 6
      · rw [if_pos h6] at hev; cases hev
      · rw [if_neg h6] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · rw [if_pos hch] at hev
          cases hex : execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
          | none => rw [hex] at hev; cases hev
          | some m1 =>
            rw [hex] at hev; dsimp only at hev
            by_cases hpad : m1.padded = true
            · rw [if_pos hpad] at hev
              by_cases htail : ∀ k < rem - 6, ch (r + 6 + k) = false
              · rw [if_pos htail] at hev; cases hev
              · rw [if_neg htail] at hev; cases hev
            · rw [if_neg hpad] at hev
              simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
              rcases hev with ⟨_, rfl, rfl⟩
              exact ⟨Nat.sub_le _ _, by omega⟩
        · rw [if_neg hch] at hev; cases hev
    | seq s₁ s₂ ih₁ ih₂ =>
      intro m m' r r' rem' hev
      unfold evalRStmt at hev
      cases h1 : evalRStmt w R A u Dc ch s₁ m r rem with
      | none => rw [h1] at hev; cases hev
      | some out1 =>
        rw [h1] at hev
        cases out1 with
        | halted om => cases hev
        | exited m1 r1 rem1 =>
          dsimp only at hev
          obtain ⟨h1le, hr1⟩ := ih₁ m m1 r r1 rem1 h1
          rw [dif_pos h1le] at hev
          rcases Nat.eq_or_lt_of_le h1le with rfl | h1lt
          · obtain ⟨h2le, hr2⟩ := ih₂ m1 m' r1 r' rem' hev
            exact ⟨h2le, by omega⟩
          · obtain ⟨h2le, hr2⟩ := ihRem rem1 h1lt s₂ m1 m' r1 r' rem' hev
            exact ⟨le_trans h2le h1lt.le, by omega⟩
    | ifZero rx sThen sElse _ _ =>
      intro m m' r r' rem' hev
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)
      · rw [if_pos hbad] at hev; cases hev
      · rw [if_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false
        · rw [if_pos hch] at hev
          by_cases hrx : m.regs rx = 0
          · rw [if_pos hrx] at hev
            have hlt : rem - 6 < rem := by omega
            obtain ⟨hle, hr⟩ := ihRem (rem - 6) hlt sThen
              { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 } m' (r + 6) r' rem' hev
            exact ⟨le_trans hle (Nat.sub_le _ _), by omega⟩
          · rw [if_neg hrx] at hev
            cases hE : evalRStmt w R A u Dc ch sElse
                { m with pc := m.pc + 5 } (r + 6) (rem - 6) with
            | none => rw [hE] at hev; cases hev
            | some outE =>
              rw [hE] at hev
              cases outE with
              | halted om => cases hev
              | exited m1 r1 rem1 =>
                dsimp only at hev
                have hlt : rem - 6 < rem := by omega
                obtain ⟨hle1, hr1⟩ := ihRem (rem - 6) hlt sElse
                  { m with pc := m.pc + 5 } m1 (r + 6) r1 rem1 hE
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
                    rcases hev with ⟨_, rfl, rfl⟩
                    exact ⟨by omega, by omega⟩
                  · rw [if_neg hch1] at hev; cases hev
        · rw [if_neg hch] at hev; cases hev
    | whileLt rIdx rBound sBody _ =>
      intro m m' r r' rem' hev
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)
      · rw [dif_pos hbad] at hev; cases hev
      · rw [dif_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
            ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
            ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false
        · rw [if_pos hch] at hev
          by_cases hlt : m.regs rIdx < m.regs rBound
          · rw [if_pos hlt] at hev
            cases hB : evalRStmt w R A u Dc ch sBody
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) (rem - 12) with
            | none => rw [hB] at hev; cases hev
            | some outB =>
              rw [hB] at hev
              cases outB with
              | halted om => cases hev
              | exited m1 r1 rem1 =>
                dsimp only at hev
                have hlt12 : rem - 12 < rem := by omega
                obtain ⟨hle1, hr1⟩ := ihRem (rem - 12) hlt12 sBody
                  { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                  m1 (r + 12) r1 rem1 hB
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0 ∨ rem < rem1 + 12
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    have hlt6 : rem1 - 6 < rem := by omega
                    obtain ⟨hle2, hr2⟩ := ihRem (rem1 - 6) hlt6 (.whileLt rIdx rBound sBody)
                      { m1 with pc := m.pc } m' (r1 + 6) r' rem' hev
                    exact ⟨by omega, by omega⟩
                  · rw [if_neg hch1] at hev; cases hev
          · rw [if_neg hlt] at hev
            simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
            rcases hev with ⟨_, rfl, rfl⟩
            exact ⟨Nat.sub_le _ _, by omega⟩
        · rw [if_neg hch] at hev; cases hev

/-- Sequential composition rule for `evalRStmt`. -/
lemma evalRStmt_seq (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (s₁ s₂ : RStmt) (m : SeqMachine) (r rem : ℕ) :
    evalRStmt w R A u Dc ch (.seq s₁ s₂) m r rem =
      match evalRStmt w R A u Dc ch s₁ m r rem with
      | none => none
      | some (.halted om) => some (.halted om)
      | some (.exited m' r' rem') => evalRStmt w R A u Dc ch s₂ m' r' rem' := by
  conv_lhs => unfold evalRStmt
  cases h1 : evalRStmt w R A u Dc ch s₁ m r rem with
  | none => rfl
  | some out1 =>
    cases out1 with
    | halted om => rfl
    | exited m' r' rem' =>
      dsimp only
      rw [dif_pos (evalRStmt_progress w R A u Dc ch rem s₁ m m' r r' rem' h1).1]

/-- Predicate asserting an `RStmt` contains no raw `.jz` and never writes `rZeroReg` or
`rTmpReg`. -/
def RStmt.SafeRegs : RStmt → Prop
  | .nop => True
  | .single op x _ _ _ => op ≠ .jz ∧ x ≠ rZeroReg ∧ x ≠ rTmpReg
  | .seq s₁ s₂ => s₁.SafeRegs ∧ s₂.SafeRegs
  | .ifZero _ sThen sElse => sThen.SafeRegs ∧ sElse.SafeRegs
  | .whileLt _ _ sBody => sBody.SafeRegs

lemma execSingleOp_inv {w R A u : ℕ} {Dc : ℕ → ℕ} {op : RAMOpcode} {x y z : Fin 16}
    {imm : ℕ} {cb : Bool} {m m' : SeqMachine}
    (hop : op ≠ .jz ∧ x ≠ rZeroReg ∧ x ≠ rTmpReg) (hz : m.regs rZeroReg = 0)
    (h : execSingleOp w R A u Dc op x y z imm cb m = some m')
    (hpad : m'.padded = false) :
    m'.halted = none ∧ m'.pc = m.pc + 5 ∧ m'.regs rZeroReg = 0 := by
  have hx : rZeroReg ≠ x := hop.2.1.symm
  cases op with
  | jz => exact absurd rfl hop.1
  | accept =>
    unfold execSingleOp at h; dsimp only at h
    split_ifs at h; cases h; simp at hpad
  | reject =>
    unfold execSingleOp at h; dsimp only at h
    split_ifs at h
  | loadImm | copy | add | sub | band | bxor | shl | shr | ult | loadDescr | loadWork |
      choice =>
    unfold execSingleOp at h; dsimp only at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, by simp [Function.update_of_ne hx, hz]⟩
  | storeWork | storeOut =>
    unfold execSingleOp at h; dsimp only at h
    (split_ifs at h; cases h; exact ⟨rfl, rfl, hz⟩)

/-- Key invariant for safe `RStmt`s: remaining steps only decrease, non-halting state stays
unpadded/unhalted, `rZeroReg` stays `0`, and exit `pc` advances by exact `5 * s.instrCount`. -/
lemma evalRStmt_inv (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ∀ (rem : ℕ) (s : RStmt) (m m' : SeqMachine) (r r' rem' : ℕ),
      s.SafeRegs → m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      evalRStmt w R A u Dc ch s m r rem = some (.exited m' r' rem') →
      rem' ≤ rem ∧ m'.padded = false ∧ m'.halted = none ∧
        m'.regs rZeroReg = 0 ∧ m'.pc = m.pc + 5 * s.instrCount := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro s
    induction s with
    | nop =>
      intro m m' r r' rem' _ hp hh hz hev
      simp only [evalRStmt, Option.some.injEq, ROutcome.exited.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, hp, hh, hz, by simp [RStmt.instrCount]⟩
    | single op x y z imm =>
      intro m m' r r' rem' hs _ _ hz hev
      unfold evalRStmt at hev
      by_cases h6 : rem < 6
      · rw [if_pos h6] at hev; cases hev
      · rw [if_neg h6] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · rw [if_pos hch] at hev
          cases hex : execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
          | none => rw [hex] at hev; cases hev
          | some m1 =>
            rw [hex] at hev; dsimp only at hev
            by_cases hp1 : m1.padded = true
            · rw [if_pos hp1] at hev
              by_cases htail : ∀ k < rem - 6, ch (r + 6 + k) = false
              · rw [if_pos htail] at hev; cases hev
              · rw [if_neg htail] at hev; cases hev
            · rw [if_neg hp1] at hev
              simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hpF : m1.padded = false := Bool.eq_false_iff.mpr hp1
              obtain ⟨hh1, hpc1, hz1⟩ := execSingleOp_inv hs hz hex hpF
              exact ⟨Nat.sub_le _ _, hpF, hh1, hz1, by simpa [RStmt.instrCount] using hpc1⟩
        · rw [if_neg hch] at hev; cases hev
    | seq s₁ s₂ ih₁ ih₂ =>
      intro m m' r r' rem' hs hp hh hz hev
      rcases hs with ⟨hs₁, hs₂⟩
      rw [evalRStmt_seq] at hev
      cases h1 : evalRStmt w R A u Dc ch s₁ m r rem with
      | none => rw [h1] at hev; cases hev
      | some out1 =>
        rw [h1] at hev
        cases out1 with
        | halted om => cases hev
        | exited m1 r1 rem1 =>
          dsimp only at hev
          obtain ⟨hrem1, hp1, hh1, hz1, hpc1⟩ := ih₁ m m1 r r1 rem1 hs₁ hp hh hz h1
          rcases Nat.eq_or_lt_of_le hrem1 with rfl | hlt1
          · obtain ⟨hrem', hp', hh', hz', hpc'⟩ := ih₂ m1 m' r1 r' rem' hs₂ hp1 hh1 hz1 hev
            refine ⟨hrem', hp', hh', hz', ?_⟩
            rw [hpc', hpc1, RStmt.instrCount]; omega
          · obtain ⟨hrem', hp', hh', hz', hpc'⟩ :=
              ihRem rem1 hlt1 s₂ m1 m' r1 r' rem' hs₂ hp1 hh1 hz1 hev
            refine ⟨le_trans hrem' hlt1.le, hp', hh', hz', ?_⟩
            rw [hpc', hpc1, RStmt.instrCount]; omega
    | ifZero rx sThen sElse _ _ =>
      intro m m' r r' rem' hs hp hh hz hev
      rcases hs with ⟨hsT, hsE⟩
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)
      · rw [if_pos hbad] at hev; cases hev
      · rw [if_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false
        · rw [if_pos hch] at hev
          by_cases hrx : m.regs rx = 0
          · rw [if_pos hrx] at hev
            have hlt6 : rem - 6 < rem := by omega
            obtain ⟨hrem', hp', hh', hz', hpc'⟩ :=
              ihRem (rem - 6) hlt6 sThen { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 }
                m' (r + 6) r' rem' hsT hp hh hz hev
            refine ⟨le_trans hrem' (Nat.sub_le _ _), hp', hh', hz', ?_⟩
            rw [hpc', RStmt.instrCount]
            dsimp only
            omega
          · rw [if_neg hrx] at hev
            cases hE : evalRStmt w R A u Dc ch sElse { m with pc := m.pc + 5 } (r + 6) (rem - 6)
                with
            | none => rw [hE] at hev; cases hev
            | some outE =>
              rw [hE] at hev
              cases outE with
              | halted om => cases hev
              | exited m1 r1 rem1 =>
                dsimp only at hev
                have hlt6 : rem - 6 < rem := by omega
                obtain ⟨hrem1, hp1, hh1, hz1, hpc1⟩ :=
                  ihRem (rem - 6) hlt6 sElse { m with pc := m.pc + 5 } m1 (r + 6) r1 rem1
                    hsE hp hh hz hE
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    refine ⟨by omega, hp1, hh1, hz1, ?_⟩
                    simp [RStmt.instrCount]; omega
                  · rw [if_neg hch1] at hev; cases hev
        · rw [if_neg hch] at hev; cases hev
    | whileLt rIdx rBound sBody _ =>
      intro m m' r r' rem' hs hp hh hz hev
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)
      · rw [dif_pos hbad] at hev; cases hev
      · rw [dif_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
            ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
            ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false
        · rw [if_pos hch] at hev
          by_cases hcmp : m.regs rIdx < m.regs rBound
          · rw [if_pos hcmp] at hev
            cases hB : evalRStmt w R A u Dc ch sBody
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) (rem - 12) with
            | none => rw [hB] at hev; cases hev
            | some outB =>
              rw [hB] at hev
              cases outB with
              | halted om => cases hev
              | exited m1 r1 rem1 =>
                dsimp only at hev
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0 ∨ rem < rem1 + 12
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    have hp1 : m1.padded = false := Bool.eq_false_iff.mpr (by
                      intro h; exact hbad1 (Or.inr (Or.inl h)))
                    have hh1 : m1.halted = none := by
                      cases hm : m1.halted with
                      | none => rfl
                      | some _ => exact absurd (Or.inr (Or.inr (Or.inl (by simp [hm])))) hbad1
                    have hz1 : m1.regs rZeroReg = 0 := by
                      by_contra hnz
                      exact hbad1 (Or.inr (Or.inr (Or.inr (Or.inl hnz))))
                    obtain ⟨hrem', hp', hh', hz', hpc'⟩ := ihRem (rem1 - 6) (by omega)
                      (.whileLt rIdx rBound sBody) { m1 with pc := m.pc } m' (r1 + 6) r' rem' hs
                      hp1 hh1 hz1 hev
                    exact ⟨by omega, hp', hh', hz', hpc'⟩
                  · rw [if_neg hch1] at hev; cases hev
          · rw [if_neg hcmp] at hev
            simp only [Option.some.injEq, ROutcome.exited.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            refine ⟨Nat.sub_le _ _, hp, hh, ?_, ?_⟩
            · dsimp only; rw [Function.update_of_ne (by decide)]; exact hz
            · simp [RStmt.instrCount]; omega
        · rw [if_neg hch] at hev; cases hev

lemma runRAMSteps_lt6 {w R A u : ℕ} {Dc : ℕ → ℕ} {ch : ℕ → Bool}
    {m : SeqMachine} (_hm_pad : m.padded = false) (_hm_halt : m.halted = none)
    {rem r : ℕ} (hrem : rem < 6) :
    runRAMSteps w R A u Dc ch rem r
      ⟨m.regs, m.pc, 0, fun _ => 0, false, none⟩ m.workMem m.outMem = none := by
  have aux : ∀ k, ∀ (ph : Fin 6) (buf : Fin 5 → ℕ) (r0 : ℕ),
      k + ph.val < 6 →
      runRAMSteps w R A u Dc ch k r0
        ⟨m.regs, m.pc, ph, buf, false, none⟩ m.workMem m.outMem = none := by
    intro k
    induction k with
    | zero => intro ph buf r0 _; simp [runRAMSteps]
    | succ k ihk =>
      intro ph buf r0 hk
      unfold runRAMSteps
      have hph5 : ph.val < 5 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, hph5]
      rw [stepRAMMicro_fetch_lt5 hph5]
      split_ifs
      · exact ihk ⟨ph.val + 1, by omega⟩ _ (r0 + 1)
          (by simpa using (by omega : k + (ph.val + 1) < 6))
      · rfl
  exact aux rem 0 (fun _ => 0) r (by simpa using hrem)

lemma programLoaded_cons {R A baseWord : ℕ} {Dc : ℕ → ℕ} {i : RAMInstr} {rest : List RAMInstr}
    (h : ProgramLoaded R A baseWord Dc (i :: rest)) :
    ProgramLoaded R A baseWord Dc [i] ∧ ProgramLoaded R A (baseWord + 5) Dc rest := by
  simpa using programLoaded_mono (l₁ := [i]) (l₂ := rest) h

lemma programLoaded_get {R A baseWord : ℕ} {Dc : ℕ → ℕ} {prog : List RAMInstr}
    (h : ProgramLoaded R A baseWord Dc prog) {idx : ℕ} (hi : idx < prog.length) :
    baseWord + 5 * idx + 5 ≤ R * A ∧
    Dc (baseWord + 5 * idx) = encodeRAMOpcode prog[idx].op ∧
    Dc (baseWord + 5 * idx + 1) = prog[idx].x.val ∧
    Dc (baseWord + 5 * idx + 2) = prog[idx].y.val ∧
    Dc (baseWord + 5 * idx + 3) = prog[idx].z.val ∧
    Dc (baseWord + 5 * idx + 4) = prog[idx].imm := by
  have _hmul : 5 * (idx + 1) ≤ 5 * prog.length := Nat.mul_le_mul_left 5 hi
  exact ⟨by have := h.1; omega, h.2 idx hi⟩

/-- Main `RStmt` compiler correctness theorem: executing `runRAMSteps` from `m.pc` with
`compileRStmt m.pc s` stored in `Dc` agrees identically with `evalRStmt`. -/
theorem runRAMSteps_compileRStmt (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ∀ (rem : ℕ) (s : RStmt) (m : SeqMachine) (r : ℕ) (rest : List RAMInstr),
      s.SafeRegs → m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      ProgramLoaded R A m.pc Dc (compileRStmt m.pc s ++ rest) →
      m.pc + 5 * s.instrCount < 2 ^ w →
      runRAMSteps w R A u Dc ch rem r
          ⟨m.regs, m.pc, 0, fun _ => 0, false, none⟩ m.workMem m.outMem =
        match evalRStmt w R A u Dc ch s m r rem with
        | none => none
        | some (.halted om) => some om
        | some (.exited m' r' rem') =>
          runRAMSteps w R A u Dc ch rem' r'
            ⟨m'.regs, m'.pc, 0, fun _ => 0, false, none⟩ m'.workMem m'.outMem := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro s
    induction s with
    | nop =>
      intro m r rest _ _ _ _ _ _
      simp [evalRStmt]
    | single op x y z imm =>
      intro m r rest hs hp hh hz hprog hpc
      unfold evalRStmt
      by_cases hrem6 : rem < 6
      · simp only [hrem6, ↓reduceIte]
        exact runRAMSteps_lt6 hp hh hrem6
      · simp only [hrem6, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, rem = k + 6 := ⟨rem - 6, by omega⟩
        subst hk
        simp only [compileRStmt, List.cons_append, List.nil_append] at hprog
        obtain ⟨hra, hd0, hd1, hd2, hd3, hd4⟩ := programLoaded_get hprog (idx := 0) (by simp)
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hra hd0 hd1 hd2 hd3 hd4
        rw [runRAMSteps_execOneInstr (i := ⟨op, x, y, z, imm⟩) hp hh hra hd0 hd1 hd2 hd3 hd4]
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · rw [if_pos hch, if_pos hch]
          cases hex : execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
          | none => rfl
          | some m' =>
            dsimp only
            rw [Nat.add_sub_cancel]
            by_cases hmp : m'.padded
            · simp only [hmp, ↓reduceIte]
              split_ifs <;> rfl
            · simp only [hmp, Bool.false_eq_true, ↓reduceIte]
        · rw [if_neg hch, if_neg hch]
    | seq s₁ s₂ ih₁ ih₂ =>
      intro m r rest hs hp hh hz hprog hpc
      rcases hs with ⟨hs₁, hs₂⟩
      simp only [compileRStmt, List.append_assoc] at hprog
      have hlen1 : s₁.instrCount = (compileRStmt m.pc s₁).length :=
        (compileRStmt_length m.pc s₁).symm
      obtain ⟨_, hp2⟩ := programLoaded_mono hprog
      have hpc1 : m.pc + 5 * s₁.instrCount < 2 ^ w := by
        simp only [RStmt.instrCount] at hpc; omega
      rw [ih₁ m r _ hs₁ hp hh hz hprog hpc1]
      rw [evalRStmt_seq]
      cases h1 : evalRStmt w R A u Dc ch s₁ m r rem with
      | none => rfl
      | some out1 =>
        cases out1 with
        | halted om => rfl
        | exited m1 r1 rem1 =>
          obtain ⟨hrem1, hmp1, hmh1, hmz1, hmpc1⟩ := evalRStmt_inv w R A u Dc ch rem s₁ m m1
            r r1 rem1 hs₁ hp hh hz h1
          have hprog2 : ProgramLoaded R A m1.pc Dc (compileRStmt m1.pc s₂ ++ rest) := by
            rw [hmpc1]; rw [← hlen1] at hp2; exact hp2
          have hpc2 : m1.pc + 5 * s₂.instrCount < 2 ^ w := by
            rw [hmpc1]; simp only [RStmt.instrCount] at hpc; omega
          rcases Nat.eq_or_lt_of_le hrem1 with rfl | hlt1
          · exact ih₂ m1 r1 rest hs₂ hmp1 hmh1 hmz1 hprog2 hpc2
          · exact ihRem rem1 hlt1 s₂ m1 r1 rest hs₂ hmp1 hmh1 hmz1 hprog2 hpc2
    | ifZero rx sThen sElse _ _ =>
      intro m r rest hs hp hh hz hprog hpc
      rcases hs with ⟨hsT, hsE⟩
      let elseStart := m.pc + 5
      let jmpEndAddr := elseStart + 5 * sElse.instrCount
      let thenStart := jmpEndAddr + 5
      let endAddr := thenStart + 5 * sThen.instrCount
      have hend_eq : m.pc + 5 * (RStmt.ifZero rx sThen sElse).instrCount = endAddr := by
        simp only [RStmt.instrCount, endAddr, thenStart, jmpEndAddr, elseStart]; omega
      have hend_lt : endAddr < 2 ^ w := hend_eq ▸ hpc
      unfold evalRStmt
      dsimp only
      have hltW : m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w := by
        simpa [endAddr, thenStart, jmpEndAddr, elseStart] using hend_lt
      by_cases hrem6 : rem < 6
      · have hbad : rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
            ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w) :=
          Or.inl hrem6
        rw [if_pos hbad]
        exact runRAMSteps_lt6 hp hh hrem6
      · have hbad : ¬ (rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
            ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)) := by
          simp [hrem6, hp, hh, hltW]
        rw [if_neg hbad]
        obtain ⟨k, hk⟩ : ∃ k, rem = k + 6 := ⟨rem - 6, by omega⟩
        subst hk
        simp only [compileRStmt, List.cons_append, List.append_assoc, List.nil_append] at hprog
        obtain ⟨hpHead, hpTail⟩ := programLoaded_cons hprog
        obtain ⟨hra0, hd0, hd1, hd2, hd3, hd4⟩ := programLoaded_get hpHead (idx := 0) (by simp)
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hra0 hd0 hd1 hd2 hd3 hd4
        rw [runRAMSteps_execOneInstr (i := ⟨.jz, rx, 0, 0, thenStart⟩)
          hp hh hra0 hd0 hd1 hd2 hd3 hd4]
        by_cases hch5 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · rw [if_pos hch5]
          by_cases hc5 : ch (r + 5) = false
          · have hc6 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false :=
              ⟨hch5.1, hch5.2.1, hch5.2.2.1, hch5.2.2.2.1, hch5.2.2.2.2, hc5⟩
            rw [if_pos hc6]
            have hthen_lt : thenStart < 2 ^ w := by simp only [endAddr] at hend_lt; omega
            have hthen_mod : ramWordMask w thenStart = thenStart := Nat.mod_eq_of_lt hthen_lt
            have hend_mod : ramWordMask w endAddr = endAddr := Nat.mod_eq_of_lt hend_lt
            obtain ⟨_, hpAfterE⟩ := programLoaded_mono hpTail
            have hpJmpT := hpAfterE
            rw [compileRStmt_length] at hpJmpT
            obtain ⟨hpJmp, hpT⟩ := programLoaded_cons hpJmpT
            by_cases hrx : m.regs rx = 0
            · have hex : execSingleOp w R A u Dc RAMOpcode.jz rx 0 0 thenStart false m =
                  some { m with pc := thenStart } := by
                simp [execSingleOp, hp, hh, hrx, hthen_mod, hthen_lt]
              rw [hc5, hex]
              simp only [hp, Bool.false_eq_true, ↓reduceIte, hrx, Nat.add_sub_cancel]
              simpa only [hp, hh] using ihRem k (by omega) sThen { m with pc := thenStart }
                (r + 6) rest hsT hp hh hz (by simpa [thenStart, jmpEndAddr, elseStart] using hpT)
                (by simp only [endAddr] at hend_lt; exact hend_lt)
            · have helse_lt : m.pc + 5 < 2 ^ w := by
                simp only [endAddr, thenStart, jmpEndAddr, elseStart] at hend_lt; omega
              have hex : execSingleOp w R A u Dc RAMOpcode.jz rx 0 0 thenStart false m =
                  some { m with pc := elseStart } := by
                simp [execSingleOp, hp, hh, hrx, helse_lt, elseStart]
              rw [hc5, hex]
              simp only [hp, Bool.false_eq_true, ↓reduceIte, hrx, Nat.add_sub_cancel]
              have hmE :
                  SeqMachine.mk m.regs (m.pc + 5) false m.halted m.workMem m.outMem =
                  { m with pc := elseStart } := by
                cases m; simp_all [elseStart]
              rw [hmE]
              have helse_end : elseStart + 5 * sElse.instrCount < 2 ^ w := by
                simp only [endAddr, thenStart, jmpEndAddr] at hend_lt; omega
              rw [ihRem k (by omega) sElse { m with pc := elseStart } (r + 6) _ hsE hp hh hz
                hpTail helse_end]
              cases hE : evalRStmt w R A u Dc ch sElse { m with pc := elseStart } (r + 6) k with
              | none => rfl
              | some outE =>
                cases outE with
                | halted om => rfl
                | exited m1 r1 rem1 =>
                  obtain ⟨hrem1, hmp1, hmh1, hmz1, hmpc1⟩ := evalRStmt_inv w R A u Dc ch k sElse
                    { m with pc := elseStart } m1 (r + 6) r1 rem1 hsE hp hh hz hE
                  have hm1_pc : m1.pc = jmpEndAddr := by simpa [jmpEndAddr, elseStart] using hmpc1
                  dsimp only
                  by_cases hrem1_6 : rem1 < 6
                  · have hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                        m1.regs rZeroReg ≠ 0 := Or.inl hrem1_6
                    rw [if_pos hbad1]
                    exact runRAMSteps_lt6 hmp1 hmh1 hrem1_6
                  · have hbad1 : ¬ (rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                        m1.regs rZeroReg ≠ 0) := by
                      simp [hrem1_6, hmp1, hmh1, hmz1]
                    rw [if_neg hbad1]
                    obtain ⟨k1, hk1⟩ : ∃ k1, rem1 = k1 + 6 := ⟨rem1 - 6, by omega⟩
                    subst hk1
                    obtain ⟨hraJ, hdJ0, hdJ1, hdJ2, hdJ3, hdJ4⟩ :=
                      programLoaded_get hpJmp (idx := 0) (by simp)
                    simp only [Nat.mul_zero, Nat.add_zero,
                      List.getElem_cons_zero] at hraJ hdJ0 hdJ1 hdJ2 hdJ3 hdJ4
                    rw [hm1_pc]
                    rw [runRAMSteps_execOneInstr (m := { m1 with pc := jmpEndAddr })
                      (i := ⟨.jz, rZeroReg, 0, 0, endAddr⟩)
                      hmp1 hmh1 hraJ hdJ0 hdJ1 hdJ2 hdJ3 hdJ4]
                    by_cases hc15 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                        ch (r1 + 3) = false ∧ ch (r1 + 4) = false
                    · by_cases hc1_5 : ch (r1 + 5) = false
                      · have hc16 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                            ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false :=
                          ⟨hc15.1, hc15.2.1, hc15.2.2.1, hc15.2.2.2.1, hc15.2.2.2.2, hc1_5⟩
                        have hexJ : execSingleOp w R A u Dc RAMOpcode.jz rZeroReg 0 0 endAddr
                            false { m1 with pc := jmpEndAddr } =
                            some { m1 with pc := endAddr } := by
                          simp [execSingleOp, hmp1, hmh1, hmz1, hend_mod, hend_lt]
                        rw [if_pos hc16, if_pos hc15, hc1_5, hexJ]
                        simp [hmp1, endAddr, thenStart, jmpEndAddr, elseStart]
                      · have hnc16 : ¬ (ch r1 = false ∧ ch (r1 + 1) = false ∧
                            ch (r1 + 2) = false ∧ ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧
                            ch (r1 + 5) = false) := fun h => hc1_5 h.2.2.2.2.2
                        rw [if_pos hc15, if_neg hnc16]
                        simp [execSingleOp, hmp1, hmh1, hc1_5]
                    · have hnc16 : ¬ (ch r1 = false ∧ ch (r1 + 1) = false ∧
                          ch (r1 + 2) = false ∧ ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧
                          ch (r1 + 5) = false) :=
                        fun h => hc15 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
                      rw [if_neg hc15, if_neg hnc16]
          · have hnc6 : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false) :=
              fun h => hc5 h.2.2.2.2.2
            rw [if_neg hnc6]
            simp [execSingleOp, hp, hh, hc5]
        · have hnc6 : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
              ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false) :=
            fun h => hch5 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [if_neg hch5, if_neg hnc6]
    | whileLt rIdx rBound sBody _ =>
      intro m r rest hs hp hh hz hprog hpc
      let bodyStart := m.pc + 10
      let jmpBackAddr := bodyStart + 5 * sBody.instrCount
      let endAddr := jmpBackAddr + 5
      have hend_eq : m.pc + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount = endAddr := by
        simp only [RStmt.instrCount, endAddr, jmpBackAddr, bodyStart]; omega
      have hend_lt : endAddr < 2 ^ w := hend_eq ▸ hpc
      have hbody_lt : bodyStart < 2 ^ w := by simp only [endAddr, jmpBackAddr] at hend_lt; omega
      have hjmp_lt : jmpBackAddr < 2 ^ w := by simp only [endAddr] at hend_lt; omega
      have hend_mod : ramWordMask w endAddr = endAddr := Nat.mod_eq_of_lt hend_lt
      have hm_mod : ramWordMask w m.pc = m.pc := Nat.mod_eq_of_lt (by omega)
      unfold evalRStmt
      dsimp only
      have hltW : m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w := by
        simpa [endAddr, jmpBackAddr, bodyStart] using hend_lt
      by_cases hrem12 : rem < 12
      · have hbad : rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
            ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w) := Or.inl hrem12
        rw [dif_pos hbad]
        by_cases hrem6 : rem < 6
        · exact runRAMSteps_lt6 hp hh hrem6
        · obtain ⟨k, hk⟩ : ∃ k, rem = k + 6 := ⟨rem - 6, by omega⟩
          subst hk
          simp only [compileRStmt, List.cons_append, List.append_assoc, List.nil_append] at hprog
          obtain ⟨hpUlt, _⟩ := programLoaded_cons hprog
          obtain ⟨hra0, hd0, hd1, hd2, hd3, hd4⟩ := programLoaded_get hpUlt (idx := 0) (by simp)
          simp only [Nat.mul_zero, Nat.add_zero,
            List.getElem_cons_zero] at hra0 hd0 hd1 hd2 hd3 hd4
          rw [runRAMSteps_execOneInstr (i := ⟨.ult, rTmpReg, rIdx, rBound, 0⟩)
            hp hh hra0 hd0 hd1 hd2 hd3 hd4]
          by_cases hch0 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
              ch (r + 3) = false ∧ ch (r + 4) = false
          · rw [if_pos hch0]
            cases hex0 : execSingleOp w R A u Dc RAMOpcode.ult rTmpReg rIdx rBound 0
                (ch (r + 5)) m with
            | none => rfl
            | some m1 =>
              have hp1 : m1.padded = false := by
                simp only [execSingleOp, hp, hh] at hex0
                split_ifs at hex0 <;> cases hex0 <;> rfl
              have hh1 : m1.halted = none := by
                simp only [execSingleOp, hp, hh] at hex0
                split_ifs at hex0 <;> cases hex0 <;> rfl
              simp only [hp1, Bool.false_eq_true, ↓reduceIte]
              exact runRAMSteps_lt6 hp1 hh1 (by omega)
          · rw [if_neg hch0]
      · have hbad : ¬ (rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
            ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)) := by
          simp [hrem12, hp, hh, hltW]
        rw [dif_neg hbad]
        obtain ⟨k, hk⟩ : ∃ k, rem = k + 12 := ⟨rem - 12, by omega⟩
        subst hk
        simp only [compileRStmt, List.cons_append, List.append_assoc, List.nil_append] at hprog
        obtain ⟨hpUlt, hpRest1⟩ := programLoaded_cons hprog
        obtain ⟨hpJzExit, hpBodyPlus⟩ := programLoaded_cons hpRest1
        obtain ⟨_, hpBackPlus⟩ := programLoaded_mono hpBodyPlus
        have hlenB : 5 * (compileRStmt bodyStart sBody).length = 5 * sBody.instrCount := by
          rw [compileRStmt_length]
        rw [hlenB] at hpBackPlus
        obtain ⟨hpBack, _⟩ := programLoaded_cons hpBackPlus
        obtain ⟨hra0, hd0, hd1, hd2, hd3, hd4⟩ := programLoaded_get hpUlt (idx := 0) (by simp)
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hra0 hd0 hd1 hd2 hd3 hd4
        have hk6_eq : k + 12 = (k + 6) + 6 := by omega
        conv_lhs =>
          rw [hk6_eq, runRAMSteps_execOneInstr (i := ⟨.ult, rTmpReg, rIdx, rBound, 0⟩)
            hp hh hra0 hd0 hd1 hd2 hd3 hd4]
        by_cases hch0 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · by_cases hc5 : ch (r + 5) = false
          · have hpc5_lt : m.pc + 5 < 2 ^ w := by omega
            let vUlt := if m.regs rIdx < m.regs rBound then 1 else 0
            let m1 : SeqMachine :=
              { m with regs := Function.update m.regs rTmpReg vUlt, pc := m.pc + 5 }
            have hex0 : execSingleOp w R A u Dc RAMOpcode.ult rTmpReg rIdx rBound 0 false m =
                some m1 := by
              simp [execSingleOp, hp, hh, hpc5_lt, m1, vUlt]
            conv_lhs => rw [if_pos hch0, hc5, hex0]
            dsimp only
            rw [if_neg (by simp [m1, hp])]
            obtain ⟨hra1, hd10, hd11, hd12, hd13, hd14⟩ :=
              programLoaded_get hpJzExit (idx := 0) (by simp)
            simp only [Nat.mul_zero, Nat.add_zero,
              List.getElem_cons_zero] at hra1 hd10 hd11 hd12 hd13 hd14
            rw [runRAMSteps_execOneInstr (m := m1) (i := ⟨.jz, rTmpReg, 0, 0, endAddr⟩)
              hp hh hra1 hd10 hd11 hd12 hd13 hd14]
            by_cases hch1 : ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
                ch (r + 9) = false ∧ ch (r + 10) = false
            · by_cases hc11 : ch (r + 11) = false
              · have hchAll : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                    ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
                    ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
                    ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false :=
                  ⟨hch0.1, hch0.2.1, hch0.2.2.1, hch0.2.2.2.1, hch0.2.2.2.2, hc5,
                   hch1.1, hch1.2.1, hch1.2.2.1, hch1.2.2.2.1, hch1.2.2.2.2, hc11⟩
                have hch1' : ch (r + 6) = false ∧ ch (r + 6 + 1) = false ∧
                    ch (r + 6 + 2) = false ∧ ch (r + 6 + 3) = false ∧
                    ch (r + 6 + 4) = false := by
                  simpa [Nat.add_assoc] using hch1
                conv_lhs => rw [if_pos hch1', hc11]
                rw [if_pos hchAll]
                by_cases hcmp : m.regs rIdx < m.regs rBound
                · have hrTmp : m1.regs rTmpReg = 1 := by simp [m1, vUlt, hcmp]
                  have hbody_lt' : m.pc + 5 + 5 < 2 ^ w := by simpa [bodyStart] using hbody_lt
                  have hex1 : execSingleOp w R A u Dc RAMOpcode.jz rTmpReg 0 0 endAddr false m1 =
                      some { m1 with pc := bodyStart } := by
                    unfold execSingleOp
                    rw [hrTmp]
                    simp [m1, hp, hh, bodyStart, hbody_lt']
                  rw [hex1]
                  simp only [m1, hp, Bool.false_eq_true, ↓reduceIte, hcmp]
                  have hsubEq : k + 12 - 12 = k := by omega
                  rw [hsubEq]
                  have hz1 : m1.regs rZeroReg = 0 := by
                    simp [m1, Function.update_of_ne (by decide : rZeroReg ≠ rTmpReg), hz]
                  have hsub : evalRStmt w R A u Dc ch sBody
                      { m with regs := Function.update m.regs rTmpReg 1, pc := bodyStart }
                      (r + 12) k =
                      evalRStmt w R A u Dc ch sBody { m1 with pc := bodyStart } (r + 12) k := by
                    simp [m1, vUlt, hcmp]
                  have hmB : SeqMachine.mk (Function.update m.regs rTmpReg 1) (m.pc + 10)
                      m.padded m.halted m.workMem m.outMem =
                      { m with regs := Function.update m.regs rTmpReg 1, pc := bodyStart } := rfl
                  have hpcB : { m1 with pc := bodyStart }.pc + 5 * sBody.instrCount < 2 ^ w := by
                    dsimp only; simp only [endAddr, jmpBackAddr] at hend_lt; omega
                  rw [ihRem k (by omega) sBody { m1 with pc := bodyStart } (r + 12) _ hs
                    hp hh hz1 (by simpa [m1, bodyStart] using hpBodyPlus) hpcB]
                  rw [← hsub, hmB]
                  have hr12 : r + 6 + 6 = r + 12 := by omega
                  rw [hr12]
                  cases hB : evalRStmt w R A u Dc ch sBody
                      { m with regs := Function.update m.regs rTmpReg 1, pc := bodyStart }
                      (r + 12) k with
                  | none => rfl
                  | some outB =>
                    cases outB with
                    | halted om => rfl
                    | exited m2 r2 rem2 =>
                      obtain ⟨hrem2, hmp2, hmh2, hmz2, hmpc2⟩ := evalRStmt_inv w R A u Dc ch k
                        sBody { m with regs := Function.update m.regs rTmpReg 1, pc := bodyStart }
                        m2 (r + 12) r2 rem2 hs hp hh hz1 hB
                      have hm2_pc : m2.pc = jmpBackAddr := by
                        simpa [jmpBackAddr, bodyStart] using hmpc2
                      have hrem2_le : ¬ (k + 12 < rem2 + 12) := by omega
                      by_cases hrem2_6 : rem2 < 6
                      · simp only [hrem2_6, hmp2, hmh2, Bool.false_eq_true, Option.isSome_none,
                          true_or, ↓reduceIte]
                        exact runRAMSteps_lt6 hmp2 hmh2 hrem2_6
                      · simp only [hrem2_6, hmp2, hmh2, hmz2, hrem2_le, ne_eq, not_true_eq_false,
                          Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte]
                        obtain ⟨k2, hk2⟩ : ∃ k2, rem2 = k2 + 6 := ⟨rem2 - 6, by omega⟩
                        subst hk2
                        obtain ⟨hraB, hdB0, hdB1, hdB2, hdB3, hdB4⟩ :=
                          programLoaded_get hpBack (idx := 0) (by simp)
                        simp only [Nat.mul_zero, Nat.add_zero,
                          List.getElem_cons_zero] at hraB hdB0 hdB1 hdB2 hdB3 hdB4
                        rw [hm2_pc]
                        dsimp only [jmpBackAddr, bodyStart]
                        rw [show m.pc + 10 + 5 * sBody.instrCount =
                            m.pc + 5 + 5 + 5 * sBody.instrCount by omega]
                        rw [runRAMSteps_execOneInstr
                          (m := { m2 with pc := m.pc + 5 + 5 + 5 * sBody.instrCount })
                          (i := ⟨.jz, rZeroReg, 0, 0, m.pc⟩)
                          hmp2 hmh2 hraB hdB0 hdB1 hdB2 hdB3 hdB4]
                        by_cases hc25 : ch r2 = false ∧ ch (r2 + 1) = false ∧
                            ch (r2 + 2) = false ∧ ch (r2 + 3) = false ∧ ch (r2 + 4) = false
                        · by_cases hc2_5 : ch (r2 + 5) = false
                          · have hexB : execSingleOp w R A u Dc RAMOpcode.jz rZeroReg 0 0 m.pc
                                false { m2 with pc := m.pc + 5 + 5 + 5 * sBody.instrCount } =
                                some { m2 with pc := m.pc } := by
                              simp [execSingleOp, hmp2, hmh2, hmz2, hm_mod,
                                show m.pc < 2 ^ w by omega]
                            rw [if_pos hc25,
                              if_pos ⟨hc25.1, hc25.2.1, hc25.2.2.1, hc25.2.2.2.1,
                                hc25.2.2.2.2, hc2_5⟩,
                              hc2_5, hexB, show k2 + 6 - 6 = k2 by omega]
                            simpa only [hmp2, hmh2, Bool.false_eq_true, ↓reduceIte] using
                              ihRem k2 (by omega) (.whileLt rIdx rBound sBody)
                                { m2 with pc := m.pc } (r2 + 6) rest hs hmp2 hmh2 hmz2
                                (by simpa only [compileRStmt, List.cons_append, List.nil_append,
                                      List.append_assoc, Nat.add_assoc] using hprog) hpc
                          · have hnc26 : ¬ (ch r2 = false ∧ ch (r2 + 1) = false ∧
                                ch (r2 + 2) = false ∧ ch (r2 + 3) = false ∧
                                ch (r2 + 4) = false ∧ ch (r2 + 5) = false) :=
                              fun h => hc2_5 h.2.2.2.2.2
                            rw [if_pos hc25, if_neg hnc26]
                            simp [hc2_5, execSingleOp, hmp2, hmh2]
                        · have hnc26 : ¬ (ch r2 = false ∧ ch (r2 + 1) = false ∧
                              ch (r2 + 2) = false ∧ ch (r2 + 3) = false ∧
                              ch (r2 + 4) = false ∧ ch (r2 + 5) = false) :=
                            fun h => hc25 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
                          rw [if_neg hc25, if_neg hnc26]
                · have hrTmp : m1.regs rTmpReg = 0 := by simp [m1, vUlt, hcmp]
                  have hex1 : execSingleOp w R A u Dc RAMOpcode.jz rTmpReg 0 0 endAddr false m1 =
                      some { m1 with pc := endAddr } := by
                    unfold execSingleOp
                    rw [hrTmp]
                    simp [m1, hp, hh, hend_mod, hend_lt]
                  rw [hex1]
                  simp only [m1, vUlt, hp, ↓reduceIte, hcmp, endAddr, jmpBackAddr, bodyStart,
                    Nat.add_assoc, Nat.add_sub_cancel]
                  have hr12 : r + 6 + 6 = r + 12 := by omega
                  rw [hr12]
                  rfl
              · have hch1' : ch (r + 6) = false ∧ ch (r + 6 + 1) = false ∧
                    ch (r + 6 + 2) = false ∧ ch (r + 6 + 3) = false ∧
                    ch (r + 6 + 4) = false := by
                  simpa [Nat.add_assoc] using hch1
                have hncAll : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                    ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
                    ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
                    ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) :=
                  fun h => hc11 h.2.2.2.2.2.2.2.2.2.2.2
                rw [if_pos hch1', if_neg hncAll]
                simp [execSingleOp, show r + 6 + 5 = r + 11 by omega, hc11]
            · have hnc1' : ¬ (ch (r + 6) = false ∧ ch (r + 6 + 1) = false ∧
                  ch (r + 6 + 2) = false ∧ ch (r + 6 + 3) = false ∧
                  ch (r + 6 + 4) = false) := by
                intro h; apply hch1; simpa [Nat.add_assoc] using h
              have hncAll : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                  ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
                  ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
                  ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) :=
                fun h => hch1 ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
              rw [if_neg hnc1', if_neg hncAll]
          · have hncAll : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
                ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
                ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
                ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) :=
              fun h => hc5 h.2.2.2.2.2.1
            rw [if_neg hncAll]
            simp [execSingleOp, hp, hh, hc5]
        · have hncAll : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
              ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
              ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
              ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) :=
            fun h => hch0 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [if_neg hch0, if_neg hncAll]


/-! ### Part 2B: `RStmt` Combinators and Sequential Semantics Helpers -/

def rImm (r : Fin 16) (v : ℕ) : RStmt := .single .loadImm r 0 0 v
def rCopy (dst src : Fin 16) : RStmt := .single .copy dst src 0 0
def rAdd (dst a b : Fin 16) : RStmt := .single .add dst a b 0
def rSub (dst a b : Fin 16) : RStmt := .single .sub dst a b 0
def rBand (dst a b : Fin 16) : RStmt := .single .band dst a b 0
def rBxor (dst a b : Fin 16) : RStmt := .single .bxor dst a b 0
def rShl (dst a b : Fin 16) : RStmt := .single .shl dst a b 0
def rShr (dst a b : Fin 16) : RStmt := .single .shr dst a b 0
def rUlt (dst a b : Fin 16) : RStmt := .single .ult dst a b 0
def rLoadDescr (dst addr : Fin 16) : RStmt := .single .loadDescr dst addr 0 0
def rLoadWork (dst addr : Fin 16) : RStmt := .single .loadWork dst addr 0 0
def rStoreWork (val addr : Fin 16) : RStmt := .single .storeWork val addr 0 0
def rStoreOut (val addr : Fin 16) : RStmt := .single .storeOut val addr 0 0
def rChoice (dst : Fin 16) : RStmt := .single .choice dst 0 0 0
def rAccept : RStmt := .single .accept 0 0 0 0
def rReject : RStmt := .single .reject 0 0 0 0

def rSeqList : List RStmt → RStmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (rSeqList ss)

def rAssertZero (rx : Fin 16) : RStmt := .ifZero rx .nop rReject
def rAssertNonZero (rx : Fin 16) : RStmt := .ifZero rx rReject .nop

def rAssertEq (a b rTmp : Fin 16) : RStmt :=
  rSeqList [rBxor rTmp a b, rAssertZero rTmp]

def rAssertLt (a b rTmp : Fin 16) : RStmt :=
  rSeqList [rUlt rTmp a b, rAssertNonZero rTmp]

def rAddImm (dst src : Fin 16) (imm : ℕ) (rScratch : Fin 16) : RStmt :=
  rSeqList [rImm rScratch imm, rAdd dst src rScratch]

def rReadWorkConst (dst : Fin 16) (addr : ℕ) (rAddr : Fin 16) : RStmt :=
  rSeqList [rImm rAddr addr, rLoadWork dst rAddr]

def rWriteWorkConst (val : Fin 16) (addr : ℕ) (rAddr : Fin 16) : RStmt :=
  rSeqList [rImm rAddr addr, rStoreWork val rAddr]

/-- Shift-and-add multiplication `dst := a * b` (assuming `b < 2 ^ bitBound`), using
registers `rI, rBit, rShiftA, rOne` (all distinct from `a, b, dst, rZeroReg, rTmpReg`). -/
def rMulConstBits (dst a b rI rBit rShiftA rOne : Fin 16) (bitBound : ℕ) : RStmt :=
  rSeqList
    [ rImm dst 0,
      rImm rI 0,
      rImm rOne 1,
      rImm rBit bitBound,
      .whileLt rI rBit
        (rSeqList
          [ rShr rShiftA b rI,
            rBand rShiftA rShiftA rOne,
            .ifZero rShiftA .nop
              (rSeqList [rShl rShiftA a rI, rAdd dst dst rShiftA]),
            rAdd rI rI rOne ]) ]

lemma rImm_safe (r : Fin 16) (hr : r ≠ rZeroReg ∧ r ≠ rTmpReg) (v : ℕ) :
    (rImm r v).SafeRegs := ⟨by decide, hr⟩
lemma rCopy_safe (d s : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rCopy d s).SafeRegs := ⟨by decide, hd⟩
lemma rAdd_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rAdd d a b).SafeRegs := ⟨by decide, hd⟩
lemma rSub_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rSub d a b).SafeRegs := ⟨by decide, hd⟩
lemma rBand_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rBand d a b).SafeRegs := ⟨by decide, hd⟩
lemma rBxor_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rBxor d a b).SafeRegs := ⟨by decide, hd⟩
lemma rShl_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rShl d a b).SafeRegs := ⟨by decide, hd⟩
lemma rShr_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rShr d a b).SafeRegs := ⟨by decide, hd⟩
lemma rUlt_safe (d a b : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rUlt d a b).SafeRegs := ⟨by decide, hd⟩
lemma rLoadDescr_safe (d a : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rLoadDescr d a).SafeRegs := ⟨by decide, hd⟩
lemma rLoadWork_safe (d a : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rLoadWork d a).SafeRegs := ⟨by decide, hd⟩
lemma rStoreWork_safe (v a : Fin 16) (hv : v ≠ rZeroReg ∧ v ≠ rTmpReg) :
    (rStoreWork v a).SafeRegs := ⟨by decide, hv⟩
lemma rStoreOut_safe (v a : Fin 16) (hv : v ≠ rZeroReg ∧ v ≠ rTmpReg) :
    (rStoreOut v a).SafeRegs := ⟨by decide, hv⟩
lemma rChoice_safe (d : Fin 16) (hd : d ≠ rZeroReg ∧ d ≠ rTmpReg) :
    (rChoice d).SafeRegs := ⟨by decide, hd⟩
lemma rAccept_safe : rAccept.SafeRegs := ⟨by decide, by decide, by decide⟩
lemma rReject_safe : rReject.SafeRegs := ⟨by decide, by decide, by decide⟩

lemma rSeqList_safe : ∀ l : List RStmt, (∀ s ∈ l, s.SafeRegs) → (rSeqList l).SafeRegs
  | [], _ => trivial
  | [s], h => h s (by simp)
  | s :: t :: rest, h =>
    ⟨h s (by simp), rSeqList_safe (t :: rest) fun u hu => h u (by simp [hu])⟩

/-- Bit-splitting identity for XOR over disjoint power-of-two aligned bit fields. -/
lemma nat_xor_split_two_pow {k a b c d : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    ((a + 2 ^ k * b) ^^^ (c + 2 ^ k * d)) = (a ^^^ c) + 2 ^ k * (b ^^^ d) := by
  have hac : (a ^^^ c) < 2 ^ k := Nat.xor_lt_two_pow ha hc
  have hdisj : ∀ (x y : ℕ), x < 2 ^ k → x + 2 ^ k * y = x ||| (y <<< k) := by
    intro x y hx
    rw [Nat.add_comm, Nat.mul_comm, ← Nat.shiftLeft_eq]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < k
    · have hy0 : (decide (k ≤ i) && y.testBit (i - k)) = false := by
        simp [Nat.not_le_of_lt hi]
      rw [hy0, Bool.or_false]
      have hdiv : (y <<< k + x) / 2 ^ i = y * 2 ^ (k - i) + x / 2 ^ i := by
        rw [Nat.shiftLeft_eq]
        have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hk]
        have hmul : y * (2 ^ i * 2 ^ (k - i)) + x = x + (y * 2 ^ (k - i)) * 2 ^ i := by ring
        rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
      have h2 : 2 ∣ y * 2 ^ (k - i) := by
        have hk1 : 1 ≤ k - i := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
        rw [hm, pow_succ]
        exact ⟨y * 2 ^ m, by ring⟩
      rcases h2 with ⟨q, hq⟩
      rw [hq, Nat.add_comm (2 * q), Nat.add_mul_mod_self_left]
    · have hxi : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
      rw [hxi, Bool.false_or, decide_eq_true (Nat.le_of_not_lt hi), Bool.true_and]
      rw [Nat.shiftLeft_eq, Nat.mul_comm y (2 ^ k)]
      have hk : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hk, ← Nat.div_div_eq_div_mul, show 2 ^ k * y + x = x + y * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [hdisj a b ha, hdisj c d hc, hdisj (a ^^^ c) (b ^^^ d) hac]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hni : ¬ (k ≤ i) := Nat.not_le_of_lt hi
    simp [hni]
  · have hki : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
    have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)
    have hc0 : c.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpow)
    simp [hki, ha0, hc0]


/-! ### Part 2D: Equivalence Between `runRAMSteps` and `DiagRAMDecoupling.runRAMSeqLoop` -/

/-- Exact bridge equating `runRAMSeqLoop` (from `stepIdx = 0`) with `runRAMSteps` over `rem =
ramSeqNumSteps R A u` steps starting at row `R * A` from `ramInitState`. -/
theorem runRAMSeqLoop_eq_runRAMSteps (w R A u : ℕ) (Dc : Fin (R * A) → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool)
    (_hnonempty : 0 < ramSeqNumSteps R A u) :
    let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u then ch ⟨r - R * A, hr.2⟩ else false
    ∀ stepIdx, (hle : stepIdx < ramSeqNumSteps R A u) →
      ∀ st wm om,
        runRAMSeqLoop w R A u Dc ch stepIdx st wm om =
          runRAMSteps w R A u DcNat chNat (ramSeqNumSteps R A u - stepIdx) (R * A + stepIdx)
            st wm om := by
  intro DcNat chNat stepIdx hle
  have aux : ∀ rem stepIdx, stepIdx + rem = ramSeqNumSteps R A u → 0 < rem →
      ∀ st wm om,
        runRAMSeqLoop w R A u Dc ch stepIdx st wm om =
          runRAMSteps w R A u DcNat chNat rem (R * A + stepIdx) st wm om := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ihRem =>
      intro stepIdx hsum hpos st wm om
      have hlt : stepIdx < ramSeqNumSteps R A u := by omega
      unfold runRAMSeqLoop
      rw [dif_pos hlt]
      have hch_eq : chNat (R * A + stepIdx) = ch ⟨stepIdx, hlt⟩ := by
        dsimp only [chNat]
        rw [dif_pos ⟨Nat.le_add_right _ _, by simp [hlt]⟩]
        simp
      have hstep_eq : runRAMSeqStep w R A u (R * A + stepIdx) Dc (ch ⟨stepIdx, hlt⟩) st wm om =
          (if st.padded then
            match stepRAMMicro w R A u (R * A + stepIdx) (chNat (R * A + stepIdx)) 0 st with
            | none => none
            | some (st', _) => some (st', wm, om)
          else if st.halted.isSome then none
          else if st.phase.val < 5 then
            let fetchAddr := st.pc + st.phase.val
            match stepRAMMicro w R A u (R * A + stepIdx) (chNat (R * A + stepIdx))
                (DcNat fetchAddr) st with
            | none => none
            | some (st', _) => some (st', wm, om)
          else
            match decodeRAMOpcode (st.buf 0) with
            | none => none
            | some op =>
              if hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16 then
                let ry : Fin 16 := ⟨st.buf 2, hxyz.2.1⟩
                let readVal := match op with
                  | .loadDescr => DcNat (st.regs ry)
                  | .loadWork => wm (ramWordMask w (st.regs ry))
                  | _ => 0
                match stepRAMMicro w R A u (R * A + stepIdx) (chNat (R * A + stepIdx))
                    readVal st with
                | none => none
                | some (st', p0) =>
                  let wm' :=
                    if p0.reg = .work ∧ p0.isWrite then Function.update wm p0.addr p0.val else wm
                  let om' :=
                    if p0.reg = .out ∧ p0.isWrite then Function.update om p0.addr p0.val else om
                  some (st', wm', om')
              else none) := by
        rw [hch_eq]
        unfold runRAMSeqStep
        by_cases hp : st.padded
        · simp only [hp, ↓reduceIte]
          cases hs : stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩) 0 st with
          | none => rfl
          | some res =>
            rcases res with ⟨st', p0⟩
            have hp0 : p0 = ⟨MemRegion.dummy, 0, R * A + stepIdx, false, 0⟩ := by
              unfold stepRAMMicro at hs
              simp only [hp, ↓reduceIte] at hs
              split_ifs at hs
              cases hs; rfl
            simp [hp0]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          by_cases hh : st.halted.isSome
          · have hnone : ∀ rv, stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                rv st = none := by
              intro rv; unfold stepRAMMicro; simp [hp, hh]
            simp [hh, hnone]
          · simp only [hh, Bool.false_eq_true, ↓reduceIte]
            by_cases hph : st.phase.val < 5
            · simp only [hph, ↓reduceIte]
              change _ = match stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                  (DcNat (st.pc + st.phase.val)) st with | none => none | some (st', _) => _
              cases hs : stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                  (DcNat (st.pc + st.phase.val)) st with
              | none => rfl
              | some res =>
                rcases res with ⟨st', p0⟩
                have hp0 : p0.isWrite = false := by
                  unfold stepRAMMicro at hs
                  simp only [hp, Bool.false_eq_true, ↓reduceIte, hh, hph, ↓reduceDIte] at hs
                  split_ifs at hs; cases hs; rfl
                simp [hp0]
            · simp only [hph, ↓reduceIte]
              cases hdec : decodeRAMOpcode (st.buf 0) with
              | none =>
                have hnone : ∀ rv, stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                    rv st = none := by
                  intro rv; unfold stepRAMMicro; simp [hp, hh, hph, hdec]
                simp [hnone]
              | some op =>
                dsimp only
                by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
                · have hxyz_t : (st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) = True :=
                    eq_true hxyz
                  simp only [hxyz_t, ↓reduceDIte]
                  cases op <;> dsimp only [DcNat] <;> rfl
                · have hnone : ∀ rv, stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                      rv st = none := by
                    intro rv; unfold stepRAMMicro; simp [hp, hh, hph, hdec, hxyz]
                  have hxyz_f : (st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) = False :=
                    eq_false hxyz
                  simp only [hxyz_f, ↓reduceDIte, hnone]
      rw [hstep_eq]
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      unfold runRAMSteps
      simp only [hch_eq]
      dsimp only [ramSeqNumSteps] at hlt ⊢
      by_cases hp : st.padded
      · rw [if_pos hp, if_pos hp]
        cases stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩) 0 st with
        | none => rfl
        | some res =>
          rcases res with ⟨st', _⟩
          dsimp only
          by_cases hlast : stepIdx + 1 = R * u - R * u / 16 - R * A
          · have hr0 : rem' = 0 := by
              change stepIdx + 1 = ramSeqNumSteps R A u at hlast; omega
            subst hr0
            rw [if_pos hlast]; simp [runRAMSteps]
          · have hgt0 : 0 < rem' := by
              change stepIdx + 1 ≠ ramSeqNumSteps R A u at hlast; omega
            rw [if_neg hlast]
            rw [show R * A + stepIdx + 1 = R * A + (stepIdx + 1) by omega]
            exact ihRem rem' (by omega) (stepIdx + 1) (by omega) hgt0 st' wm om
      · rw [if_neg hp, if_neg hp]
        by_cases hh : st.halted.isSome
        · rw [if_pos hh, if_pos hh]
        · rw [if_neg hh, if_neg hh]
          by_cases hph : st.phase.val < 5
          · rw [if_pos hph, if_pos hph]
            cases stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩)
                (DcNat (st.pc + st.phase.val)) st with
            | none => rfl
            | some res =>
              rcases res with ⟨st', _⟩
              dsimp only
              by_cases hlast : stepIdx + 1 = R * u - R * u / 16 - R * A
              · have hr0 : rem' = 0 := by
                  change stepIdx + 1 = ramSeqNumSteps R A u at hlast; omega
                subst hr0
                rw [if_pos hlast]; simp [runRAMSteps]
              · have hgt0 : 0 < rem' := by
                  change stepIdx + 1 ≠ ramSeqNumSteps R A u at hlast; omega
                rw [if_neg hlast]
                rw [show R * A + stepIdx + 1 = R * A + (stepIdx + 1) by omega]
                exact ihRem rem' (by omega) (stepIdx + 1) (by omega) hgt0 st' wm om
          · rw [if_neg hph, if_neg hph]
            cases hdec : decodeRAMOpcode (st.buf 0) with
            | none => rfl
            | some op =>
              dsimp only
              by_cases hxyz : st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16
              · have hxyz_t : (st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) = True :=
                  eq_true hxyz
                simp only [hxyz_t, ↓reduceDIte]
                have hrun : ∀ rv : ℕ,
                    (match
                      (match stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩) rv st with
                      | none => none
                      | some (st', p0) =>
                        some (st',
                          if p0.reg = MemRegion.work ∧ p0.isWrite = true then
                            Function.update wm p0.addr p0.val else wm,
                          if p0.reg = MemRegion.out ∧ p0.isWrite = true then
                            Function.update om p0.addr p0.val else om)) with
                    | none => none
                    | some (st', workMem', outMem') =>
                      if stepIdx + 1 = R * u - R * u / 16 - R * A then
                        if st'.halted = some true then some outMem' else none
                      else
                        runRAMSeqLoop w R A u Dc ch (stepIdx + 1) st' workMem' outMem') =
                    match stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩) rv st with
                    | none => none
                    | some (st', p0) =>
                      runRAMSteps w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
                        chNat rem' (R * A + stepIdx + 1) st'
                        (if p0.reg = MemRegion.work ∧ p0.isWrite = true then
                          Function.update wm p0.addr p0.val else wm)
                        (if p0.reg = MemRegion.out ∧ p0.isWrite = true then
                          Function.update om p0.addr p0.val else om) := by
                  intro rv
                  cases stepRAMMicro w R A u (R * A + stepIdx) (ch ⟨stepIdx, hlt⟩) rv st with
                  | none => rfl
                  | some res =>
                    rcases res with ⟨st', p0⟩
                    dsimp only
                    by_cases hlast : stepIdx + 1 = R * u - R * u / 16 - R * A
                    · have hr0 : rem' = 0 := by
                        change stepIdx + 1 = ramSeqNumSteps R A u at hlast; omega
                      subst hr0
                      rw [if_pos hlast]; simp [runRAMSteps]
                    · have hgt0 : 0 < rem' := by
                        change stepIdx + 1 ≠ ramSeqNumSteps R A u at hlast; omega
                      rw [if_neg hlast]
                      rw [show R * A + stepIdx + 1 = R * A + (stepIdx + 1) by omega]
                      exact ihRem rem' (by omega) (stepIdx + 1) (by omega) hgt0 st' _ _
                exact hrun _
              · have hxyz_f : (st.buf 1 < 16 ∧ st.buf 2 < 16 ∧ st.buf 3 < 16) = False :=
                  eq_false hxyz
                simp only [hxyz_f, ↓reduceDIte]
  exact aux (ramSeqNumSteps R A u - stepIdx) stepIdx (by omega) (by omega)

/-- Two-branch `P_diag` top-level wrapper: `ch (R * A + 5) = false` accepts immediately with
all-zero `outMem`, while `ch (R * A + 5) = true` runs `branch1` (followed by `rReject` if it
ever falls off without halting). -/
def diagProgWrapper (branch1 : RStmt) : RStmt :=
  rSeqList [rChoice 0, .ifZero 0 rAccept (rSeqList [branch1, rReject])]

lemma diagProgWrapper_safe {branch1 : RStmt} (hb : branch1.SafeRegs) :
    (diagProgWrapper branch1).SafeRegs :=
  ⟨rChoice_safe 0 ⟨by decide, by decide⟩, rAccept_safe, hb, rReject_safe⟩

/-- Evaluation lemma for `rChoice`. -/
lemma evalRStmt_rChoice (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (dst : Fin 16) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem) (hpc : m.pc + 5 < 2 ^ w) :
    evalRStmt w R A u Dc ch (rChoice dst) m r rem =
      if ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false then
        some (.exited { m with
          regs := Function.update m.regs dst (if ch (r + 5) then 1 else 0),
          pc := m.pc + 5 } (r + 6) (rem - 6))
      else none := by
  unfold rChoice evalRStmt
  have hnot : ¬ rem < 6 := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
      ch (r + 3) = false ∧ ch (r + 4) = false
  · rw [if_pos hch, if_pos hch]
    simp [execSingleOp, hp, hh, hpc]
  · rw [if_neg hch, if_neg hch]

/-- Evaluation lemma for `rAccept`. -/
lemma evalRStmt_rAccept (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem) :
    evalRStmt w R A u Dc ch rAccept m r rem =
      if ∀ k < rem, ch (r + k) = false then some (.halted m.outMem) else none := by
  unfold rAccept evalRStmt
  have hnot : ¬ rem < 6 := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hc5 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
      ch (r + 3) = false ∧ ch (r + 4) = false
  · have hc5t : (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false) = True := eq_true hc5
    simp only [hc5t, ↓reduceIte]
    by_cases h5 : ch (r + 5) = false
    · have hex : execSingleOp w R A u Dc .accept 0 0 0 0 (ch (r + 5)) m =
          some ⟨fun _ => 0, 0, true, some true, m.workMem, m.outMem⟩ := by
        simp [execSingleOp, hp, hh, h5]
      rw [hex]
      simp only [↓reduceIte]
      by_cases hall1 : ∀ k < rem - 6, ch (r + 6 + k) = false
      · rw [if_pos hall1]
        by_cases hall2 : ∀ k < rem, ch (r + k) = false
        · rw [if_pos hall2]
        · rw [if_neg hall2]
          exfalso; apply hall2
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; simpa using hc5.1
          · by_cases hk1 : k = 1
            · subst hk1; exact hc5.2.1
            · by_cases hk2 : k = 2
              · subst hk2; exact hc5.2.2.1
              · by_cases hk3 : k = 3
                · subst hk3; exact hc5.2.2.2.1
                · by_cases hk4 : k = 4
                  · subst hk4; exact hc5.2.2.2.2
                  · by_cases hk5 : k = 5
                    · subst hk5; exact h5
                    · have hk6 : 6 ≤ k := by omega
                      simpa [Nat.add_assoc, show 6 + (k - 6) = k by omega] using
                        hall1 (k - 6) (by omega)
      · rw [if_neg hall1]
        by_cases hall2 : ∀ k < rem, ch (r + k) = false
        · rw [if_pos hall2]
          exfalso; apply hall1
          intro k hk
          simpa [Nat.add_assoc] using hall2 (6 + k) (by omega)
        · rw [if_neg hall2]
    · have hex : execSingleOp w R A u Dc .accept 0 0 0 0 (ch (r + 5)) m = none := by
        simp [execSingleOp, hp, hh, h5]
      rw [hex]
      dsimp only
      by_cases hall : ∀ k < rem, ch (r + k) = false
      · exfalso; exact h5 (hall 5 (by omega))
      · rw [if_neg hall]
  · have hc5f : (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false) = False := eq_false hc5
    simp only [hc5f, ↓reduceIte]
    by_cases hall : ∀ k < rem, ch (r + k) = false
    · exfalso; apply hc5
      exact ⟨by simpa using hall 0 (by omega), hall 1 (by omega), hall 2 (by omega),
        hall 3 (by omega), hall 4 (by omega)⟩
    · rw [if_neg hall]

/-- On all-zero `outMem`, `checkJobStreamWith` passes on every processor `i`! -/
lemma checkJobStreamWith_allZero (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 : ℕ) (hu : 0 < u16) :
    checkJobStreamWith qOracle w k (fun _ => false) u16 0 (u16 + 1) = true := by
  unfold checkJobStreamWith
  simp only [Nat.ne_of_lt hu, ↓reduceIte, hu, List.all_eq_true, List.mem_range, Bool.not_false,
    implies_true]

/-- Exact case split for `evalRStmt` on `diagProgWrapper branch1`:
- if `ch ⟨5, _⟩ = false`, succeeds (`some (.halted (fun _ => 0))`) iff `ch = fun _ => false`;
- if `ch ⟨5, _⟩ = true`, succeeds (`some (.halted om)`) iff the prefix `ch 0..4 = 0`,
  `ch 6..11 = 0`, and `evalRStmt ... branch1` halts with `some (.halted om)`. -/
lemma evalRStmt_diagProgWrapper_eq (w R A u : ℕ) (DcNat : ℕ → ℕ)
    (ch : Fin (ramSeqNumSteps R A u) → Bool)
    (branch1 : RStmt) (hsteps : 18 ≤ ramSeqNumSteps R A u)
    (hw_pc : 5 * (diagProgWrapper branch1).instrCount < 2 ^ w) :
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u then ch ⟨r - R * A, hr.2⟩ else false
    evalRStmt w R A u DcNat chNat (diagProgWrapper branch1)
        ⟨fun _ => 0, 0, false, none, fun _ => 0, fun _ => 0⟩
        (R * A) (ramSeqNumSteps R A u) =
      if ch ⟨0, by omega⟩ = false ∧ ch ⟨1, by omega⟩ = false ∧ ch ⟨2, by omega⟩ = false ∧
          ch ⟨3, by omega⟩ = false ∧ ch ⟨4, by omega⟩ = false ∧
          ch ⟨6, by omega⟩ = false ∧ ch ⟨7, by omega⟩ = false ∧ ch ⟨8, by omega⟩ = false ∧
          ch ⟨9, by omega⟩ = false ∧ ch ⟨10, by omega⟩ = false ∧ ch ⟨11, by omega⟩ = false then
        if ch ⟨5, by omega⟩ = false then
          if ∀ j : Fin (ramSeqNumSteps R A u), ch j = false then some (.halted (fun _ => 0))
          else none
        else
          match evalRStmt w R A u DcNat chNat branch1
              ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
              (R * A + 12) (ramSeqNumSteps R A u - 12) with
          | some (.halted om) => some (.halted om)
          | _ => none
      else none := by
  intro chNat
  have hch_idx : ∀ k (hk : k < ramSeqNumSteps R A u), chNat (R * A + k) = ch ⟨k, hk⟩ := by
    intro k hk; simp [chNat, hk]
  have hpc5 : (0 : ℕ) + 5 < 2 ^ w := by
    have : 5 ≤ 5 * (diagProgWrapper branch1).instrCount := by
      simp [diagProgWrapper, rSeqList, RStmt.instrCount]; omega
    omega
  have hend_lt : 5 + 5 + 5 * (rSeqList [branch1, rReject]).instrCount + 5 +
      5 * rAccept.instrCount < 2 ^ w := by
    simp only [diagProgWrapper, rSeqList, rChoice, rAccept, rReject, RStmt.instrCount] at hw_pc ⊢
    omega
  unfold diagProgWrapper rSeqList
  rw [evalRStmt_seq]
  rw [evalRStmt_rChoice w R A u DcNat chNat 0
    ⟨fun _ => 0, 0, false, none, fun _ => 0, fun _ => 0⟩ (R * A) (ramSeqNumSteps R A u)
    rfl rfl (by omega) hpc5]
  have hch0 : chNat (R * A) = ch ⟨0, by omega⟩ := by simpa using hch_idx 0 (by omega)
  rw [hch0, hch_idx 1 (by omega), hch_idx 2 (by omega), hch_idx 3 (by omega),
    hch_idx 4 (by omega), hch_idx 5 (by omega)]
  by_cases h04 : ch ⟨0, by omega⟩ = false ∧ ch ⟨1, by omega⟩ = false ∧ ch ⟨2, by omega⟩ = false ∧
      ch ⟨3, by omega⟩ = false ∧ ch ⟨4, by omega⟩ = false
  · rw [if_pos h04]
    dsimp only [rSeqList]
    conv_lhs => unfold evalRStmt
    dsimp only
    have hbad : ¬ (ramSeqNumSteps R A u - 6 < 6 ∨ false = true ∨
        (none : Option Bool).isSome = true ∨
        ¬ (0 + 5 + 5 + 5 * (branch1.seq rReject).instrCount + 5 +
          5 * rAccept.instrCount < 2 ^ w)) := by
      simp only [show ¬ (ramSeqNumSteps R A u - 6 < 6) by omega, false_or, Option.isSome_none,
        Bool.false_eq_true, not_not]
      exact hend_lt
    rw [if_neg hbad]
    have h6_11 : chNat (R * A + 6) = ch ⟨6, by omega⟩ ∧
        chNat (R * A + 6 + 1) = ch ⟨7, by omega⟩ ∧
        chNat (R * A + 6 + 2) = ch ⟨8, by omega⟩ ∧
        chNat (R * A + 6 + 3) = ch ⟨9, by omega⟩ ∧
        chNat (R * A + 6 + 4) = ch ⟨10, by omega⟩ ∧
        chNat (R * A + 6 + 5) = ch ⟨11, by omega⟩ := by
      refine ⟨hch_idx 6 (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using hch_idx 7 (by omega)
      · simpa [Nat.add_assoc] using hch_idx 8 (by omega)
      · simpa [Nat.add_assoc] using hch_idx 9 (by omega)
      · simpa [Nat.add_assoc] using hch_idx 10 (by omega)
      · simpa [Nat.add_assoc] using hch_idx 11 (by omega)
    rw [h6_11.1, h6_11.2.1, h6_11.2.2.1, h6_11.2.2.2.1, h6_11.2.2.2.2.1, h6_11.2.2.2.2.2]
    by_cases h611 : ch ⟨6, by omega⟩ = false ∧ ch ⟨7, by omega⟩ = false ∧
        ch ⟨8, by omega⟩ = false ∧ ch ⟨9, by omega⟩ = false ∧ ch ⟨10, by omega⟩ = false ∧
        ch ⟨11, by omega⟩ = false
    · conv_lhs => rw [if_pos h611]
      conv_rhs =>
        rw [if_pos ⟨h04.1, h04.2.1, h04.2.2.1, h04.2.2.2.1, h04.2.2.2.2,
          h611.1, h611.2.1, h611.2.2.1, h611.2.2.2.1, h611.2.2.2.2.1, h611.2.2.2.2.2⟩]
      by_cases h5 : ch ⟨5, by omega⟩ = false
      · simp only [h5, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        rw [evalRStmt_rAccept w R A u DcNat chNat _ _ _ rfl rfl (by omega)]
        by_cases hrem : ∀ k < ramSeqNumSteps R A u - 6 - 6, chNat (R * A + 6 + 6 + k) = false
        · rw [if_pos hrem]
          by_cases hall : ∀ j : Fin (ramSeqNumSteps R A u), ch j = false
          · rw [if_pos hall]
          · exfalso; apply hall; intro j
            by_cases hj12 : j.val < 12
            · have hj_fin : ∀ (j' : Fin (ramSeqNumSteps R A u)) (n : ℕ)
                  (hn : n < ramSeqNumSteps R A u), j'.val = n → ch ⟨n, hn⟩ = false →
                  ch j' = false := fun j' n hn heq hc => by
                rwa [show j' = ⟨n, hn⟩ from Fin.ext heq]
              interval_cases hjv : j.val
              · exact hj_fin j 0 (by omega) (by omega) h04.1
              · exact hj_fin j 1 (by omega) (by omega) h04.2.1
              · exact hj_fin j 2 (by omega) (by omega) h04.2.2.1
              · exact hj_fin j 3 (by omega) (by omega) h04.2.2.2.1
              · exact hj_fin j 4 (by omega) (by omega) h04.2.2.2.2
              · exact hj_fin j 5 (by omega) (by omega) h5
              · exact hj_fin j 6 (by omega) (by omega) h611.1
              · exact hj_fin j 7 (by omega) (by omega) h611.2.1
              · exact hj_fin j 8 (by omega) (by omega) h611.2.2.1
              · exact hj_fin j 9 (by omega) (by omega) h611.2.2.2.1
              · exact hj_fin j 10 (by omega) (by omega) h611.2.2.2.2.1
              · exact hj_fin j 11 (by omega) (by omega) h611.2.2.2.2.2
            · have hlt : j.val - 12 < ramSeqNumSteps R A u - 12 := by omega
              have hrem' := hrem (j.val - 12) (by omega)
              rw [show R * A + 6 + 6 + (j.val - 12) = R * A + j.val by omega,
                hch_idx j.val j.isLt] at hrem'
              simpa using hrem'
        · rw [if_neg hrem]
          by_cases hall : ∀ j : Fin (ramSeqNumSteps R A u), ch j = false
          · exfalso; apply hrem; intro k hk
            rw [show R * A + 6 + 6 + k = R * A + (12 + k) by omega,
              hch_idx (12 + k) (by omega)]
            exact hall ⟨12 + k, by omega⟩
          · rw [if_neg hall]
      · have ht : ch ⟨5, by omega⟩ = true := Bool.eq_true_of_not_eq_false h5
        simp only [ht, Bool.true_eq_false, ↓reduceIte, Function.update_self, Nat.one_ne_zero,
          Nat.add_assoc]
        have h12_6 : ramSeqNumSteps R A u - 6 - 6 = ramSeqNumSteps R A u - 12 := by omega
        have hpc10 : 5 + 5 = 10 := rfl
        rw [h12_6, hpc10]
        change (match evalRStmt w R A u DcNat chNat (RStmt.seq branch1 rReject) _ _ _ with
            | none => none
            | some (ROutcome.halted om) => some (ROutcome.halted om)
            | some (ROutcome.exited m' r' rem') => _) = _
        rw [evalRStmt_seq]
        cases evalRStmt w R A u DcNat chNat branch1
            ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
            (R * A + 12) (ramSeqNumSteps R A u - 12) with
        | none => dsimp only
        | some outB =>
          cases outB with
          | halted om => dsimp only
          | exited m' r' rem' =>
            dsimp only
            unfold rReject evalRStmt
            split_ifs <;> simp [execSingleOp]
    · rw [if_neg h611]
      by_cases h1 : ch ⟨0, by omega⟩ = false ∧ ch ⟨1, by omega⟩ = false ∧
          ch ⟨2, by omega⟩ = false ∧ ch ⟨3, by omega⟩ = false ∧ ch ⟨4, by omega⟩ = false ∧
          ch ⟨6, by omega⟩ = false ∧ ch ⟨7, by omega⟩ = false ∧ ch ⟨8, by omega⟩ = false ∧
          ch ⟨9, by omega⟩ = false ∧ ch ⟨10, by omega⟩ = false ∧ ch ⟨11, by omega⟩ = false
      · exact absurd h1.2.2.2.2.2 h611
      · rw [if_neg h1]
  · rw [if_neg h04]
    by_cases h1 : ch ⟨0, by omega⟩ = false ∧ ch ⟨1, by omega⟩ = false ∧
        ch ⟨2, by omega⟩ = false ∧ ch ⟨3, by omega⟩ = false ∧ ch ⟨4, by omega⟩ = false ∧
        ch ⟨6, by omega⟩ = false ∧ ch ⟨7, by omega⟩ = false ∧ ch ⟨8, by omega⟩ = false ∧
        ch ⟨9, by omega⟩ = false ∧ ch ⟨10, by omega⟩ = false ∧ ch ⟨11, by omega⟩ = false
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩ h04
    · rw [if_neg h1]

/-- Splitting the `runRAMSeq` sum of `diagProgWrapper branch1` into `1 + Z_comp`:
the unique `ch = fun _ => false` trace contributes `1` (`rAccept` on `ch 5 = false`), while
`Z_comp` is the exact sum over `ch` with `ch 5 = true` running `branch1`. -/
theorem sum_runRAMSeq_diagProgWrapper_eq_one_add
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (_M w R A u k : ℕ) (Dc : Fin (R * A) → ℕ)
    (branch1 : RStmt) (hb_safe : branch1.SafeRegs)
    (hsteps : 18 ≤ ramSeqNumSteps R A u)
    (hu16 : 0 < u / 16)
    (hprog : ProgramLoaded R A 0 (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
      (compileRStmt 0 (diagProgWrapper branch1)))
    (hw_pc : 5 * (diagProgWrapper branch1).instrCount < 2 ^ w) :
    (∑ ch : Fin (ramSeqNumSteps R A u) → Bool,
      match runRAMSeq w R A u Dc ch with
      | none => 0
      | some outMem =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0) =
    1 + ∑ ch : { ch : Fin (ramSeqNumSteps R A u) → Bool // ch ⟨5, by omega⟩ = true },
      if ch.1 ⟨0, by omega⟩ = false ∧ ch.1 ⟨1, by omega⟩ = false ∧
          ch.1 ⟨2, by omega⟩ = false ∧ ch.1 ⟨3, by omega⟩ = false ∧
          ch.1 ⟨4, by omega⟩ = false ∧ ch.1 ⟨6, by omega⟩ = false ∧
          ch.1 ⟨7, by omega⟩ = false ∧ ch.1 ⟨8, by omega⟩ = false ∧
          ch.1 ⟨9, by omega⟩ = false ∧ ch.1 ⟨10, by omega⟩ = false ∧
          ch.1 ⟨11, by omega⟩ = false then
        match evalRStmt w R A u
            (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
            (fun r => if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u
              then ch.1 ⟨r - R * A, hr.2⟩ else false)
            branch1
            ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
            (R * A + 12) (ramSeqNumSteps R A u - 12) with
        | some (.halted outMem) =>
          ∏ i : Fin R,
            if checkJobStreamWith qOracle w k
                (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
                (u / 16) 0 (u / 16 + 1)
            then (1 : ZMod 2) else 0
        | _ => 0
      else 0 := by
  let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
  let evalTerm : (Fin (ramSeqNumSteps R A u) → Bool) → ZMod 2 := fun ch =>
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u then ch ⟨r - R * A, hr.2⟩ else false
    match evalRStmt w R A u DcNat chNat (diagProgWrapper branch1)
        ⟨fun _ => 0, 0, false, none, fun _ => 0, fun _ => 0⟩
        (R * A) (ramSeqNumSteps R A u) with
    | some (.halted outMem) =>
      ∏ i : Fin R,
        if checkJobStreamWith qOracle w k
            (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
            (u / 16) 0 (u / 16 + 1)
        then (1 : ZMod 2) else 0
    | _ => 0
  have hmatch : ∀ ch : Fin (ramSeqNumSteps R A u) → Bool,
      (match runRAMSeq w R A u Dc ch with
      | none => 0
      | some outMem =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0) = evalTerm ch := by
    intro ch
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u then ch ⟨r - R * A, hr.2⟩ else false
    have hrun := runRAMSeqLoop_eq_runRAMSteps w R A u Dc ch (by omega) 0 (by omega)
      ramInitState (fun _ => 0) (fun _ => 0)
    unfold runRAMSeq
    rw [hrun]
    simp only [Nat.add_zero, Nat.sub_zero]
    have hcomp := runRAMSteps_compileRStmt w R A u DcNat chNat (ramSeqNumSteps R A u)
      (diagProgWrapper branch1) ⟨fun _ => 0, 0, false, none, fun _ => 0, fun _ => 0⟩ (R * A) []
      (diagProgWrapper_safe hb_safe) rfl rfl rfl (by simpa using hprog) (by simpa using hw_pc)
    have hram : ramInitState = ⟨fun _ => 0, 0, 0, fun _ => 0, false, none⟩ := rfl
    rw [← hram] at hcomp
    rw [hcomp, evalRStmt_diagProgWrapper_eq w R A u DcNat ch branch1 hsteps hw_pc]
    dsimp only [evalTerm]
    rw [evalRStmt_diagProgWrapper_eq w R A u DcNat ch branch1 hsteps hw_pc]
    split_ifs <;> try rfl
    cases evalRStmt w R A u DcNat chNat branch1
        ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
        (R * A + 12) (ramSeqNumSteps R A u - 12) with
    | none => rfl
    | some outB => cases outB <;> rfl
  rw [Finset.sum_congr rfl fun ch _ => hmatch ch]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun ch : Fin (ramSeqNumSteps R A u) → Bool =>
    ch ⟨5, by omega⟩ = false)]
  have hfalse : (∑ ch : { ch : Fin (ramSeqNumSteps R A u) → Bool // ch ⟨5, by omega⟩ = false },
      evalTerm ch.1) = 1 := by
    rw [Finset.sum_eq_single ⟨fun _ => false, rfl⟩]
    · dsimp only [evalTerm]
      rw [evalRStmt_diagProgWrapper_eq w R A u DcNat (fun _ => false) branch1 hsteps hw_pc]
      rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        if_pos rfl, if_pos (fun _ => rfl)]
      dsimp only
      refine Finset.prod_eq_one fun i _ => ?_
      have hzero : (fun j => if j < u / 16 then decide ((fun _ : ℕ => 0) (i.val + R * j) % 2 = 1)
          else false) = fun _ => false := by funext j; split_ifs <;> rfl
      rw [hzero, checkJobStreamWith_allZero qOracle w k (u / 16) hu16]
      rfl
    · intro ⟨ch, hc5⟩ _ hne
      have hex : ¬ (∀ j : Fin (ramSeqNumSteps R A u), ch j = false) := by
        intro hall; apply hne; ext j; exact hall j
      dsimp only [evalTerm]
      rw [evalRStmt_diagProgWrapper_eq w R A u DcNat ch branch1 hsteps hw_pc]
      simp [hc5, hex]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hfalse]
  congr 1
  let eTrue : { ch : Fin (ramSeqNumSteps R A u) → Bool // ¬ (ch ⟨5, by omega⟩ = false) } ≃
      { ch : Fin (ramSeqNumSteps R A u) → Bool // ch ⟨5, by omega⟩ = true } :=
    Equiv.subtypeEquivRight (fun ch => by simp [Bool.not_eq_false])
  refine Fintype.sum_equiv eTrue _ _ fun ch => ?_
  dsimp only [evalTerm]
  rw [show (eTrue ch).1 = ch.1 from rfl]
  rw [evalRStmt_diagProgWrapper_eq w R A u DcNat ch.1 branch1 hsteps hw_pc]
  by_cases hpre : ch.1 ⟨0, by omega⟩ = false ∧ ch.1 ⟨1, by omega⟩ = false ∧
      ch.1 ⟨2, by omega⟩ = false ∧ ch.1 ⟨3, by omega⟩ = false ∧
      ch.1 ⟨4, by omega⟩ = false ∧ ch.1 ⟨6, by omega⟩ = false ∧
      ch.1 ⟨7, by omega⟩ = false ∧ ch.1 ⟨8, by omega⟩ = false ∧
      ch.1 ⟨9, by omega⟩ = false ∧ ch.1 ⟨10, by omega⟩ = false ∧
      ch.1 ⟨11, by omega⟩ = false
  · rw [if_pos hpre, if_pos hpre, if_neg ch.2]
    cases evalRStmt w R A u DcNat
        (fun r => if hr : R * A ≤ r ∧ r - R * A < ramSeqNumSteps R A u
          then ch.1 ⟨r - R * A, hr.2⟩ else false)
        branch1 ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
        (R * A + 12) (ramSeqNumSteps R A u - 12) with
    | none => rfl
    | some outB => cases outB <;> rfl
  · rw [if_neg hpre, if_neg hpre]

/-! ### Part 3A: Compositional `evalRStmt` Algebra & Arithmetic/Output Subroutines -/

/-- Uniform single-step evaluation for all non-control, non-halting, non-choice `RAMOpcode`s. -/
lemma evalRStmt_nonctrl (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    {op : RAMOpcode} (hop : op ≠ .accept ∧ op ≠ .reject ∧ op ≠ .jz ∧ op ≠ .choice)
    (x y z : Fin 16) (imm : ℕ) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem)
    (hch : ∀ k < 6, ch (r + k) = false) :
    evalRStmt w R A u Dc ch (.single op x y z imm) m r rem =
      match execSingleOp w R A u Dc op x y z imm false m with
      | none => none
      | some m' => some (.exited m' (r + 6) (rem - 6)) := by
  unfold evalRStmt
  have hnot : ¬ rem < 6 := by omega
  have hc5 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
      ch (r + 3) = false ∧ ch (r + 4) = false :=
    ⟨by simpa using hch 0 (by omega), hch 1 (by omega), hch 2 (by omega),
      hch 3 (by omega), hch 4 (by omega)⟩
  have hc5' : ch (r + 5) = false := hch 5 (by omega)
  simp only [hnot, ↓reduceIte, hc5, hc5']
  cases hex : execSingleOp w R A u Dc op x y z imm false m with
  | none => rfl
  | some m' =>
    have hm' : m'.padded = false := by
      unfold execSingleOp at hex
      simp only [hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte] at hex
      cases op with
      | accept => exact absurd rfl hop.1
      | reject => exact absurd rfl hop.2.1
      | jz => exact absurd rfl hop.2.2.1
      | choice => exact absurd rfl hop.2.2.2
      | loadImm | copy | add | sub | band | bxor | shl | shr | ult | loadDescr | loadWork |
          storeWork | storeOut =>
        simp only at hex
        split_ifs at hex <;> cases hex <;> rfl
    simp [hm']

private lemma evalRStmt_rReject_none (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (m : SeqMachine) (r rem : ℕ) :
    evalRStmt w R A u Dc ch rReject m r rem = none := by
  unfold rReject evalRStmt
  by_cases h6 : rem < 6
  · rw [if_pos h6]
  · rw [if_neg h6]
    by_cases hc : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false
    · rw [if_pos hc]; simp [execSingleOp]
    · rw [if_neg hc]

/-- If `m.regs rx = 0`, `rAssertZero rx` succeeds in `6` zero-choice steps leaving `m` at
`m.pc + 5 * (rAssertZero rx).instrCount`. -/
lemma evalRStmt_rAssertZero (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (rx : Fin 16) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem)
    (hpc : m.pc + 5 * (rAssertZero rx).instrCount < 2 ^ w)
    (hch : ∀ k < 6, ch (r + k) = false) :
    evalRStmt w R A u Dc ch (rAssertZero rx) m r rem =
      if m.regs rx = 0 then
        some (.exited { m with pc := m.pc + 5 * (rAssertZero rx).instrCount } (r + 6) (rem - 6))
      else none := by
  conv_lhs => unfold rAssertZero
  rw [evalRStmt]
  have hnot : ¬ rem < 6 := by omega
  have hpc' : m.pc + 5 + 5 * rReject.instrCount + 5 + 5 * RStmt.nop.instrCount =
      m.pc + 5 * (rAssertZero rx).instrCount := by
    simp [rAssertZero, rReject, RStmt.instrCount]
  have hlt : m.pc + 5 + 5 * rReject.instrCount + 5 + 5 * RStmt.nop.instrCount < 2 ^ w :=
    hpc' ▸ hpc
  have hc6 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
      ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false :=
    ⟨by simpa using hch 0 (by omega), hch 1 (by omega), hch 2 (by omega),
      hch 3 (by omega), hch 4 (by omega), hch 5 (by omega)⟩
  have hbad : ¬ (rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
      ¬ (m.pc + 5 + 5 * rReject.instrCount + 5 + 5 * RStmt.nop.instrCount < 2 ^ w)) := by
    simp [hnot, hp, hh, hlt]
  rw [if_neg hbad, if_pos hc6]
  by_cases hrx : m.regs rx = 0
  · rw [if_pos hrx, if_pos hrx]
    rw [evalRStmt]
    simp [rAssertZero, rReject, RStmt.instrCount]
  · rw [if_neg hrx, if_neg hrx, evalRStmt_rReject_none]

/-- If `m.regs rx ≠ 0`, `rAssertNonZero rx` succeeds in `12` zero-choice steps leaving `m` at
`m.pc + 5 * (rAssertNonZero rx).instrCount`. -/
lemma evalRStmt_rAssertNonZero (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (rx : Fin 16) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hrem : 12 ≤ rem)
    (hpc : m.pc + 5 * (rAssertNonZero rx).instrCount < 2 ^ w)
    (hch : ∀ k < 12, ch (r + k) = false) :
    evalRStmt w R A u Dc ch (rAssertNonZero rx) m r rem =
      if m.regs rx ≠ 0 then
        some (.exited { m with pc := m.pc + 5 * (rAssertNonZero rx).instrCount }
          (r + 12) (rem - 12))
      else none := by
  conv_lhs => unfold rAssertNonZero
  rw [evalRStmt]
  have hnot : ¬ rem < 6 := by omega
  have hpc' : m.pc + 5 + 5 * RStmt.nop.instrCount + 5 + 5 * rReject.instrCount =
      m.pc + 5 * (rAssertNonZero rx).instrCount := by
    simp [rAssertNonZero, rReject, RStmt.instrCount]
  have hlt : m.pc + 5 + 5 * RStmt.nop.instrCount + 5 + 5 * rReject.instrCount < 2 ^ w :=
    hpc' ▸ hpc
  have hc6 : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
      ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false :=
    ⟨by simpa using hch 0 (by omega), hch 1 (by omega), hch 2 (by omega),
      hch 3 (by omega), hch 4 (by omega), hch 5 (by omega)⟩
  have hbad : ¬ (rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
      ¬ (m.pc + 5 + 5 * RStmt.nop.instrCount + 5 + 5 * rReject.instrCount < 2 ^ w)) := by
    simp [hnot, hp, hh, hlt]
  rw [if_neg hbad, if_pos hc6]
  by_cases hrx : m.regs rx = 0
  · rw [if_pos hrx, if_neg (by simp [hrx]), evalRStmt_rReject_none]
  · rw [if_neg hrx, if_pos hrx]
    rw [evalRStmt]
    have hc6' : ch (r + 6) = false ∧ ch (r + 6 + 1) = false ∧ ch (r + 6 + 2) = false ∧
        ch (r + 6 + 3) = false ∧ ch (r + 6 + 4) = false ∧ ch (r + 6 + 5) = false :=
      ⟨hch 6 (by omega), by simpa [Nat.add_assoc] using hch 7 (by omega),
        by simpa [Nat.add_assoc] using hch 8 (by omega),
        by simpa [Nat.add_assoc] using hch 9 (by omega),
        by simpa [Nat.add_assoc] using hch 10 (by omega),
        by simpa [Nat.add_assoc] using hch 11 (by omega)⟩
    have hnot2 : ¬ rem - 6 < 6 := by omega
    dsimp only
    have hbad1 : ¬ (rem - 6 < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
        m.regs rZeroReg ≠ 0) := by
      simp [hnot2, hp, hh, hz]
    rw [if_neg hbad1, if_pos hc6']
    rw [hpc', show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]

/-- Write bit `rBit` to `outMem[rOutBase + rOutJ]` (`rOutBase` holds `i + R * 0` or current
processor offset, `rOutJ` holds bit cursor in `0 .. u / 16 - 1`), then increment `rOutJ`.
If `rOutJ = u / 16` after increment? Greedy packing checks room BEFORE writing each job. -/
def rOutWriteBit (rOutI rOutJ rBit rAddr _rTmp rOne _rR : Fin 16) : RStmt :=
  rSeqList
    [ -- rAddr := rR * rOutJ (caller keeps rProcBase = i, or computes rAddr = rOutI + R * rOutJ)
      -- Even simpler: keep rOutOff = i + R * j directly!
      rAdd rAddr rOutI rOutJ,
      rStoreOut rBit rAddr,
      rAdd rOutJ rOutJ rOne ]

lemma rOutWriteBit_safe {rOutI rOutJ rBit rAddr _rTmp rOne _rR : Fin 16}
    (h1 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h2 : rBit ≠ rZeroReg ∧ rBit ≠ rTmpReg)
    (h3 : rOutJ ≠ rZeroReg ∧ rOutJ ≠ rTmpReg) :
    (rOutWriteBit rOutI rOutJ rBit rAddr _rTmp rOne _rR).SafeRegs := by
  apply rSeqList_safe
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact rAdd_safe rAddr rOutI rOutJ h1
  · exact rStoreOut_safe rBit rAddr h2
  · exact rAdd_safe rOutJ rOutJ rOne h3


/-! ### Part 3C: Greedy `(u / 16)`-Bit Job Block Packing & `checkJobStreamWith` Soundness -/

/-- Big-endian bit list of length `w` encoding natural number `val`. -/
def bigEndianBits (w val : ℕ) : List Bool :=
  (List.range w).map (fun i => val.testBit (w - 1 - i))

lemma bigEndianBits_length (w val : ℕ) : (bigEndianBits w val).length = w := by
  simp [bigEndianBits]

/-- Full serialized job `[true] ++ bigEndianBits w jb.length ++ jb` for `checkJobStreamWith`. -/
def serializeJob (w : ℕ) (jb : List Bool) : List Bool :=
  [true] ++ bigEndianBits w jb.length ++ jb

lemma serializeJob_length (w : ℕ) (jb : List Bool) :
    (serializeJob w jb).length = 1 + w + jb.length := by
  simp [serializeJob, bigEndianBits_length]; omega

/-- Single-block `checkJobStreamWith` correctness: if `outBits` from `pos` onward holds
`serializeJob w jb` followed by `rest` (padded with zeros after `totBits`), and `jb.length ≤ k`,
`jb.length < 2 ^ w`, `pos + 1 + w + jb.length ≤ totBits`, `1 ≤ remFuel`, then
`checkJobStreamWith` consumes `serializeJob w jb`, tests `qOracle k (pad jb)`, and recurses to
`pos + 1 + w + jb.length`. -/
lemma checkJobStreamWith_serializeJob
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k totBits pos remFuel : ℕ) (jb : List Bool) (outBits : ℕ → Bool)
    (hjb_k : jb.length ≤ k) (hjb_w : jb.length < 2 ^ w)
    (hfit : pos + 1 + w + jb.length ≤ totBits)
    (h0 : outBits pos = true)
    (h1 : ∀ i < w, outBits (pos + 1 + i) = jb.length.testBit (w - 1 - i))
    (h2 : ∀ i (hi : i < jb.length), outBits (pos + 1 + w + i) = jb[i]) :
    checkJobStreamWith qOracle w k outBits totBits pos (remFuel + 1) =
      (qOracle k (fun j => if hj : j.val < jb.length then jb[j.val] else false) &&
        checkJobStreamWith qOracle w k outBits totBits (pos + 1 + w + jb.length) remFuel) := by
  conv_lhs => unfold checkJobStreamWith
  have hne : pos ≠ totBits := by omega
  have hlt : pos < totBits := by omega
  have h1w : pos + 1 + w ≤ totBits := by omega
  simp only [hne, ↓reduceIte, hlt, h0, Bool.true_eq_false, h1w]
  have hlen_eq : readBigEndian w outBits (pos + 1) = jb.length :=
    readBigEndian_encode hjb_w outBits (pos + 1) h1
  rw [hlen_eq]
  simp only [hjb_k, hfit, and_self, ↓reduceIte]
  congr 1
  · congr 1
    funext j
    by_cases hj : j.val < jb.length
    · rw [dif_pos hj, if_pos hj]
      exact h2 j.val hj
    · rw [dif_neg hj, if_neg hj]

/-- Greedy packing of serialized jobs into `u16`-bit blocks: returns `(numBlocksUsed, outMap)`
where `outMap proc bit` gives the output bit in `(proc, bit)`. -/
def packJobsStep (w u16 : ℕ) (state : ℕ × ℕ × (ℕ → ℕ → Bool)) (jb : List Bool) :
    ℕ × ℕ × (ℕ → ℕ → Bool) :=
  let (proc, curPos, mem) := state
  let sjb := serializeJob w jb
  let len := sjb.length
  let (proc', pos') := if curPos + len ≤ u16 then (proc, curPos) else (proc + 1, 0)
  let mem' : ℕ → ℕ → Bool := fun p b =>
    if p = proc' ∧ pos' ≤ b ∧ b < pos' + len then
      sjb.getD (b - pos') false
    else mem p b
  (proc', pos' + len, mem')

/-- Pack a list of jobs greedily starting from `(0, 0, allFalse)`. -/
def packJobs (w u16 : ℕ) (jobs : List (List Bool)) : ℕ × ℕ × (ℕ → ℕ → Bool) :=
  jobs.foldl (packJobsStep w u16) (0, 0, fun _ _ => false)

/-- Capacity bound: if every serialized job has length `≤ u16 / 2` (so each full block uses at
least `u16 - u16 / 2` bits) and total length `< R * (u16 - u16 / 2)` (with `0 < R`), then
`packJobs` uses strictly fewer than `R` blocks (`(packJobs w u16 jobs).1 < R`). -/
lemma packJobs_proc_lt (w u16 R : ℕ) (hR : 0 < R) (jobs : List (List Bool))
    (hjb : ∀ jb ∈ jobs, 1 + w + jb.length ≤ u16 / 2)
    (htot : (jobs.map (fun jb => 1 + w + jb.length)).sum + u16 / 2 < R * (u16 - u16 / 2) ∨
      jobs = []) :
    (packJobs w u16 jobs).1 < R := by
  have inv : ∀ (js : List (List Bool)) (st : ℕ × ℕ × (ℕ → ℕ → Bool)),
      (∀ jb ∈ js, 1 + w + jb.length ≤ u16 / 2) →
      st.1 * (u16 - u16 / 2) + st.2.1 ≤
        st.1 * (u16 - u16 / 2) + st.2.1 →
      (js.foldl (packJobsStep w u16) st).1 * (u16 - u16 / 2) +
        (js.foldl (packJobsStep w u16) st).2.1 ≤
          st.1 * (u16 - u16 / 2) + st.2.1 +
          (js.map (fun jb => 1 + w + jb.length)).sum +
          (if js = [] then 0 else u16 / 2) := by
    intro js
    induction js with
    | nil =>
      intro st _ _
      simp
    | cons j rest ih =>
      intro st hjs _
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hj := hjs j (by simp)
      have hrest : ∀ jb ∈ rest, 1 + w + jb.length ≤ u16 / 2 := fun jb hb => hjs jb (by simp [hb])
      rcases st with ⟨p, c, mem⟩
      have ih' := ih (packJobsStep w u16 (p, c, mem) j) hrest le_rfl
      simp only [packJobsStep, serializeJob_length] at ih' ⊢
      by_cases hfit : c + (1 + w + j.length) ≤ u16
      · simp only [hfit, ↓reduceIte] at ih' ⊢
        split_ifs at ih' with hne
        · simp only [List.cons_ne_nil, ↓reduceIte]; omega
        · simp only [List.cons_ne_nil, ↓reduceIte]; omega
      · simp only [hfit, ↓reduceIte] at ih' ⊢
        have hc_ge : u16 - u16 / 2 ≤ c := by omega
        split_ifs at ih' with hne
        · simp only [List.cons_ne_nil, ↓reduceIte]
          have : (p + 1) * (u16 - u16 / 2) = p * (u16 - u16 / 2) + (u16 - u16 / 2) := by ring
          omega
        · simp only [List.cons_ne_nil, ↓reduceIte]
          have : (p + 1) * (u16 - u16 / 2) = p * (u16 - u16 / 2) + (u16 - u16 / 2) := by ring
          omega
  rcases htot with hsum | rfl
  · have h := inv jobs (0, 0, fun _ _ => false) hjb le_rfl
    change (packJobs w u16 jobs).1 * (u16 - u16 / 2) + (packJobs w u16 jobs).2.1 ≤ _ at h
    by_cases he : jobs = []
    · subst he; simp [packJobs, hR]
    · simp only [he, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at h
      have hlt : (packJobs w u16 jobs).1 * (u16 - u16 / 2) < R * (u16 - u16 / 2) := by omega
      exact (Nat.mul_lt_mul_right (by
        obtain ⟨j0, js0, rfl⟩ : ∃ j0 js0, jobs = j0 :: js0 := by
          cases jobs with | nil => exact absurd rfl he | cons a l => exact ⟨a, l, rfl⟩
        have hj0 := hjb j0 (by simp)
        omega)).mp hlt
  · simp [packJobs, hR]

/-- If `outBits` is all-`false` on `[pos, totBits)`, `checkJobStreamWith` returns `true` for any
`remFuel ≥ 1` and `pos ≤ totBits`. -/
lemma checkJobStreamWith_tail_zero (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k totBits pos remFuel : ℕ) (outBits : ℕ → Bool)
    (hpos : pos ≤ totBits) (hfuel : 1 ≤ remFuel)
    (hzero : ∀ b, pos ≤ b → b < totBits → outBits b = false) :
    checkJobStreamWith qOracle w k outBits totBits pos remFuel = true := by
  obtain ⟨r', rfl⟩ : ∃ r', remFuel = r' + 1 := ⟨remFuel - 1, by omega⟩
  unfold checkJobStreamWith
  by_cases heq : pos = totBits
  · simp [heq]
  · have hlt : pos < totBits := by omega
    have h0 : outBits pos = false := hzero pos le_rfl hlt
    simp only [heq, ↓reduceIte, hlt, h0, List.all_eq_true, List.mem_range]
    intro d hd
    have hzd := hzero (pos + d) (by omega) (by omega)
    simp [hzd]

/-- Fuel independence for `checkJobStreamWith` whenever `totBits - pos + 1 ≤ f₁, f₂`. -/
lemma checkJobStreamWith_fuel_indep (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k totBits : ℕ) (outBits : ℕ → Bool) :
    ∀ d : ℕ, ∀ pos f₁ f₂ : ℕ, pos + d = totBits → d + 1 ≤ f₁ → d + 1 ≤ f₂ →
      checkJobStreamWith qOracle w k outBits totBits pos f₁ =
        checkJobStreamWith qOracle w k outBits totBits pos f₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro pos f₁ f₂ hsum hf1 hf2
    obtain ⟨r₁, rfl⟩ : ∃ r₁, f₁ = r₁ + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨r₂, rfl⟩ : ∃ r₂, f₂ = r₂ + 1 := ⟨f₂ - 1, by omega⟩
    unfold checkJobStreamWith
    by_cases heq : pos = totBits
    · simp [heq]
    · have hlt : pos < totBits := by omega
      simp only [heq, ↓reduceIte, hlt]
      by_cases h0 : outBits pos = false
      · simp [h0]
      · simp only [h0]
        by_cases h1w : pos + 1 + w ≤ totBits
        · simp only [h1w, ↓reduceIte]
          set len := readBigEndian w outBits (pos + 1)
          by_cases hlen : len ≤ k ∧ pos + 1 + w + len ≤ totBits
          · rw [if_pos hlen, if_pos hlen]
            have hd' : d - (1 + w + len) < d := by omega
            rw [ih (d - (1 + w + len)) hd' (pos + 1 + w + len) r₁ r₂
              (by omega) (by omega) (by omega)]
          · simp [hlen]
        · simp [h1w]

/-- Exact fuel sufficiency: if `outBits` holds `serializeJob w jb` at `pos` and `pos ≤ totBits`,
`checkJobStreamWith` on sufficient fuel decomposes block-by-block. -/
lemma checkJobStreamWith_serializeJob_fuel
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k totBits pos remFuel : ℕ) (jb : List Bool) (outBits : ℕ → Bool)
    (hjb_k : jb.length ≤ k) (hjb_w : jb.length < 2 ^ w)
    (hfit : pos + 1 + w + jb.length ≤ totBits)
    (hfuel : totBits - pos + 1 ≤ remFuel)
    (h0 : outBits pos = true)
    (h1 : ∀ i < w, outBits (pos + 1 + i) = jb.length.testBit (w - 1 - i))
    (h2 : ∀ i (hi : i < jb.length), outBits (pos + 1 + w + i) = jb[i]) :
    checkJobStreamWith qOracle w k outBits totBits pos remFuel =
      (qOracle k (fun j => if hj : j.val < jb.length then jb[j.val] else false) &&
        checkJobStreamWith qOracle w k outBits totBits (pos + 1 + w + jb.length)
          (totBits - (pos + 1 + w + jb.length) + 1)) := by
  obtain ⟨r', rfl⟩ : ∃ r', remFuel = r' + 1 := ⟨remFuel - 1, by omega⟩
  rw [checkJobStreamWith_serializeJob qOracle w k totBits pos r' jb outBits hjb_k hjb_w
    hfit h0 h1 h2]
  congr 1
  exact checkJobStreamWith_fuel_indep qOracle w k totBits outBits
    (totBits - (pos + 1 + w + jb.length)) (pos + 1 + w + jb.length) r'
    (totBits - (pos + 1 + w + jb.length) + 1) (by omega) (by omega) le_rfl

/-- Pad a `List Bool` with trailing zeros to length `k`. -/
def padJobToK (k : ℕ) (jb : List Bool) : Fin k → Bool :=
  fun j => if hj : j.val < jb.length then jb[j.val] else false

/-- Continuation invariant for greedy job packing within one `u16`-bit block:
any extension agreeing on `[0, pos)` evaluates `checkJobStreamWith` to `pfx && tail`. -/
def PrefixMatchesAt (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 : ℕ) (bits : ℕ → Bool) (pos : ℕ) (pfx : Bool) : Prop :=
  ∀ bits' : ℕ → Bool, (∀ b < pos, bits' b = bits b) →
    checkJobStreamWith qOracle w k bits' u16 0 (u16 + 1) =
      (pfx && checkJobStreamWith qOracle w k bits' u16 pos (u16 - pos + 1))

lemma prefixMatchesAt_zero (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 : ℕ) (bits : ℕ → Bool) :
    PrefixMatchesAt qOracle w k u16 bits 0 true := by
  intro bits' _
  simp

lemma prefixMatchesAt_step (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 pos : ℕ) (bits bitsNew : ℕ → Bool) (pfx : Bool) (jb : List Bool)
    (hpre : PrefixMatchesAt qOracle w k u16 bits pos pfx)
    (hjb_k : jb.length ≤ k) (hjb_w : jb.length < 2 ^ w)
    (hfit : pos + 1 + w + jb.length ≤ u16)
    (hkeep : ∀ b < pos, bitsNew b = bits b)
    (h0 : bitsNew pos = true)
    (h1 : ∀ i < w, bitsNew (pos + 1 + i) = jb.length.testBit (w - 1 - i))
    (h2 : ∀ i (hi : i < jb.length), bitsNew (pos + 1 + w + i) = jb[i]) :
    PrefixMatchesAt qOracle w k u16 bitsNew (pos + 1 + w + jb.length)
      (pfx && qOracle k (padJobToK k jb)) := by
  intro bits' hagree
  have hkeep' : ∀ b < pos, bits' b = bits b := fun b hb =>
    (hagree b (by omega)).trans (hkeep b hb)
  rw [hpre bits' hkeep']
  have h0' : bits' pos = true := (hagree pos (by omega)).trans h0
  have h1' : ∀ i < w, bits' (pos + 1 + i) = jb.length.testBit (w - 1 - i) := fun i hi =>
    (hagree (pos + 1 + i) (by omega)).trans (h1 i hi)
  have h2' : ∀ i (hi : i < jb.length), bits' (pos + 1 + w + i) = jb[i] := fun i hi =>
    (hagree (pos + 1 + w + i) (by omega)).trans (h2 i hi)
  rw [checkJobStreamWith_serializeJob_fuel qOracle w k u16 pos (u16 - pos + 1) jb bits'
    hjb_k hjb_w hfit le_rfl h0' h1' h2']
  rw [show (fun j : Fin k => if hj : j.val < jb.length then jb[j.val] else false) =
    padJobToK k jb from rfl, Bool.and_assoc]

lemma prefixMatchesAt_eval_zero_tail (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 pos : ℕ) (bits : ℕ → Bool) (pfx : Bool)
    (hpre : PrefixMatchesAt qOracle w k u16 bits pos pfx)
    (hpos : pos ≤ u16) (hzero : ∀ b, pos ≤ b → b < u16 → bits b = false) :
    checkJobStreamWith qOracle w k bits u16 0 (u16 + 1) = pfx := by
  rw [hpre bits (fun _ _ => rfl),
    checkJobStreamWith_tail_zero qOracle w k u16 pos (u16 - pos + 1) bits hpos (by omega) hzero,
    Bool.and_true]

lemma serializeJob_getD (w : ℕ) (jb : List Bool) (_hjb_w : jb.length < 2 ^ w) :
    (serializeJob w jb).getD 0 false = true ∧
    (∀ i < w, (serializeJob w jb).getD (1 + i) false = jb.length.testBit (w - 1 - i)) ∧
    (∀ i (hi : i < jb.length), (serializeJob w jb).getD (1 + w + i) false = jb[i]) := by
  unfold serializeJob
  refine ⟨by simp, fun i hi => ?_, fun i hi => ?_⟩
  · have hlen1 : ([true] ++ bigEndianBits w jb.length).length = 1 + w := by
      simp [bigEndianBits_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by simp)]
    simp [bigEndianBits, hi]
  · have hlen1 : ([true] ++ bigEndianBits w jb.length).length = 1 + w := by
      simp [bigEndianBits_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen1]; omega)]
    have hidx : 1 + w + i - ([true] ++ bigEndianBits w jb.length).length = i := by
      rw [hlen1]; omega
    rw [hidx, List.getElem?_eq_getElem hi]
    rfl

/-- Main block-packing equivalence: checking `packJobs w u16 jobs` across all `R` processors
via `checkJobStreamWith` equals `jobs.all (fun jb => qOracle k (padJobToK k jb))`. -/
theorem all_checkJobStreamWith_packJobs
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w k u16 R : ℕ) (hR : 0 < R) (hu : 0 < u16) (jobs : List (List Bool))
    (hjb : ∀ jb ∈ jobs, jb.length ≤ k ∧ jb.length < 2 ^ w ∧ 1 + w + jb.length ≤ u16 / 2)
    (htot : (jobs.map (fun jb => 1 + w + jb.length)).sum + u16 / 2 < R * (u16 - u16 / 2) ∨
      jobs = []) :
    (List.finRange R).all (fun i =>
      checkJobStreamWith qOracle w k
        (fun b => if b < u16 then (packJobs w u16 jobs).2.2 i.val b else false)
        u16 0 (u16 + 1)) =
      jobs.all (fun jb => qOracle k (padJobToK k jb)) := by
  have hproc_lt : (packJobs w u16 jobs).1 < R :=
    packJobs_proc_lt w u16 R hR jobs (fun jb h => (hjb jb h).2.2) htot
  have inv' : ∀ (js : List (List Bool)) (st : ℕ × ℕ × (ℕ → ℕ → Bool)) (doneOk curPfx : Bool),
      st.2.1 ≤ u16 →
      (∀ jb ∈ js, jb.length ≤ k ∧ jb.length < 2 ^ w ∧ 1 + w + jb.length ≤ u16 / 2) →
      ((List.range st.1).all (fun p =>
        checkJobStreamWith qOracle w k (fun b => if b < u16 then st.2.2 p b else false)
          u16 0 (u16 + 1))) = doneOk →
      PrefixMatchesAt qOracle w k u16
        (fun b => if b < u16 then st.2.2 st.1 b else false) st.2.1 curPfx →
      (∀ p, st.1 < p → ∀ b, st.2.2 p b = false) →
      (∀ b, st.2.1 ≤ b → st.2.2 st.1 b = false) →
      let st' := js.foldl (packJobsStep w u16) st
      st'.2.1 ≤ u16 ∧
      ((List.range (st'.1 + 1)).all (fun p =>
        checkJobStreamWith qOracle w k (fun b => if b < u16 then st'.2.2 p b else false)
          u16 0 (u16 + 1))) =
        (doneOk && curPfx && js.all (fun jb => qOracle k (padJobToK k jb))) ∧
      (∀ p, st'.1 < p → ∀ b, st'.2.2 p b = false) := by
    intro js
    induction js with
    | nil =>
      intro st doneOk curPfx hpos _ hdone hpre hgt htail
      refine ⟨hpos, ?_, hgt⟩
      simp only [List.foldl_nil, List.all_nil, Bool.and_true]
      rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hdone]
      congr 1
      exact prefixMatchesAt_eval_zero_tail qOracle w k u16 st.2.1 _ curPfx hpre hpos
        (fun b hb1 hb2 => by simp [hb2, htail b hb1])
    | cons jb rest ih =>
      intro st doneOk curPfx hpos hjs hdone hpre hgt htail
      have hjb0 := hjs jb (by simp)
      have hrest : ∀ j ∈ rest, j.length ≤ k ∧ j.length < 2 ^ w ∧ 1 + w + j.length ≤ u16 / 2 :=
        fun j hj => hjs j (by simp [hj])
      simp only [List.foldl_cons, List.all_cons]
      have hsj := serializeJob_getD w jb hjb0.2.1
      have hslen : (serializeJob w jb).length = 1 + w + jb.length := serializeJob_length w jb
      by_cases hfit : st.2.1 + (serializeJob w jb).length ≤ u16
      · let st1 := packJobsStep w u16 st jb
        have hfit' : st.2.1 + (1 + w + jb.length) ≤ u16 := by simpa [hslen] using hfit
        have hst1_1 : st1.1 = st.1 := by dsimp only [st1, packJobsStep]; rw [hslen, if_pos hfit']
        have hst1_2 : st1.2.1 = st.2.1 + (1 + w + jb.length) := by
          dsimp only [st1, packJobsStep]; rw [hslen, if_pos hfit']
        have hst1_mem : ∀ p b, st1.2.2 p b =
            if p = st.1 ∧ st.2.1 ≤ b ∧ b < st.2.1 + (1 + w + jb.length) then
              (serializeJob w jb).getD (b - st.2.1) false
            else st.2.2 p b := by
          intro p b; dsimp only [st1, packJobsStep]; rw [hslen, if_pos hfit']
        have hdone1 : (List.range st1.1).all (fun p =>
            checkJobStreamWith qOracle w k (fun b => if b < u16 then st1.2.2 p b else false)
              u16 0 (u16 + 1)) = doneOk := by
          rw [hst1_1, ← hdone]
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, List.mem_range]
          have hsub : ∀ p < st.1,
              (fun b => if b < u16 then st1.2.2 p b else false) =
                (fun b => if b < u16 then st.2.2 p b else false) := by
            intro p hp
            funext b
            split_ifs with hb
            · rw [hst1_mem, if_neg (by omega)]
            · rfl
          constructor <;> intro H p hp
          · rw [← hsub p hp]; exact H p hp
          · rw [hsub p hp]; exact H p hp
        have hpre1 : PrefixMatchesAt qOracle w k u16
            (fun b => if b < u16 then st1.2.2 st1.1 b else false) st1.2.1
            (curPfx && qOracle k (padJobToK k jb)) := by
          rw [hst1_1, hst1_2, ← Nat.add_assoc, ← Nat.add_assoc]
          refine prefixMatchesAt_step qOracle w k u16 st.2.1 _ _ curPfx jb hpre hjb0.1 hjb0.2.1
            (by omega) ?_ ?_ ?_ ?_
          · intro b hb
            have hbu : b < u16 := by omega
            rw [if_pos hbu, if_pos hbu, hst1_mem, if_neg (by omega)]
          · have hpu : st.2.1 < u16 := by omega
            rw [if_pos hpu, hst1_mem, if_pos ⟨rfl, le_rfl, by omega⟩, Nat.sub_self]
            exact hsj.1
          · intro i hi
            have hiu : st.2.1 + 1 + i < u16 := by omega
            rw [if_pos hiu, hst1_mem, if_pos ⟨rfl, by omega, by omega⟩,
              show st.2.1 + 1 + i - st.2.1 = 1 + i by omega]
            exact hsj.2.1 i hi
          · intro i hi
            have hiu : st.2.1 + 1 + w + i < u16 := by omega
            rw [if_pos hiu, hst1_mem, if_pos ⟨rfl, by omega, by omega⟩,
              show st.2.1 + 1 + w + i - st.2.1 = 1 + w + i by omega]
            exact hsj.2.2 i hi
        have hgt1 : ∀ p, st1.1 < p → ∀ b, st1.2.2 p b = false := by
          intro p hp b
          rw [hst1_1] at hp
          rw [hst1_mem, if_neg (by omega)]
          exact hgt p hp b
        have htail1 : ∀ b, st1.2.1 ≤ b → st1.2.2 st1.1 b = false := by
          intro b hb
          rw [hst1_1]
          rw [hst1_2] at hb
          rw [hst1_mem, if_neg (by omega)]
          exact htail b (by omega)
        have hrec := ih st1 doneOk (curPfx && qOracle k (padJobToK k jb))
          (by rw [hst1_2]; omega) hrest hdone1 hpre1 hgt1 htail1
        simpa [st1, Bool.and_assoc] using hrec
      · let st1 := packJobsStep w u16 st jb
        have hfit' : ¬ st.2.1 + (1 + w + jb.length) ≤ u16 := by simpa [hslen] using hfit
        have hst1_1 : st1.1 = st.1 + 1 := by
          dsimp only [st1, packJobsStep]; rw [hslen, if_neg hfit']
        have hst1_2 : st1.2.1 = 1 + w + jb.length := by
          dsimp only [st1, packJobsStep]; rw [hslen, if_neg hfit']; simp
        have hst1_mem : ∀ p b, st1.2.2 p b =
            if p = st.1 + 1 ∧ b < 1 + w + jb.length then
              (serializeJob w jb).getD b false
            else st.2.2 p b := by
          intro p b; dsimp only [st1, packJobsStep]; rw [hslen, if_neg hfit']
          simp
        have hcur_eval : checkJobStreamWith qOracle w k
            (fun b => if b < u16 then st1.2.2 st.1 b else false) u16 0 (u16 + 1) = curPfx := by
          have heq : (fun b => if b < u16 then st1.2.2 st.1 b else false) =
              (fun b => if b < u16 then st.2.2 st.1 b else false) := by
            funext b
            split_ifs with hb
            · rw [hst1_mem, if_neg (by omega)]
            · rfl
          rw [heq]
          exact prefixMatchesAt_eval_zero_tail qOracle w k u16 st.2.1 _ curPfx hpre hpos
            (fun b hb1 hb2 => by simp [hb2, htail b hb1])
        have hdone1 : (List.range st1.1).all (fun p =>
            checkJobStreamWith qOracle w k (fun b => if b < u16 then st1.2.2 p b else false)
              u16 0 (u16 + 1)) = (doneOk && curPfx) := by
          rw [hst1_1, List.range_succ, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, hcur_eval]
          congr 1
          rw [← hdone]
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, List.mem_range]
          have hsub : ∀ p < st.1,
              (fun b => if b < u16 then st1.2.2 p b else false) =
                (fun b => if b < u16 then st.2.2 p b else false) := by
            intro p hp
            funext b
            split_ifs with hb
            · rw [hst1_mem, if_neg (by omega)]
            · rfl
          constructor <;> intro H p hp
          · rw [← hsub p hp]; exact H p hp
          · rw [hsub p hp]; exact H p hp
        have hpre1 : PrefixMatchesAt qOracle w k u16
            (fun b => if b < u16 then st1.2.2 st1.1 b else false) st1.2.1
            (qOracle k (padJobToK k jb)) := by
          rw [hst1_1, hst1_2]
          have h0 : PrefixMatchesAt qOracle w k u16
              (fun b => if b < u16 then st1.2.2 (st.1 + 1) b else false) 0 true :=
            prefixMatchesAt_zero qOracle w k u16 _
          have hpre_step := prefixMatchesAt_step qOracle w k u16 0
            (fun b => if b < u16 then st1.2.2 (st.1 + 1) b else false)
            (fun b => if b < u16 then st1.2.2 (st.1 + 1) b else false) true jb h0 hjb0.1 hjb0.2.1
            (by omega) (fun _ hb => absurd hb (Nat.not_lt_zero _))
            (by rw [if_pos hu, hst1_mem, if_pos ⟨rfl, by omega⟩]; exact hsj.1)
            (fun i hi => by
              have hiu : 1 + i < u16 := by omega
              rw [if_pos hiu, hst1_mem, if_pos ⟨rfl, by omega⟩]; exact hsj.2.1 i hi)
            (fun i hi => by
              have hiu : 1 + w + i < u16 := by omega
              rw [if_pos hiu, hst1_mem, if_pos ⟨rfl, by omega⟩]; exact hsj.2.2 i hi)
          simpa using hpre_step
        have hgt1 : ∀ p, st1.1 < p → ∀ b, st1.2.2 p b = false := by
          intro p hp b
          rw [hst1_1] at hp
          rw [hst1_mem, if_neg (by omega)]
          exact hgt p (by omega) b
        have htail1 : ∀ b, st1.2.1 ≤ b → st1.2.2 st1.1 b = false := by
          intro b hb
          rw [hst1_1]
          rw [hst1_2] at hb
          rw [hst1_mem, if_neg (by omega)]
          exact hgt (st.1 + 1) (by omega) b
        have hrec := ih st1 (doneOk && curPfx) (qOracle k (padJobToK k jb))
          (by rw [hst1_2]; omega) hrest hdone1 hpre1 hgt1 htail1
        simpa [st1, Bool.and_assoc] using hrec
  have hmain := inv' jobs (0, 0, fun _ _ => false) true true (Nat.zero_le _) hjb
    (by simp) (prefixMatchesAt_zero _ _ _ _ _) (fun _ _ _ => rfl) (fun _ _ => rfl)
  dsimp only at hmain
  rcases hmain with ⟨_, hrange, hgt⟩
  change ((List.range ((packJobs w u16 jobs).1 + 1)).all (fun p =>
      checkJobStreamWith qOracle w k
        (fun b => if b < u16 then (packJobs w u16 jobs).2.2 p b else false)
        u16 0 (u16 + 1))) =
      (true && true && jobs.all (fun jb => qOracle k (padJobToK k jb))) at hrange
  simp only [Bool.true_and] at hrange
  rw [← hrange, Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_finRange, List.mem_range, true_implies]
  constructor
  · intro H p hp
    exact H ⟨p, lt_of_le_of_lt (Nat.le_of_lt_succ hp) hproc_lt⟩
  · intro H i
    by_cases hi : i.val < (packJobs w u16 jobs).1 + 1
    · exact H i.val hi
    · exact checkJobStreamWith_tail_zero qOracle w k u16 0 (u16 + 1) _ (Nat.zero_le _) (by omega)
        (fun b _ hb => by
          have hb_f := hgt i.val (by change (packJobs w u16 jobs).1 < i.val; omega) b
          change (packJobs w u16 jobs).2.2 i.val b = false at hb_f
          simp [hb, hb_f])

/-! ### Part 3D: Choice-Free `evalRStmt` Collapse, Choice Collector & Arithmetic Subroutines -/

/-- Predicate asserting an `RStmt` contains no `.choice` instruction. -/
def RStmt.ChoiceFree : RStmt → Prop
  | .nop => True
  | .single op _ _ _ _ => op ≠ .choice
  | .seq s₁ s₂ => s₁.ChoiceFree ∧ s₂.ChoiceFree
  | .ifZero _ sThen sElse => sThen.ChoiceFree ∧ sElse.ChoiceFree
  | .whileLt _ _ sBody => sBody.ChoiceFree

lemma rSeqList_choiceFree : ∀ l : List RStmt, (∀ s ∈ l, s.ChoiceFree) → (rSeqList l).ChoiceFree
  | [], _ => trivial
  | [s], h => h s (by simp)
  | s :: t :: ss, h =>
    ⟨h s (by simp), rSeqList_choiceFree (t :: ss) (fun u hu => h u (by simp at hu ⊢; tauto))⟩

private lemma execSingleOp_choiceFree_false {w R A u : ℕ} {Dc : ℕ → ℕ} {op : RAMOpcode}
    (hop : op ≠ .choice) {x y z : Fin 16} {imm : ℕ} {cb : Bool} {m m' : SeqMachine}
    (hex : execSingleOp w R A u Dc op x y z imm cb m = some m') :
    cb = false := by
  cases op with
  | choice => exact absurd rfl hop
  | loadImm | copy | add | sub | band | bxor | shl | shr | ult | loadDescr | loadWork |
      storeWork | storeOut | jz | accept | reject =>
    unfold execSingleOp at hex; dsimp only at hex
    split_ifs at hex <;> simp_all

lemma evalRStmt_congr (w R A u : ℕ) (Dc : ℕ → ℕ) :
    ∀ (rem : ℕ) (s : RStmt) (ch₁ ch₂ : ℕ → Bool) (m : SeqMachine) (r : ℕ),
      (∀ k < rem, ch₁ (r + k) = ch₂ (r + k)) →
      evalRStmt w R A u Dc ch₁ s m r rem = evalRStmt w R A u Dc ch₂ s m r rem := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro s
    induction s with
    | nop => intro _ _ _ _ _; simp [evalRStmt]
    | single op x y z imm =>
      intro ch₁ ch₂ m r hch
      unfold evalRStmt
      by_cases h6 : rem < 6
      · rw [if_pos h6, if_pos h6]
      · rw [if_neg h6, if_neg h6]
        have h0 : ch₁ r = ch₂ r := by simpa using hch 0 (by omega)
        have h1 : ch₁ (r + 1) = ch₂ (r + 1) := hch 1 (by omega)
        have h2 : ch₁ (r + 2) = ch₂ (r + 2) := hch 2 (by omega)
        have h3 : ch₁ (r + 3) = ch₂ (r + 3) := hch 3 (by omega)
        have h4 : ch₁ (r + 4) = ch₂ (r + 4) := hch 4 (by omega)
        have h5 : ch₁ (r + 5) = ch₂ (r + 5) := hch 5 (by omega)
        rw [h0, h1, h2, h3, h4, h5]
        by_cases hzero : ch₂ r = false ∧ ch₂ (r + 1) = false ∧ ch₂ (r + 2) = false ∧
            ch₂ (r + 3) = false ∧ ch₂ (r + 4) = false
        · rw [if_pos hzero, if_pos hzero]
          cases hex : execSingleOp w R A u Dc op x y z imm (ch₂ (r + 5)) m with
          | none => rfl
          | some m' =>
            dsimp only
            by_cases hpad : m'.padded = true
            · rw [if_pos hpad, if_pos hpad]
              have htail : (∀ k < rem - 6, ch₁ (r + 6 + k) = false) ↔
                  (∀ k < rem - 6, ch₂ (r + 6 + k) = false) := by
                constructor <;> intro H k hk
                · have hc := hch (6 + k) (by omega)
                  rw [← show r + 6 + k = r + (6 + k) by omega] at hc
                  rw [← hc]; exact H k hk
                · have hc := hch (6 + k) (by omega)
                  rw [← show r + 6 + k = r + (6 + k) by omega] at hc
                  rw [hc]; exact H k hk
              by_cases htl : ∀ k < rem - 6, ch₁ (r + 6 + k) = false
              · rw [if_pos htl, if_pos (htail.mp htl)]
              · rw [if_neg htl, if_neg (mt htail.mpr htl)]
            · rw [if_neg hpad, if_neg hpad]
        · rw [if_neg hzero, if_neg hzero]
    | seq s₁ s₂ ih₁ ih₂ =>
      intro ch₁ ch₂ m r hch
      rw [evalRStmt_seq, evalRStmt_seq]
      rw [ih₁ ch₁ ch₂ m r hch]
      cases h1 : evalRStmt w R A u Dc ch₂ s₁ m r rem with
      | none => rfl
      | some out1 =>
        cases out1 with
        | halted om => rfl
        | exited m1 r1 rem1 =>
          obtain ⟨h1le, hr1⟩ := evalRStmt_progress w R A u Dc ch₂ rem s₁ m m1 r r1 rem1 h1
          have hch' : ∀ k < rem1, ch₁ (r1 + k) = ch₂ (r1 + k) := by
            intro k hk; rw [hr1, Nat.add_assoc]; exact hch _ (by omega)
          rcases Nat.eq_or_lt_of_le h1le with rfl | hlt
          · exact ih₂ ch₁ ch₂ m1 r1 hch'
          · exact ihRem rem1 hlt s₂ ch₁ ch₂ m1 r1 hch'
    | ifZero rx sThen sElse _ _ =>
      intro ch₁ ch₂ m r hch
      unfold evalRStmt
      dsimp only
      by_cases hbad : rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)
      · rw [if_pos hbad, if_pos hbad]
      · rw [if_neg hbad, if_neg hbad]
        have h0 : ch₁ r = ch₂ r := by simpa using hch 0 (by omega)
        have h1 : ch₁ (r + 1) = ch₂ (r + 1) := hch 1 (by omega)
        have h2 : ch₁ (r + 2) = ch₂ (r + 2) := hch 2 (by omega)
        have h3 : ch₁ (r + 3) = ch₂ (r + 3) := hch 3 (by omega)
        have h4 : ch₁ (r + 4) = ch₂ (r + 4) := hch 4 (by omega)
        have h5 : ch₁ (r + 5) = ch₂ (r + 5) := hch 5 (by omega)
        rw [h0, h1, h2, h3, h4, h5]
        by_cases hc6 : ch₂ r = false ∧ ch₂ (r + 1) = false ∧ ch₂ (r + 2) = false ∧
            ch₂ (r + 3) = false ∧ ch₂ (r + 4) = false ∧ ch₂ (r + 5) = false
        · rw [if_pos hc6, if_pos hc6]
          by_cases hrx : m.regs rx = 0
          · rw [if_pos hrx, if_pos hrx]
            have hlt : rem - 6 < rem := by omega
            exact ihRem (rem - 6) hlt sThen ch₁ ch₂
              { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 } (r + 6)
              (fun k hk => by rw [Nat.add_assoc]; exact hch (6 + k) (by omega))
          · rw [if_neg hrx, if_neg hrx]
            have hlt : rem - 6 < rem := by omega
            rw [ihRem (rem - 6) hlt sElse ch₁ ch₂ { m with pc := m.pc + 5 } (r + 6)
              (fun k hk => by rw [Nat.add_assoc]; exact hch (6 + k) (by omega))]
            cases hE : evalRStmt w R A u Dc ch₂ sElse { m with pc := m.pc + 5 } (r + 6) (rem - 6)
            · rfl
            · rename_i outE
              cases outE
              · rfl
              · rename_i m1 r1 rem1
                obtain ⟨hle1, hr1⟩ := evalRStmt_progress w R A u Dc ch₂ (rem - 6) sElse
                  { m with pc := m.pc + 5 } m1 (r + 6) r1 rem1 hE
                dsimp only
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0
                · rw [if_pos hbad1, if_pos hbad1]
                · rw [if_neg hbad1, if_neg hbad1]
                  have hc' : ∀ k < 6, ch₁ (r1 + k) = ch₂ (r1 + k) := fun k hk => by
                    rw [hr1, Nat.add_assoc]
                    simpa only [← Nat.add_assoc] using
                      hch (6 + (rem - 6 - rem1 + k)) (by omega)
                  have hc'0 : ch₁ r1 = ch₂ r1 := by simpa using hc' 0 (by omega)
                  rw [hc'0, hc' 1 (by omega), hc' 2 (by omega),
                    hc' 3 (by omega), hc' 4 (by omega), hc' 5 (by omega)]
        · rw [if_neg hc6, if_neg hc6]
    | whileLt rIdx rBound sBody _ =>
      intro ch₁ ch₂ m r hch
      unfold evalRStmt
      dsimp only
      by_cases hbad : rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)
      · rw [dif_pos hbad, dif_pos hbad]
      · rw [dif_neg hbad, dif_neg hbad]
        have hc : ∀ k < 12, ch₁ (r + k) = ch₂ (r + k) := fun k hk => hch k (by omega)
        have hc0 : ch₁ r = ch₂ r := by simpa using hc 0 (by omega)
        rw [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
          hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega),
          hc 8 (by omega), hc 9 (by omega), hc 10 (by omega), hc 11 (by omega)]
        by_cases hzero : ch₂ r = false ∧ ch₂ (r + 1) = false ∧ ch₂ (r + 2) = false ∧
            ch₂ (r + 3) = false ∧ ch₂ (r + 4) = false ∧ ch₂ (r + 5) = false ∧
            ch₂ (r + 6) = false ∧ ch₂ (r + 7) = false ∧ ch₂ (r + 8) = false ∧
            ch₂ (r + 9) = false ∧ ch₂ (r + 10) = false ∧ ch₂ (r + 11) = false
        · rw [if_pos hzero, if_pos hzero]
          by_cases hlt : m.regs rIdx < m.regs rBound
          · rw [if_pos hlt, if_pos hlt]
            have hlt12 : rem - 12 < rem := by omega
            rw [ihRem (rem - 12) hlt12 sBody ch₁ ch₂
              { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 } (r + 12)
              (fun k hk => by rw [Nat.add_assoc]; exact hch (12 + k) (by omega))]
            cases hB : evalRStmt w R A u Dc ch₂ sBody
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) (rem - 12) with
            | none => rfl
            | some outB =>
              cases outB with
              | halted om => rfl
              | exited m1 r1 rem1 =>
                obtain ⟨hle1, hr1⟩ := evalRStmt_progress w R A u Dc ch₂ (rem - 12) sBody
                  { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                  m1 (r + 12) r1 rem1 hB
                dsimp only
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0 ∨ rem < rem1 + 12
                · rw [if_pos hbad1, if_pos hbad1]
                · rw [if_neg hbad1, if_neg hbad1]
                  have hc' : ∀ k < 6, ch₁ (r1 + k) = ch₂ (r1 + k) := fun k hk => by
                    rw [hr1, Nat.add_assoc]
                    simpa only [← Nat.add_assoc] using
                      hch (12 + (rem - 12 - rem1 + k)) (by omega)
                  have hc'0 : ch₁ r1 = ch₂ r1 := by simpa using hc' 0 (by omega)
                  rw [hc'0, hc' 1 (by omega), hc' 2 (by omega),
                    hc' 3 (by omega), hc' 4 (by omega), hc' 5 (by omega)]
                  by_cases hc2 : ch₂ r1 = false ∧ ch₂ (r1 + 1) = false ∧ ch₂ (r1 + 2) = false ∧
                      ch₂ (r1 + 3) = false ∧ ch₂ (r1 + 4) = false ∧ ch₂ (r1 + 5) = false
                  · rw [if_pos hc2, if_pos hc2]
                    exact ihRem (rem1 - 6) (by omega) (.whileLt rIdx rBound sBody) ch₁ ch₂
                      { m1 with pc := m.pc } (r1 + 6)
                      (fun k hk => by
                        rw [Nat.add_assoc, hr1, Nat.add_assoc]
                        simpa only [← Nat.add_assoc] using
                          hch (12 + (rem - 12 - rem1 + (6 + k))) (by omega))
                  · rw [if_neg hc2, if_neg hc2]
          · rw [if_neg hlt, if_neg hlt]
        · rw [if_neg hzero, if_neg hzero]

private lemma ch_false_of_lt6 {ch : ℕ → Bool} {r k : ℕ}
    (h0 : ch r = false) (h1 : ch (r + 1) = false) (h2 : ch (r + 2) = false)
    (h3 : ch (r + 3) = false) (h4 : ch (r + 4) = false) (h5 : ch (r + 5) = false)
    (hk : k < 6) : ch (r + k) = false := by
  match k with
  | 0 => simpa using h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  | _ + 6 => omega

private lemma ch_false_of_lt12 {ch : ℕ → Bool} {r k : ℕ}
    (h : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
         ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
         ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
         ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false)
    (hk : k < 12) : ch (r + k) = false := by
  match k with
  | 0 => simpa using h.1 | 1 => exact h.2.1 | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2.1 | 4 => exact h.2.2.2.2.1 | 5 => exact h.2.2.2.2.2.1
  | 6 => exact h.2.2.2.2.2.2.1 | 7 => exact h.2.2.2.2.2.2.2.1
  | 8 => exact h.2.2.2.2.2.2.2.2.1 | 9 => exact h.2.2.2.2.2.2.2.2.2.1
  | 10 => exact h.2.2.2.2.2.2.2.2.2.2.1 | 11 => exact h.2.2.2.2.2.2.2.2.2.2.2
  | _ + 12 => omega

lemma evalRStmt_choiceFree_forces_false (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool) :
    ∀ (rem : ℕ) (s : RStmt) (m : SeqMachine) (r : ℕ) (out : ROutcome),
      s.ChoiceFree →
      evalRStmt w R A u Dc ch s m r rem = some out →
      match out with
      | .exited _ _r' rem' => ∀ k < rem - rem', ch (r + k) = false
      | .halted _ => ∀ k < rem, ch (r + k) = false := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro s
    induction s with
    | nop =>
      intro m r out _ hev
      simp only [evalRStmt, Option.some.injEq] at hev
      subst hev
      intro k hk; omega
    | single op x y z imm =>
      intro m r out hcf hev
      unfold evalRStmt at hev
      by_cases h6 : rem < 6
      · rw [if_pos h6] at hev; cases hev
      · rw [if_neg h6] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false
        · rw [if_pos hch] at hev
          cases hex : execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
          | none => rw [hex] at hev; cases hev
          | some m1 =>
            rw [hex] at hev; dsimp only at hev
            have hc5 : ch (r + 5) = false := execSingleOp_choiceFree_false hcf hex
            by_cases hpad : m1.padded = true
            · rw [if_pos hpad] at hev
              by_cases htail : ∀ k < rem - 6, ch (r + 6 + k) = false
              · rw [if_pos htail] at hev
                simp only [Option.some.injEq] at hev
                subst hev
                intro k hk
                rcases lt_trichotomy k 5 with hk5 | rfl | hk5
                · exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2 hc5
                    (by omega)
                · exact hc5
                · have hk6 : k - 6 < rem - 6 := by omega
                  have ht := htail (k - 6) hk6
                  rwa [show r + 6 + (k - 6) = r + k by omega] at ht
              · rw [if_neg htail] at hev; cases hev
            · rw [if_neg hpad] at hev
              simp only [Option.some.injEq] at hev
              subst hev
              intro k hk
              exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2 hc5
                (by omega : k < 6)
        · rw [if_neg hch] at hev; cases hev
    | seq s₁ s₂ ih₁ ih₂ =>
      intro m r out hcf hev
      rcases hcf with ⟨hcf1, hcf2⟩
      rw [evalRStmt_seq] at hev
      cases h1 : evalRStmt w R A u Dc ch s₁ m r rem with
      | none => rw [h1] at hev; cases hev
      | some out1 =>
        rw [h1] at hev
        cases out1 with
        | halted om =>
          simp only [Option.some.injEq] at hev
          subst hev
          exact ih₁ m r (.halted om) hcf1 h1
        | exited m1 r1 rem1 =>
          obtain ⟨hle1, hr1⟩ := evalRStmt_progress w R A u Dc ch rem s₁ m m1 r r1 rem1 h1
          have hch1 := ih₁ m r (.exited m1 r1 rem1) hcf1 h1
          cases out with
          | halted om =>
            have hch2 : ∀ k < rem1, ch (r1 + k) = false := by
              rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt
              · exact ih₂ m1 r1 (.halted om) hcf2 hev
              · exact ihRem rem1 hlt s₂ m1 r1 (.halted om) hcf2 hev
            intro k hk
            by_cases hk1 : k < rem - rem1
            · exact hch1 k hk1
            · have hk2 : k - (rem - rem1) < rem1 := by omega
              have h := hch2 (k - (rem - rem1)) hk2
              rwa [hr1, show r + (rem - rem1) + (k - (rem - rem1)) = r + k by omega] at h
          | exited m' r' rem' =>
            have hch2 : ∀ k < rem1 - rem', ch (r1 + k) = false := by
              rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt
              · exact ih₂ m1 r1 (.exited m' r' rem') hcf2 hev
              · exact ihRem rem1 hlt s₂ m1 r1 (.exited m' r' rem') hcf2 hev
            obtain ⟨hle2, _⟩ := evalRStmt_progress w R A u Dc ch rem1 s₂ m1 m' r1 r' rem' hev
            intro k hk
            by_cases hk1 : k < rem - rem1
            · exact hch1 k hk1
            · have hk2 : k - (rem - rem1) < rem1 - rem' := by omega
              have h := hch2 (k - (rem - rem1)) hk2
              rwa [hr1, show r + (rem - rem1) + (k - (rem - rem1)) = r + k by omega] at h
    | ifZero rx sThen sElse _ _ =>
      intro m r out hcf hev
      rcases hcf with ⟨hcfT, hcfE⟩
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)
      · rw [if_pos hbad] at hev; cases hev
      · rw [if_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false
        · rw [if_pos hch] at hev
          by_cases hrx : m.regs rx = 0
          · rw [if_pos hrx] at hev
            have hlt : rem - 6 < rem := by omega
            have hsub := ihRem (rem - 6) hlt sThen
              { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 } (r + 6) out hcfT hev
            cases out with
            | halted om =>
              intro k hk
              by_cases hk6 : k < 6
              · exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2.1
                  hch.2.2.2.2.2 hk6
              · have hk' : k - 6 < rem - 6 := by omega
                have h := hsub (k - 6) hk'
                rwa [show r + 6 + (k - 6) = r + k by omega] at h
            | exited m' r' rem' =>
              obtain ⟨hle', _⟩ := evalRStmt_progress w R A u Dc ch (rem - 6) sThen
                { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 } m' (r + 6) r' rem' hev
              intro k hk
              by_cases hk6 : k < 6
              · exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2.1
                  hch.2.2.2.2.2 hk6
              · have hk' : k - 6 < (rem - 6) - rem' := by omega
                have h := hsub (k - 6) hk'
                rwa [show r + 6 + (k - 6) = r + k by omega] at h
          · rw [if_neg hrx] at hev
            cases hE : evalRStmt w R A u Dc ch sElse { m with pc := m.pc + 5 } (r + 6) (rem - 6)
                with
            | none => rw [hE] at hev; cases hev
            | some outE =>
              rw [hE] at hev
              have hlt : rem - 6 < rem := by omega
              have hsub := ihRem (rem - 6) hlt sElse { m with pc := m.pc + 5 } (r + 6) outE
                hcfE hE
              cases outE with
              | halted om =>
                simp only [Option.some.injEq] at hev
                subst hev
                intro k hk
                by_cases hk6 : k < 6
                · exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2.1
                    hch.2.2.2.2.2 hk6
                · have hk' : k - 6 < rem - 6 := by omega
                  have h := hsub (k - 6) hk'
                  rwa [show r + 6 + (k - 6) = r + k by omega] at h
              | exited m1 r1 rem1 =>
                dsimp only at hev
                obtain ⟨hle1, hr1⟩ := evalRStmt_progress w R A u Dc ch (rem - 6) sElse
                  { m with pc := m.pc + 5 } m1 (r + 6) r1 rem1 hE
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    simp only [Option.some.injEq] at hev
                    subst hev
                    intro k hk
                    by_cases hk6 : k < 6
                    · exact ch_false_of_lt6 hch.1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2.1
                        hch.2.2.2.2.2 hk6
                    · by_cases hk1 : k - 6 < (rem - 6) - rem1
                      · have h := hsub (k - 6) hk1
                        rwa [show r + 6 + (k - 6) = r + k by omega] at h
                      · have hk2 : k - (rem - rem1) < 6 := by omega
                        have hc2 := ch_false_of_lt6 hch1.1 hch1.2.1 hch1.2.2.1 hch1.2.2.2.1
                          hch1.2.2.2.2.1 hch1.2.2.2.2.2 hk2
                        rwa [hr1, show r + 6 + (rem - 6 - rem1) + (k - (rem - rem1)) = r + k
                          by omega] at hc2
                  · rw [if_neg hch1] at hev; cases hev
        · rw [if_neg hch] at hev; cases hev
    | whileLt rIdx rBound sBody _ =>
      intro m r out hcf hev
      unfold evalRStmt at hev
      dsimp only at hev
      by_cases hbad : rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)
      · rw [dif_pos hbad] at hev; cases hev
      · rw [dif_neg hbad] at hev
        by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
            ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
            ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
            ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false
        · rw [if_pos hch] at hev
          by_cases hlt : m.regs rIdx < m.regs rBound
          · rw [if_pos hlt] at hev
            cases hB : evalRStmt w R A u Dc ch sBody
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) (rem - 12) with
            | none => rw [hB] at hev; cases hev
            | some outB =>
              rw [hB] at hev
              have hlt12 : rem - 12 < rem := by omega
              have hsub := ihRem (rem - 12) hlt12 sBody
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) outB hcf hB
              cases outB with
              | halted om =>
                simp only [Option.some.injEq] at hev
                subst hev
                intro k hk
                by_cases hk12 : k < 12
                · exact ch_false_of_lt12 hch hk12
                · have hk' : k - 12 < rem - 12 := by omega
                  have h := hsub (k - 12) hk'
                  rwa [show r + 12 + (k - 12) = r + k by omega] at h
              | exited m1 r1 rem1 =>
                dsimp only at hev
                obtain ⟨hle1, hr1⟩ := evalRStmt_progress w R A u Dc ch (rem - 12) sBody
                  { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                  m1 (r + 12) r1 rem1 hB
                by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                    m1.regs rZeroReg ≠ 0 ∨ rem < rem1 + 12
                · rw [if_pos hbad1] at hev; cases hev
                · rw [if_neg hbad1] at hev
                  by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                      ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                  · rw [if_pos hch1] at hev
                    have hlt6 : rem1 - 6 < rem := by omega
                    have hrec := ihRem (rem1 - 6) hlt6 (.whileLt rIdx rBound sBody)
                      { m1 with pc := m.pc } (r1 + 6) out hcf hev
                    cases out with
                    | halted om =>
                      intro k hk
                      by_cases hk12 : k < 12
                      · exact ch_false_of_lt12 hch hk12
                      · by_cases hkB : k - 12 < (rem - 12) - rem1
                        · have h := hsub (k - 12) hkB
                          rwa [show r + 12 + (k - 12) = r + k by omega] at h
                        · by_cases hkJ : k - (rem - rem1) < 6
                          · have hcJ := ch_false_of_lt6 hch1.1 hch1.2.1 hch1.2.2.1 hch1.2.2.2.1
                              hch1.2.2.2.2.1 hch1.2.2.2.2.2 hkJ
                            rwa [hr1, show r + 12 + (rem - 12 - rem1) + (k - (rem - rem1)) = r + k
                              by omega] at hcJ
                          · have hkR : k - (rem - (rem1 - 6)) < rem1 - 6 := by omega
                            have h := hrec (k - (rem - (rem1 - 6))) hkR
                            rwa [show r1 + 6 + (k - (rem - (rem1 - 6))) = r + k by omega] at h
                    | exited m' r' rem' =>
                      obtain ⟨hle2, _⟩ := evalRStmt_progress w R A u Dc ch (rem1 - 6)
                        (.whileLt rIdx rBound sBody) { m1 with pc := m.pc } m' (r1 + 6) r' rem'
                        hev
                      intro k hk
                      by_cases hk12 : k < 12
                      · exact ch_false_of_lt12 hch hk12
                      · by_cases hkB : k - 12 < (rem - 12) - rem1
                        · have h := hsub (k - 12) hkB
                          rwa [show r + 12 + (k - 12) = r + k by omega] at h
                        · by_cases hkJ : k - (rem - rem1) < 6
                          · have hcJ := ch_false_of_lt6 hch1.1 hch1.2.1 hch1.2.2.1 hch1.2.2.2.1
                              hch1.2.2.2.2.1 hch1.2.2.2.2.2 hkJ
                            rwa [hr1, show r + 12 + (rem - 12 - rem1) + (k - (rem - rem1)) = r + k
                              by omega] at hcJ
                          · have hkR : k - (rem - (rem1 - 6)) < (rem1 - 6) - rem' := by omega
                            have h := hrec (k - (rem - (rem1 - 6))) hkR
                            rwa [show r1 + 6 + (k - (rem - (rem1 - 6))) = r + k by omega] at h
                  · rw [if_neg hch1] at hev; cases hev
          · rw [if_neg hlt] at hev
            simp only [Option.some.injEq] at hev
            subst hev
            intro k hk
            exact ch_false_of_lt12 hch (by omega)
        · rw [if_neg hch] at hev; cases hev

lemma evalRStmt_choiceFree_halted_iff (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (s : RStmt) (hcf : s.ChoiceFree) (m : SeqMachine) (r rem : ℕ) (om : ℕ → ℕ) :
    evalRStmt w R A u Dc ch s m r rem = some (.halted om) ↔
      (∀ k < rem, ch (r + k) = false) ∧
      evalRStmt w R A u Dc (fun _ => false) s m r rem = some (.halted om) := by
  constructor
  · intro hev
    have hzero := evalRStmt_choiceFree_forces_false w R A u Dc ch rem s m r (.halted om) hcf hev
    refine ⟨hzero, ?_⟩
    rwa [← evalRStmt_congr w R A u Dc rem s ch (fun _ => false) m r (fun k hk => hzero k hk)]
  · intro ⟨hzero, hev⟩
    rwa [evalRStmt_congr w R A u Dc rem s ch (fun _ => false) m r (fun k hk => hzero k hk)]

lemma evalRStmt_seq_allFalse (w R A u : ℕ) (Dc : ℕ → ℕ)
    (s₁ s₂ : RStmt) (m m1 m2 : SeqMachine) (r r1 r2 rem rem1 rem2 : ℕ)
    (h1 : evalRStmt w R A u Dc (fun _ => false) s₁ m r rem = some (.exited m1 r1 rem1))
    (h2 : evalRStmt w R A u Dc (fun _ => false) s₂ m1 r1 rem1 = some (.exited m2 r2 rem2)) :
    evalRStmt w R A u Dc (fun _ => false) (.seq s₁ s₂) m r rem = some (.exited m2 r2 rem2) := by
  rw [evalRStmt_seq, h1]; exact h2

lemma evalRStmt_seq_halted_allFalse (w R A u : ℕ) (Dc : ℕ → ℕ)
    (s₁ s₂ : RStmt) (m m1 : SeqMachine) (r r1 rem rem1 : ℕ) (om : ℕ → ℕ)
    (h1 : evalRStmt w R A u Dc (fun _ => false) s₁ m r rem = some (.exited m1 r1 rem1))
    (h2 : evalRStmt w R A u Dc (fun _ => false) s₂ m1 r1 rem1 = some (.halted om)) :
    evalRStmt w R A u Dc (fun _ => false) (.seq s₁ s₂) m r rem = some (.halted om) := by
  rw [evalRStmt_seq, h1]; exact h2

lemma evalRStmt_ifZero_true_allFalse (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rx : Fin 16) (sThen sElse : RStmt) (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem)
    (hpc : m.pc + 5 * (RStmt.ifZero rx sThen sElse).instrCount < 2 ^ w)
    (hrx : m.regs rx = 0) :
    evalRStmt w R A u Dc (fun _ => false) (.ifZero rx sThen sElse) m r rem =
      evalRStmt w R A u Dc (fun _ => false) sThen
        { m with pc := m.pc + 5 + 5 * sElse.instrCount + 5 } (r + 6) (rem - 6) := by
  rw [evalRStmt]
  have hpc' : m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w := by
    simpa [RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpc
  have hnot : ¬ rem < 6 := by omega
  simp [hnot, hp, hh, hpc', hrx]

lemma evalRStmt_ifZero_false_allFalse (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rx : Fin 16) (sThen sElse : RStmt) (m m1 : SeqMachine) (r r1 rem rem1 : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hrem : 6 ≤ rem)
    (hpc : m.pc + 5 * (RStmt.ifZero rx sThen sElse).instrCount < 2 ^ w)
    (hrx : m.regs rx ≠ 0)
    (hE : evalRStmt w R A u Dc (fun _ => false) sElse { m with pc := m.pc + 5 } (r + 6) (rem - 6) =
      some (.exited m1 r1 rem1))
    (hp1 : m1.padded = false) (hh1 : m1.halted = none) (hz1 : m1.regs rZeroReg = 0)
    (hrem1 : 6 ≤ rem1) :
    evalRStmt w R A u Dc (fun _ => false) (.ifZero rx sThen sElse) m r rem =
      some (.exited { m1 with pc := m.pc + 5 * (RStmt.ifZero rx sThen sElse).instrCount }
        (r1 + 6) (rem1 - 6)) := by
  rw [evalRStmt]
  have hpc' : m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount =
      m.pc + 5 * (RStmt.ifZero rx sThen sElse).instrCount := by
    simp [RStmt.instrCount, Nat.mul_add]; omega
  have hlt : m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w := hpc' ▸ hpc
  have hnot : ¬ rem < 6 := by omega
  have hnot1 : ¬ rem1 < 6 := by omega
  have hbad : ¬ (rem < 6 ∨ m.padded = true ∨ m.halted.isSome = true ∨
      ¬ (m.pc + 5 + 5 * sElse.instrCount + 5 + 5 * sThen.instrCount < 2 ^ w)) := by
    simp [hnot, hp, hh, hlt]
  rw [if_neg hbad, if_pos (by simp), if_neg hrx, hE]
  dsimp only
  rw [if_neg (by simp [hnot1, hp1, hh1, hz1]), if_pos (by simp)]
  simp [hpc']

lemma evalRStmt_whileLt_allFalse_inv (w R A u : ℕ) (Dc : ℕ → ℕ)
    (rIdx rBound : Fin 16) (sBody : RStmt) (pc0 : ℕ)
    (Inv : ℕ → SeqMachine → Prop) (stepBound : ℕ)
    (hInv_props : ∀ n m, Inv n m →
      m.padded = false ∧ m.halted = none ∧ m.regs rZeroReg = 0 ∧ m.pc = pc0 ∧
      (n = 0 ↔ m.regs rBound ≤ m.regs rIdx))
    (hStep : ∀ n m r rem, 0 < n → Inv n m → n * stepBound + 12 ≤ rem →
      ∃ m1 r1 rem1,
        evalRStmt w R A u Dc (fun _ => false) sBody
          { m with regs := Function.update m.regs rTmpReg 1, pc := pc0 + 10 }
          (r + 12) (rem - 12) = some (.exited m1 r1 rem1) ∧
        m1.padded = false ∧ m1.halted = none ∧ m1.regs rZeroReg = 0 ∧
        rem ≤ rem1 + stepBound - 6 ∧ rem1 + 12 ≤ rem ∧ 6 ≤ rem1 ∧
        Inv (n - 1) { m1 with pc := pc0 })
    (hpc : pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount < 2 ^ w) :
    ∀ (n : ℕ) (m : SeqMachine) (r rem : ℕ),
      Inv n m → n * stepBound + 12 ≤ rem →
      ∃ m' r' rem',
        evalRStmt w R A u Dc (fun _ => false) (.whileLt rIdx rBound sBody) m r rem =
          some (.exited m' r' rem') ∧
        m'.pc = pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount ∧
        m'.regs rTmpReg = 0 ∧
        rem ≤ rem' + n * stepBound + 12 ∧ r' = r + (rem - rem') ∧
        ∃ m0, Inv 0 m0 ∧
          m' = { m0 with
            regs := Function.update m0.regs rTmpReg 0,
            pc := pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount } := by
  intro n
  induction n with
  | zero =>
    intro m r rem hI hrem
    obtain ⟨hp, hh, hz, hpc0, hiff⟩ := hInv_props 0 m hI
    have hge : m.regs rBound ≤ m.regs rIdx := hiff.mp rfl
    have hnot_lt : ¬ m.regs rIdx < m.regs rBound := by omega
    have hpc' : pc0 + 10 + 5 * sBody.instrCount + 5 =
        pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount := by
      simp [RStmt.instrCount, Nat.mul_add]; omega
    have hltW : m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w := by rw [hpc0, hpc']; exact hpc
    have h12 : ¬ rem < 12 := by omega
    rw [evalRStmt]
    have hbad : ¬ (rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
        ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)) := by
      simp [h12, hp, hh, hltW]
    have hpc_exit : m.pc + 10 + 5 * sBody.instrCount + 5 =
        pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount := by
      rw [hpc0, hpc']
    rw [dif_neg hbad, if_pos (by simp), if_neg hnot_lt]
    dsimp only
    rw [hpc_exit]
    refine ⟨_, r + 12, rem - 12, rfl, rfl, by simp [rTmpReg], by omega, by omega, m, hI, rfl⟩
  | succ n ih =>
    intro m r rem hI hrem
    obtain ⟨hp, hh, hz, hpc0, hiff⟩ := hInv_props (n + 1) m hI
    have hlt_reg : m.regs rIdx < m.regs rBound := by
      by_contra hge
      have h0 : n + 1 = 0 := hiff.mpr (by omega)
      omega
    have hpc' : pc0 + 10 + 5 * sBody.instrCount + 5 =
        pc0 + 5 * (RStmt.whileLt rIdx rBound sBody).instrCount := by
      simp [RStmt.instrCount, Nat.mul_add]; omega
    have hltW : m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w := by rw [hpc0, hpc']; exact hpc
    have h12 : ¬ rem < 12 := by omega
    obtain ⟨m1, r1, rem1, hB, hp1, hh1, hz1, hstep_rem, hrem12, hrem6, hI'⟩ :=
      hStep (n + 1) m r rem (Nat.succ_pos _) hI (by nlinarith)
    have hrec_rem : n * stepBound + 12 ≤ rem1 - 6 := by
      rw [Nat.succ_mul] at hrem; omega
    obtain ⟨m', r', rem', hrec, hpc', htmp', hrem_fin, hr_fin, m0, hI0, hm0⟩ :=
      ih { m1 with pc := pc0 } (r1 + 6) (rem1 - 6) hI' hrec_rem
    have hev : evalRStmt w R A u Dc (fun _ => false) (.whileLt rIdx rBound sBody) m r rem =
        evalRStmt w R A u Dc (fun _ => false) (.whileLt rIdx rBound sBody)
          { m1 with pc := pc0 } (r1 + 6) (rem1 - 6) := by
      rw [evalRStmt]
      have hnot6 : ¬ rem1 < 6 := by omega
      have hnot_rem : ¬ rem < rem1 + 12 := by omega
      have hbad : ¬ (rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
          ¬ (m.pc + 10 + 5 * sBody.instrCount + 5 < 2 ^ w)) := by
        simp [h12, hp, hh, hltW]
      rw [dif_neg hbad, if_pos (by simp), if_pos hlt_reg]
      dsimp only
      rw [hpc0, hB]
      dsimp only
      rw [if_neg (by simp [hnot6, hp1, hh1, hz1, hnot_rem]), if_pos (by simp)]
    rw [hev, hrec]
    obtain ⟨hleB, hrB⟩ := evalRStmt_progress w R A u Dc (fun _ => false) (rem - 12) sBody
      { m with regs := Function.update m.regs rTmpReg 1, pc := pc0 + 10 } m1 (r + 12) r1 rem1 hB
    obtain ⟨hleRec, _⟩ := evalRStmt_progress w R A u Dc (fun _ => false) (rem1 - 6)
      (.whileLt rIdx rBound sBody) { m1 with pc := pc0 } m' (r1 + 6) r' rem' hrec
    refine ⟨m', r', rem', rfl, hpc', htmp', ?_, ?_, m0, hI0, hm0⟩
    · calc rem ≤ rem1 + stepBound - 6 := hstep_rem
        _ ≤ (rem1 - 6) + stepBound := by omega
        _ ≤ (rem' + n * stepBound + 12) + stepBound := by omega
        _ = rem' + (n + 1) * stepBound + 12 := by ring
    · omega

/-- Collect `N` nondeterministic choice bits into `workMem[base .. base + N - 1]` up front so all
subsequent `branch1` computation is `ChoiceFree`. -/
def rCollectChoices (N base : ℕ) (rIdx rBound rAddr rVal rOne : Fin 16) : RStmt :=
  rSeqList
    [ rImm rIdx 0,
      rImm rBound N,
      rImm rOne 1,
      rImm rAddr base,
      .whileLt rIdx rBound
        (rSeqList
          [ rChoice rVal,
            rStoreWork rVal rAddr,
            rAdd rAddr rAddr rOne,
            rAdd rIdx rIdx rOne ]) ]

lemma rCollectChoices_safe {N base : ℕ} {rIdx rBound rAddr rVal rOne : Fin 16}
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg) :
    (rCollectChoices N base rIdx rBound rAddr rVal rOne).SafeRegs := by
  apply rSeqList_safe
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact rImm_safe _ h1 _
  · exact rImm_safe _ h2 _
  · exact rImm_safe _ h3 _
  · exact rImm_safe _ h4 _
  · apply rSeqList_safe
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact rChoice_safe _ h5
    · exact rStoreWork_safe _ _ h5
    · exact rAdd_safe _ _ _ h4
    · exact rAdd_safe _ _ _ h1

private lemma execSingleOp_padded_false {w R A u : ℕ} {Dc : ℕ → ℕ} {op : RAMOpcode}
    (hop : op ≠ .accept) {x y z : Fin 16} {imm : ℕ} {cb : Bool} {m mx : SeqMachine}
    (hex : execSingleOp w R A u Dc op x y z imm cb m = some mx) :
    mx.padded = false := by
  cases op with
  | accept => exact absurd rfl hop
  | reject => unfold execSingleOp at hex; dsimp only at hex; split_ifs at hex
  | loadImm | copy | add | sub | band | bxor | shl | shr | ult | loadDescr | loadWork |
      storeWork | storeOut | jz | choice =>
    unfold execSingleOp at hex; dsimp only at hex
    split_ifs at hex <;> cases hex <;> rfl

private lemma evalRStmt_single_ne_halted {w R A u : ℕ} {Dc : ℕ → ℕ} {ch : ℕ → Bool}
    {op : RAMOpcode} (hop : op ≠ .accept) {x y z : Fin 16} {imm : ℕ}
    {m : SeqMachine} {r rem : ℕ} {om : ℕ → ℕ} :
    evalRStmt w R A u Dc ch (.single op x y z imm) m r rem ≠ some (.halted om) := by
  intro h
  unfold evalRStmt at h
  by_cases h6 : rem < 6
  · rw [if_pos h6] at h; cases h
  · rw [if_neg h6] at h
    by_cases hch : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
        ch (r + 3) = false ∧ ch (r + 4) = false
    · rw [if_pos hch] at h
      cases hex : execSingleOp w R A u Dc op x y z imm (ch (r + 5)) m with
      | none => rw [hex] at h; cases h
      | some mx =>
        rw [hex] at h; dsimp only at h
        have hpf : mx.padded = false := execSingleOp_padded_false hop hex
        simp [hpf] at h
    · rw [if_neg hch] at h; cases h

private lemma evalRStmt_rCollectChoices_loop (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (N base : ℕ) (rIdx rBound rAddr rVal rOne : Fin 16)
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg)
    (hd12 : rIdx ≠ rBound) (hd13 : rIdx ≠ rOne) (hd14 : rIdx ≠ rAddr) (hd15 : rIdx ≠ rVal)
    (_hd23 : rBound ≠ rOne) (hd24 : rBound ≠ rAddr) (hd25 : rBound ≠ rVal)
    (hd34 : rOne ≠ rAddr) (hd35 : rOne ≠ rVal) (hd45 : rAddr ≠ rVal)
    (hw : 2 ≤ w) (hN : N < 2 ^ w) (hBase : base + N < 2 ^ w) :
    ∀ (k : ℕ) (m : SeqMachine) (r rem : ℕ),
      m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
      m.regs rIdx = N - k → m.regs rBound = N → m.regs rOne = 1 →
      m.regs rAddr = base + (N - k) → k ≤ N →
      42 * k + 12 ≤ rem →
      m.pc + 5 * (RStmt.whileLt rIdx rBound
        (rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
          rAdd rIdx rIdx rOne])).instrCount < 2 ^ w →
      evalRStmt w R A u Dc ch (RStmt.whileLt rIdx rBound
        (rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
          rAdd rIdx rIdx rOne])) m r rem =
      if ∀ pos < 42 * k + 12, (∀ j < k, pos ≠ 17 + 42 * j) → ch (r + pos) = false then
        some (.exited
          { regs := fun reg =>
              if reg = rTmpReg then 0
              else if reg = rIdx then N
              else if reg = rAddr then base + N
              else if reg = rVal then
                if k = 0 then m.regs rVal else if ch (r + 17 + 42 * (k - 1)) then 1 else 0
              else m.regs reg,
            pc := m.pc + 5 * (RStmt.whileLt rIdx rBound
              (rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
                rAdd rIdx rIdx rOne])).instrCount,
            padded := false,
            halted := none,
            workMem := fun a =>
              if _h : base + (N - k) ≤ a ∧ a < base + N then
                if ch (r + 17 + 42 * (a - (base + (N - k)))) then 1 else 0
              else m.workMem a,
            outMem := m.outMem }
          (r + 42 * k + 12) (rem - (42 * k + 12)))
      else none := by
  intro k
  induction k with
  | zero =>
    intro m r rem hp hh hz hidx hbd hone haddr hk hrem hpc
    have hpc' : m.pc + 10 + 5 * (rSeqList [rChoice rVal, rStoreWork rVal rAddr,
        rAdd rAddr rAddr rOne, rAdd rIdx rIdx rOne]).instrCount + 5 =
        m.pc + 5 * (RStmt.whileLt rIdx rBound (rSeqList [rChoice rVal, rStoreWork rVal rAddr,
          rAdd rAddr rAddr rOne, rAdd rIdx rIdx rOne])).instrCount := by
      simp [RStmt.instrCount, Nat.mul_add]; omega
    have hltW : m.pc + 10 + 5 * (rSeqList [rChoice rVal, rStoreWork rVal rAddr,
        rAdd rAddr rAddr rOne, rAdd rIdx rIdx rOne]).instrCount + 5 < 2 ^ w := hpc' ▸ hpc
    have h12 : ¬ rem < 12 := by omega
    have hge : ¬ m.regs rIdx < m.regs rBound := by omega
    rw [evalRStmt]
    dsimp only
    have hbad : ¬ (rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
        ¬ (m.pc + 10 + 5 * (rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
          rAdd rIdx rIdx rOne]).instrCount + 5 < 2 ^ w)) := by
      simp [h12, hp, hh, hltW]
    rw [dif_neg hbad]
    by_cases hc : ∀ pos < 12, ch (r + pos) = false
    · have h12c : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
          ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
          ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false :=
        ⟨by simpa using hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
         hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega), hc 8 (by omega),
         hc 9 (by omega), hc 10 (by omega), hc 11 (by omega)⟩
      have hc' : ∀ pos < 42 * 0 + 12, (∀ j < 0, pos ≠ 17 + 42 * j) → ch (r + pos) = false :=
        fun pos hp _ => hc pos (by omega)
      rw [if_pos h12c, if_neg hge, if_pos hc', hpc']
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, hp, hh]
      rw [Option.some.injEq, ROutcome.exited.injEq, SeqMachine.mk.injEq]
      refine ⟨⟨?_, rfl, rfl, rfl, ?_, rfl⟩, rfl, rfl⟩
      · funext reg
        by_cases hr1 : reg = rTmpReg
        · subst hr1; rw [Function.update_self, if_pos rfl]
        · by_cases hr2 : reg = rIdx
          · subst hr2; rw [Function.update_of_ne h1.2, if_neg h1.2, if_pos rfl, hidx, Nat.sub_zero]
          · by_cases hr3 : reg = rAddr
            · subst hr3; rw [Function.update_of_ne h4.2, if_neg h4.2, if_neg hd14.symm,
                if_pos rfl, haddr, Nat.sub_zero]
            · by_cases hr4 : reg = rVal
              · subst hr4; rw [Function.update_of_ne h5.2, if_neg h5.2, if_neg hd15.symm,
                  if_neg hd45.symm, if_pos rfl]
                simp only [↓reduceIte]
              · rw [Function.update_of_ne hr1, if_neg hr1, if_neg hr2, if_neg hr3, if_neg hr4]
      · funext a
        rw [dif_neg (by omega)]
    · have hnotc : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
          ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
          ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) := by
        intro h; apply hc; intro pos hpos
        match pos with
        | 0 => simpa using h.1 | 1 => exact h.2.1 | 2 => exact h.2.2.1
        | 3 => exact h.2.2.2.1 | 4 => exact h.2.2.2.2.1 | 5 => exact h.2.2.2.2.2.1
        | 6 => exact h.2.2.2.2.2.2.1 | 7 => exact h.2.2.2.2.2.2.2.1
        | 8 => exact h.2.2.2.2.2.2.2.2.1 | 9 => exact h.2.2.2.2.2.2.2.2.2.1
        | 10 => exact h.2.2.2.2.2.2.2.2.2.2.1 | 11 => exact h.2.2.2.2.2.2.2.2.2.2.2
        | _ + 12 => omega
      have hc' : ¬ (∀ pos < 42 * 0 + 12,
          (∀ j < 0, pos ≠ 17 + 42 * j) → ch (r + pos) = false) := by
        intro h; apply hc; intro pos hpos
        exact h pos (by omega) (fun j hj => absurd hj (Nat.not_lt_zero _))
      rw [if_neg hnotc, if_neg hc']
  | succ k ih =>
    intro m r rem hp hh hz hidx hbd hone haddr hk hrem hpc
    set body := rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
      rAdd rIdx rIdx rOne]
    have hpc' : m.pc + 10 + 5 * body.instrCount + 5 =
        m.pc + 5 * (RStmt.whileLt rIdx rBound body).instrCount := by
      simp [RStmt.instrCount, Nat.mul_add]; omega
    have hltW : m.pc + 10 + 5 * body.instrCount + 5 < 2 ^ w := hpc' ▸ hpc
    have h12 : ¬ rem < 12 := by omega
    have hlt_reg : m.regs rIdx < m.regs rBound := by omega
    have hlt_body_pc : m.pc + 10 + 20 < 2 ^ w := by
      have hb : body.instrCount = 4 := by
        simp [body, rSeqList, rChoice, rStoreWork, rAdd, RStmt.instrCount]
      omega
    have h2w_gt1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hmask1 : ramWordMask w (if ch (r + 17) then 1 else 0) = if ch (r + 17) then 1 else 0 := by
      unfold ramWordMask
      split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
    have hmask_addr : ramWordMask w (base + (N - (k + 1))) = base + (N - (k + 1)) := by
      unfold ramWordMask; exact Nat.mod_eq_of_lt (by omega)
    have hmask_addr1 : ramWordMask w (base + (N - (k + 1)) + 1) = base + (N - k) := by
      unfold ramWordMask
      rw [show base + (N - (k + 1)) + 1 = base + (N - k) by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hmask_idx1 : ramWordMask w (N - (k + 1) + 1) = N - k := by
      unfold ramWordMask
      rw [show N - (k + 1) + 1 = N - k by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [evalRStmt]
    dsimp only
    have hbad : ¬ (rem < 12 ∨ m.padded = true ∨ m.halted.isSome = true ∨
        ¬ (m.pc + 10 + 5 * body.instrCount + 5 < 2 ^ w)) := by
      simp [h12, hp, hh, hltW]
    rw [dif_neg hbad]
    by_cases hpre : ∀ pos < 12, ch (r + pos) = false
    · have h12c : ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
          ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
          ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false :=
        ⟨by simpa using hpre 0 (by omega), hpre 1 (by omega), hpre 2 (by omega), hpre 3 (by omega),
         hpre 4 (by omega), hpre 5 (by omega), hpre 6 (by omega), hpre 7 (by omega),
         hpre 8 (by omega), hpre 9 (by omega), hpre 10 (by omega), hpre 11 (by omega)⟩
      rw [if_pos h12c, if_pos hlt_reg]
      by_cases hmid : ∀ d, 12 ≤ d → d < 42 → d ≠ 17 → ch (r + d) = false
      · have hm1 : ∀ d < 5, ch (r + 12 + d) = false := fun d hd => by
          rw [Nat.add_assoc]; exact hmid (12 + d) (by omega) (by omega) (by omega)
        have hm2 : ∀ d < 6, ch (r + 18 + d) = false := fun d hd => by
          rw [Nat.add_assoc]; exact hmid (18 + d) (by omega) (by omega) (by omega)
        have hm3 : ∀ d < 6, ch (r + 24 + d) = false := fun d hd => by
          rw [Nat.add_assoc]; exact hmid (24 + d) (by omega) (by omega) (by omega)
        have hm4 : ∀ d < 6, ch (r + 30 + d) = false := fun d hd => by
          rw [Nat.add_assoc]; exact hmid (30 + d) (by omega) (by omega) (by omega)
        have hm5 : ∀ d < 6, ch (r + 36 + d) = false := fun d hd => by
          rw [Nat.add_assoc]; exact hmid (36 + d) (by omega) (by omega) (by omega)
        have hstep1 : evalRStmt w R A u Dc ch (rChoice rVal)
            { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
            (r + 12) (rem - 12) =
            some (.exited
              { regs := Function.update (Function.update m.regs rTmpReg 1) rVal
                  (if ch (r + 17) then 1 else 0),
                pc := m.pc + 15, padded := false, halted := none,
                workMem := m.workMem, outMem := m.outMem }
              (r + 18) (rem - 18)) := by
          unfold rChoice evalRStmt execSingleOp
          have hnot : ¬ rem - 12 < 6 := by omega
          have h0 : ch (r + 12) = false := by simpa using hm1 0 (by omega)
          have h1c := hm1 1 (by omega); have h2c := hm1 2 (by omega)
          have h3c := hm1 3 (by omega); have h4c := hm1 4 (by omega)
          rw [show r + 12 + 1 = r + 13 by omega, show r + 12 + 2 = r + 14 by omega,
            show r + 12 + 3 = r + 15 by omega, show r + 12 + 4 = r + 16 by omega,
            show r + 12 + 5 = r + 17 by omega]
          simp [hnot, h0, h1c, h2c, h3c, h4c, hp, hh, show m.pc + 10 + 5 < 2 ^ w by omega,
            show m.pc + 10 + 5 = m.pc + 15 by omega, show r + 12 + 6 = r + 18 by omega,
            show rem - 12 - 6 = rem - 18 by omega]
        have hbody_eval : evalRStmt w R A u Dc ch body
            { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
            (r + 12) (rem - 12) =
            some (.exited
              { regs := Function.update
                  (Function.update
                    (Function.update (Function.update m.regs rTmpReg 1) rVal
                      (if ch (r + 17) then 1 else 0))
                    rAddr (base + (N - k)))
                  rIdx (N - k),
                pc := m.pc + 30, padded := false, halted := none,
                workMem := Function.update m.workMem (base + (N - (k + 1)))
                  (if ch (r + 17) then 1 else 0),
                outMem := m.outMem }
              (r + 36) (rem - 36)) := by
          dsimp only [body, rSeqList, rStoreWork, rAdd]
          rw [evalRStmt_seq, hstep1]
          dsimp only
          rw [evalRStmt_seq,
            evalRStmt_nonctrl w R A u Dc ch (op := .storeWork)
              ⟨by decide, by decide, by decide, by decide⟩
              rVal rAddr 0 0 _ (r + 18) (rem - 18) rfl rfl (by omega) hm2]
          simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
            Function.update_apply, show rAddr ≠ rVal from hd45, show rAddr ≠ rTmpReg from h4.2,
            haddr, hmask_addr, show m.pc + 15 + 5 < 2 ^ w by omega,
            show m.pc + 15 + 5 = m.pc + 20 by omega, hmask1,
            show r + 18 + 6 = r + 24 by omega, show rem - 18 - 6 = rem - 24 by omega]
          rw [evalRStmt_seq,
            evalRStmt_nonctrl w R A u Dc ch (op := .add)
              ⟨by decide, by decide, by decide, by decide⟩
              rAddr rAddr rOne 0 _ (r + 24) (rem - 24) rfl rfl (by omega) hm3]
          simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
            Function.update_apply, show rAddr ≠ rVal from hd45, show rAddr ≠ rTmpReg from h4.2,
            show rOne ≠ rVal from hd35, show rOne ≠ rTmpReg from h3.2, haddr, hone, hmask_addr1,
            show m.pc + 20 + 5 < 2 ^ w by omega,
            show m.pc + 20 + 5 = m.pc + 25 by omega,
            show r + 24 + 6 = r + 30 by omega, show rem - 24 - 6 = rem - 30 by omega]
          rw [evalRStmt_nonctrl w R A u Dc ch (op := .add)
            ⟨by decide, by decide, by decide, by decide⟩
            rIdx rIdx rOne 0 _ (r + 30) (rem - 30) rfl rfl (by omega) hm4]
          simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
            Function.update_apply, show rIdx ≠ rAddr from hd14, show rIdx ≠ rVal from hd15,
            show rIdx ≠ rTmpReg from h1.2, show rOne ≠ rAddr from hd34,
            show rOne ≠ rVal from hd35, show rOne ≠ rTmpReg from h3.2, hidx, hone, hmask_idx1,
            show m.pc + 25 + 5 < 2 ^ w by omega, show m.pc + 25 + 5 = m.pc + 30 by omega,
            show r + 30 + 6 = r + 36 by omega, show rem - 30 - 6 = rem - 36 by omega]
        rw [hbody_eval]
        have hnot6 : ¬ rem - 36 < 6 := by omega
        have hzero1 : Function.update (Function.update (Function.update (Function.update m.regs
            rTmpReg 1) rVal (if ch (r + 17) then 1 else 0)) rAddr (base + (N - k))) rIdx (N - k)
            rZeroReg = 0 := by
          rw [Function.update_of_ne h1.1.symm, Function.update_of_ne h4.1.symm,
            Function.update_of_ne h5.1.symm, Function.update_of_ne (by decide), hz]
        have hm5c : ch (r + 36) = false ∧ ch (r + 37) = false ∧ ch (r + 38) = false ∧
            ch (r + 39) = false ∧ ch (r + 40) = false ∧ ch (r + 41) = false :=
          ⟨by simpa using hm5 0 (by omega), hm5 1 (by omega), hm5 2 (by omega),
           hm5 3 (by omega), hm5 4 (by omega), hm5 5 (by omega)⟩
        have hrem_back : ¬ rem < rem - 36 + 12 := by omega
        simp only [hnot6, Bool.false_eq_true, Option.isSome_none, hzero1, ne_eq, not_true_eq_false,
          hrem_back, or_self, ↓reduceIte]
        rw [if_pos hm5c]
        let mNext : SeqMachine :=
          { regs := Function.update (Function.update (Function.update (Function.update m.regs
              rTmpReg 1) rVal (if ch (r + 17) then 1 else 0)) rAddr (base + (N - k)))
              rIdx (N - k),
            pc := m.pc, padded := false, halted := none,
            workMem := Function.update m.workMem (base + (N - (k + 1)))
              (if ch (r + 17) then 1 else 0),
            outMem := m.outMem }
        have hrec := ih mNext (r + 42) (rem - 42) rfl rfl hzero1
          (by dsimp only [mNext]; rw [Function.update_self])
          (by dsimp only [mNext]; rw [Function.update_of_ne hd12.symm, Function.update_of_ne hd24,
            Function.update_of_ne hd25, Function.update_of_ne h2.2, hbd])
          (by dsimp only [mNext]; rw [Function.update_of_ne hd13.symm,
            Function.update_of_ne hd34, Function.update_of_ne hd35,
            Function.update_of_ne h3.2, hone])
          (by dsimp only [mNext]; rw [Function.update_of_ne hd14.symm, Function.update_self])
          (by omega) (by omega) hpc
        dsimp only [mNext] at hrec
        rw [show r + 36 + 6 = r + 42 by omega, show rem - 36 - 6 = rem - 42 by omega, hrec]
        have hiff : (∀ pos < 42 * k + 12, (∀ j < k, pos ≠ 17 + 42 * j) →
              ch (r + 42 + pos) = false) ↔
            (∀ pos < 42 * (k + 1) + 12, (∀ j < k + 1, pos ≠ 17 + 42 * j) →
              ch (r + pos) = false) := by
          constructor
          · intro H pos hpos hj
            by_cases h12' : pos < 12
            · exact hpre pos h12'
            · by_cases h42' : pos < 42
              · exact hmid pos (by omega) h42' (by simpa using hj 0 (Nat.zero_lt_succ _))
              · have hpos' : pos - 42 < 42 * k + 12 := by omega
                have hj' : ∀ j < k, pos - 42 ≠ 17 + 42 * j := fun j hj0 => by
                  have h := hj (j + 1) (by omega); omega
                have h := H (pos - 42) hpos' hj'
                rwa [show r + 42 + (pos - 42) = r + pos by omega] at h
          · intro H pos hpos hj
            have h := H (42 + pos) (by omega) fun j hj0 => by
              cases j with
              | zero => omega
              | succ j' => have := hj j' (by omega); omega
            rwa [← Nat.add_assoc] at h
        by_cases hc : ∀ pos < 42 * k + 12, (∀ j < k, pos ≠ 17 + 42 * j) →
            ch (r + 42 + pos) = false
        · rw [if_pos hc, if_pos (hiff.mp hc)]
          congr 2
          · rw [SeqMachine.mk.injEq]
            refine ⟨?_, rfl, rfl, rfl, ?_, rfl⟩
            · funext reg
              by_cases hr_tmp : reg = rTmpReg
              · simp [hr_tmp]
              · by_cases hr_idx : reg = rIdx
                · simp [hr_idx]
                · by_cases hr_addr : reg = rAddr
                  · simp [hr_addr]
                  · by_cases hr_val : reg = rVal
                    · subst hr_val
                      simp only [hr_tmp, hr_idx, hr_addr, ↓reduceIte]
                      rw [Function.update_of_ne hd15.symm, Function.update_of_ne hd45.symm,
                        Function.update_self]
                      cases k with
                      | zero =>
                        rw [if_pos rfl, if_neg (by omega : ¬ (0 + 1 : ℕ) = 0)]
                      | succ k' =>
                        rw [if_neg (by omega : ¬ k' + 1 = 0),
                          if_neg (by omega : ¬ k' + 1 + 1 = 0),
                          show k' + 1 - 1 = k' by omega,
                          show k' + 1 + 1 - 1 = k' + 1 by omega, Nat.mul_add,
                          show r + 42 + 17 + 42 * k' = r + 17 + (42 * k' + 42 * 1) by omega]
                    · simp only [hr_tmp, hr_idx, hr_addr, hr_val, ↓reduceIte]
                      rw [Function.update_of_ne hr_idx, Function.update_of_ne hr_addr,
                        Function.update_of_ne hr_val, Function.update_of_ne hr_tmp]
            · funext a
              by_cases ha : base + (N - (k + 1)) ≤ a ∧ a < base + N
              · rw [dif_pos ha]
                by_cases ha0 : a = base + (N - (k + 1))
                · subst ha0
                  have hnot : ¬ (base + (N - k) ≤ base + (N - (k + 1)) ∧
                      base + (N - (k + 1)) < base + N) := by omega
                  rw [dif_neg hnot, Function.update_self]
                  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
                · have ha' : base + (N - k) ≤ a ∧ a < base + N := by omega
                  rw [dif_pos ha']
                  have hsub : a - (base + (N - (k + 1))) = a - (base + (N - k)) + 1 := by omega
                  rw [hsub, Nat.mul_add,
                    show r + 42 + 17 + 42 * (a - (base + (N - k))) =
                      r + 17 + (42 * (a - (base + (N - k))) + 42 * 1) by omega]
              · rw [dif_neg ha]
                have ha' : ¬ (base + (N - k) ≤ a ∧ a < base + N) := by omega
                rw [dif_neg ha']
                  ; rw [Function.update_of_ne (by omega)]
          · omega
          · omega
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
      · have hnot_all : ¬ (∀ pos < 42 * (k + 1) + 12, (∀ j < k + 1, pos ≠ 17 + 42 * j) →
            ch (r + pos) = false) := by
          intro H; apply hmid; intro d hd1 hd2 hne17
          exact H d (by omega) fun j hj => by
            cases j with
            | zero => simpa using hne17
            | succ j' => omega
        rw [if_neg hnot_all]
        -- Must fail inside `body` or at loop-back check (`hmid` violated):
        -- Use `evalRStmt_progress` / contradiction if `evalRStmt` returned `some`!
        by_contra hne_none
        have hbody_no_halt : ∀ om, evalRStmt w R A u Dc ch body
            { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
            (r + 12) (rem - 12) ≠ some (.halted om) := by
          intro om h
          dsimp only [body, rSeqList] at h
          rw [evalRStmt_seq] at h
          cases h1 : evalRStmt w R A u Dc ch (rChoice rVal)
              { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
              (r + 12) (rem - 12) with
          | none => rw [h1] at h; cases h
          | some o1 =>
            rw [h1] at h
            cases o1 with
            | halted om1 => exact evalRStmt_single_ne_halted (by decide) h1
            | exited m1 r1 rem1 =>
              dsimp only at h
              rw [evalRStmt_seq] at h
              cases h2 : evalRStmt w R A u Dc ch (rStoreWork rVal rAddr) m1 r1 rem1 with
              | none => rw [h2] at h; cases h
              | some o2 =>
                rw [h2] at h
                cases o2 with
                | halted om2 => exact evalRStmt_single_ne_halted (by decide) h2
                | exited m2 r2 rem2 =>
                  dsimp only at h
                  rw [evalRStmt_seq] at h
                  cases h3 : evalRStmt w R A u Dc ch (rAdd rAddr rAddr rOne) m2 r2 rem2 with
                  | none => rw [h3] at h; cases h
                  | some o3 =>
                    rw [h3] at h
                    cases o3 with
                    | halted om3 => exact evalRStmt_single_ne_halted (by decide) h3
                    | exited m3 r3 rem3 =>
                      dsimp only at h
                      exact evalRStmt_single_ne_halted (by decide) h
        cases hevB : evalRStmt w R A u Dc ch body
            { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
            (r + 12) (rem - 12) with
        | none => rw [hevB] at hne_none; exact absurd rfl hne_none
        | some outB =>
          cases outB with
          | halted om => exact absurd hevB (hbody_no_halt om)
          | exited m1 r1 rem1 =>
            have hloop_tail : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false := by
              rw [hevB] at hne_none
              dsimp only at hne_none
              by_cases hbad1 : rem1 < 6 ∨ m1.padded = true ∨ m1.halted.isSome = true ∨
                  m1.regs rZeroReg ≠ 0 ∨ rem < rem1 + 12
              · rw [if_pos hbad1] at hne_none; exact absurd rfl hne_none
              · rw [if_neg hbad1] at hne_none
                by_cases hch1 : ch r1 = false ∧ ch (r1 + 1) = false ∧ ch (r1 + 2) = false ∧
                    ch (r1 + 3) = false ∧ ch (r1 + 4) = false ∧ ch (r1 + 5) = false
                · exact hch1
                · rw [if_neg hch1] at hne_none; exact absurd rfl hne_none
            dsimp only [body, rSeqList] at hevB
            rw [evalRStmt_seq] at hevB
            cases h1s : evalRStmt w R A u Dc ch (rChoice rVal)
                { m with regs := Function.update m.regs rTmpReg 1, pc := m.pc + 10 }
                (r + 12) (rem - 12) with
            | none => rw [h1s] at hevB; cases hevB
            | some o1 =>
              rw [h1s] at hevB
              cases o1 with
              | halted _ => cases hevB
              | exited m_a r_a rem_a =>
                dsimp only at hevB
                have hc1 : ∀ d < 5, ch (r + 12 + d) = false := by
                  unfold rChoice evalRStmt at h1s
                  by_cases h6 : rem - 12 < 6
                  · rw [if_pos h6] at h1s; cases h1s
                  · rw [if_neg h6] at h1s
                    by_cases hc5 : ch (r + 12) = false ∧ ch (r + 12 + 1) = false ∧
                        ch (r + 12 + 2) = false ∧ ch (r + 12 + 3) = false ∧
                        ch (r + 12 + 4) = false
                    · intro d hd
                      match d with
                      | 0 => simpa using hc5.1
                      | 1 => exact hc5.2.1
                      | 2 => exact hc5.2.2.1
                      | 3 => exact hc5.2.2.2.1
                      | 4 => exact hc5.2.2.2.2
                      | _ + 5 => omega
                    · rw [if_neg hc5] at h1s; cases h1s
                have ha_step : r_a = r + 18 ∧ rem_a = rem - 18 := by
                  unfold rChoice evalRStmt at h1s
                  by_cases h6 : rem - 12 < 6
                  · rw [if_pos h6] at h1s; cases h1s
                  · rw [if_neg h6] at h1s
                    by_cases hc5 : ch (r + 12) = false ∧ ch (r + 12 + 1) = false ∧
                        ch (r + 12 + 2) = false ∧ ch (r + 12 + 3) = false ∧
                        ch (r + 12 + 4) = false
                    · rw [if_pos hc5] at h1s
                      cases hex : execSingleOp w R A u Dc .choice rVal 0 0 0
                          (ch (r + 12 + 5)) _ with
                      | none => rw [hex] at h1s; cases h1s
                      | some mx =>
                        rw [hex] at h1s; dsimp only at h1s
                        have hmpx : mx.padded = false :=
                          execSingleOp_padded_false (by decide) hex
                        simp only [hmpx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                          ROutcome.exited.injEq] at h1s
                        rcases h1s with ⟨_, rfl, rfl⟩; omega
                    · rw [if_neg hc5] at h1s; cases h1s
                have htailCF : (rSeqList [rStoreWork rVal rAddr, rAdd rAddr rAddr rOne,
                    rAdd rIdx rIdx rOne]).ChoiceFree := by
                  apply rSeqList_choiceFree; intro s hs
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl | rfl
                  · exact (by decide : RAMOpcode.storeWork ≠ RAMOpcode.choice)
                  · exact (by decide : RAMOpcode.add ≠ RAMOpcode.choice)
                  · exact (by decide : RAMOpcode.add ≠ RAMOpcode.choice)
                have htail_ch := evalRStmt_choiceFree_forces_false w R A u Dc ch rem_a
                  (rSeqList [rStoreWork rVal rAddr, rAdd rAddr rAddr rOne, rAdd rIdx rIdx rOne])
                  m_a r_a (.exited m1 r1 rem1) htailCF hevB
                have hr_rem : r1 = r + 36 ∧ rem1 = rem - 36 := by
                  rw [ha_step.1, ha_step.2] at hevB
                  rw [evalRStmt_seq] at hevB
                  cases hs2 : evalRStmt w R A u Dc ch (rStoreWork rVal rAddr) m_a
                      (r + 18) (rem - 18) with
                  | none => rw [hs2] at hevB; cases hevB
                  | some o2 =>
                    rw [hs2] at hevB; cases o2 with
                    | halted _ => cases hevB
                    | exited m_b r_b rem_b =>
                      dsimp only at hevB
                      have h2_step : r_b = r + 24 ∧ rem_b = rem - 24 := by
                        unfold rStoreWork evalRStmt at hs2
                        by_cases h6 : rem - 18 < 6
                        · rw [if_pos h6] at hs2; cases hs2
                        · rw [if_neg h6] at hs2
                          by_cases hc5 : ch (r + 18) = false ∧ ch (r + 18 + 1) = false ∧
                              ch (r + 18 + 2) = false ∧ ch (r + 18 + 3) = false ∧
                              ch (r + 18 + 4) = false
                          · rw [if_pos hc5] at hs2
                            cases hex : execSingleOp w R A u Dc .storeWork _ _ _ _ _ _ with
                            | none => rw [hex] at hs2; cases hs2
                            | some mx =>
                              rw [hex] at hs2; dsimp only at hs2
                              have hmpx : mx.padded = false :=
                                execSingleOp_padded_false (by decide) hex
                              simp only [hmpx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                                ROutcome.exited.injEq] at hs2
                              rcases hs2 with ⟨_, rfl, rfl⟩; omega
                          · rw [if_neg hc5] at hs2; cases hs2
                      rw [evalRStmt_seq, h2_step.1, h2_step.2] at hevB
                      cases hs3 : evalRStmt w R A u Dc ch (rAdd rAddr rAddr rOne) m_b
                          (r + 24) (rem - 24) with
                      | none => rw [hs3] at hevB; cases hevB
                      | some o3 =>
                        rw [hs3] at hevB; cases o3 with
                        | halted _ => cases hevB
                        | exited m_c r_c rem_c =>
                          dsimp only at hevB
                          have h3_step : r_c = r + 30 ∧ rem_c = rem - 30 := by
                            unfold rAdd evalRStmt at hs3
                            by_cases h6 : rem - 24 < 6
                            · rw [if_pos h6] at hs3; cases hs3
                            · rw [if_neg h6] at hs3
                              by_cases hc5 : ch (r + 24) = false ∧ ch (r + 24 + 1) = false ∧
                                  ch (r + 24 + 2) = false ∧ ch (r + 24 + 3) = false ∧
                                  ch (r + 24 + 4) = false
                              · rw [if_pos hc5] at hs3
                                cases hex : execSingleOp w R A u Dc .add _ _ _ _ _ _ with
                                | none => rw [hex] at hs3; cases hs3
                                | some mx =>
                                  rw [hex] at hs3; dsimp only at hs3
                                  have hmpx : mx.padded = false :=
                                    execSingleOp_padded_false (by decide) hex
                                  simp only [hmpx, Bool.false_eq_true, ↓reduceIte,
                                    Option.some.injEq, ROutcome.exited.injEq] at hs3
                                  rcases hs3 with ⟨_, rfl, rfl⟩; omega
                              · rw [if_neg hc5] at hs3; cases hs3
                          rw [h3_step.1, h3_step.2] at hevB
                          unfold rAdd evalRStmt at hevB
                          by_cases h6 : rem - 30 < 6
                          · rw [if_pos h6] at hevB; cases hevB
                          · rw [if_neg h6] at hevB
                            by_cases hc5 : ch (r + 30) = false ∧ ch (r + 30 + 1) = false ∧
                                ch (r + 30 + 2) = false ∧ ch (r + 30 + 3) = false ∧
                                ch (r + 30 + 4) = false
                            · rw [if_pos hc5] at hevB
                              cases hex : execSingleOp w R A u Dc .add _ _ _ _ _ _ with
                              | none => rw [hex] at hevB; cases hevB
                              | some mx =>
                                rw [hex] at hevB; dsimp only at hevB
                                have hmpx : mx.padded = false :=
                                  execSingleOp_padded_false (by decide) hex
                                simp only [hmpx, Bool.false_eq_true, ↓reduceIte,
                                  Option.some.injEq, ROutcome.exited.injEq] at hevB
                                rcases hevB with ⟨_, rfl, rfl⟩; omega
                            · rw [if_neg hc5] at hevB; cases hevB
                apply hmid
                intro d hd1 hd2 hne17
                by_cases hd17 : d < 17
                · have hc := hc1 (d - 12) (by omega)
                  rwa [show r + 12 + (d - 12) = r + d by omega] at hc
                · by_cases hd36 : d < 36
                  · have hc := htail_ch (d - 18) (by omega)
                    rwa [ha_step.1, show r + 18 + (d - 18) = r + d by omega] at hc
                  · have hc : ch (r + 36 + (d - 36)) = false := by
                      rw [← hr_rem.1]
                      match h36 : d - 36 with
                      | 0 => simpa [h36] using hloop_tail.1
                      | 1 => simpa [h36] using hloop_tail.2.1
                      | 2 => simpa [h36] using hloop_tail.2.2.1
                      | 3 => simpa [h36] using hloop_tail.2.2.2.1
                      | 4 => simpa [h36] using hloop_tail.2.2.2.2.1
                      | 5 => simpa [h36] using hloop_tail.2.2.2.2.2
                      | _ + 6 => omega
                    rwa [show r + 36 + (d - 36) = r + d by omega] at hc
    · have hnotc : ¬ (ch r = false ∧ ch (r + 1) = false ∧ ch (r + 2) = false ∧
          ch (r + 3) = false ∧ ch (r + 4) = false ∧ ch (r + 5) = false ∧
          ch (r + 6) = false ∧ ch (r + 7) = false ∧ ch (r + 8) = false ∧
          ch (r + 9) = false ∧ ch (r + 10) = false ∧ ch (r + 11) = false) := by
        intro h; apply hpre; intro pos hpos
        match pos with
        | 0 => simpa using h.1 | 1 => exact h.2.1 | 2 => exact h.2.2.1
        | 3 => exact h.2.2.2.1 | 4 => exact h.2.2.2.2.1 | 5 => exact h.2.2.2.2.2.1
        | 6 => exact h.2.2.2.2.2.2.1 | 7 => exact h.2.2.2.2.2.2.2.1
        | 8 => exact h.2.2.2.2.2.2.2.2.1 | 9 => exact h.2.2.2.2.2.2.2.2.2.1
        | 10 => exact h.2.2.2.2.2.2.2.2.2.2.1 | 11 => exact h.2.2.2.2.2.2.2.2.2.2.2
        | _ + 12 => omega
      have hnot_all : ¬ (∀ pos < 42 * (k + 1) + 12, (∀ j < k + 1, pos ≠ 17 + 42 * j) →
            ch (r + pos) = false) := by
        intro H; apply hpre; intro pos hpos; exact H pos (by omega) (fun j _ => by omega)
      rw [if_neg hnotc, if_neg hnot_all]

private lemma evalRStmt_rImm_ch_false {w R A u : ℕ} {Dc : ℕ → ℕ} {ch : ℕ → Bool}
    {rx : Fin 16} {v : ℕ} {m0 : SeqMachine} {r0 rem0 : ℕ} {out : ROutcome}
    (h : evalRStmt w R A u Dc ch (rImm rx v) m0 r0 rem0 = some out) :
    ∀ d < 6, ch (r0 + d) = false := by
  unfold rImm evalRStmt at h
  by_cases h6 : rem0 < 6
  · rw [if_pos h6] at h; cases h
  · rw [if_neg h6] at h
    by_cases hc5 : ch r0 = false ∧ ch (r0 + 1) = false ∧ ch (r0 + 2) = false ∧
        ch (r0 + 3) = false ∧ ch (r0 + 4) = false
    · rw [if_pos hc5] at h
      cases hex : execSingleOp w R A u Dc .loadImm rx 0 0 v (ch (r0 + 5)) m0 with
      | none => rw [hex] at h; cases h
      | some _ =>
        have hc5f := execSingleOp_choiceFree_false (op := .loadImm) (by decide) hex
        intro d hd
        match d with
        | 0 => simpa using hc5.1
        | 1 => exact hc5.2.1
        | 2 => exact hc5.2.2.1
        | 3 => exact hc5.2.2.2.1
        | 4 => exact hc5.2.2.2.2
        | 5 => exact hc5f
        | _ + 6 => omega
    · rw [if_neg hc5] at h; cases h

lemma evalRStmt_rCollectChoices (w R A u : ℕ) (Dc : ℕ → ℕ) (ch : ℕ → Bool)
    (N base : ℕ) (rIdx rBound rAddr rVal rOne : Fin 16)
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg)
    (hd12 : rIdx ≠ rBound) (hd13 : rIdx ≠ rOne) (hd14 : rIdx ≠ rAddr) (hd15 : rIdx ≠ rVal)
    (hd23 : rBound ≠ rOne) (hd24 : rBound ≠ rAddr) (hd25 : rBound ≠ rVal)
    (hd34 : rOne ≠ rAddr) (hd35 : rOne ≠ rVal) (hd45 : rAddr ≠ rVal)
    (hw : 2 ≤ w) (hN : N < 2 ^ w) (hBase : base + N < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hrem : 42 * N + 36 ≤ rem)
    (hpc : m.pc + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc ch (rCollectChoices N base rIdx rBound rAddr rVal rOne) m r rem =
      if ∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) → ch (r + pos) = false then
        some (.exited
          { regs := fun reg =>
              if reg = rTmpReg then 0
              else if reg = rIdx then N
              else if reg = rBound then N
              else if reg = rOne then 1
              else if reg = rAddr then base + N
              else if reg = rVal then
                if N = 0 then m.regs rVal else if ch (r + 41 + 42 * (N - 1)) then 1 else 0
              else m.regs reg,
            pc := m.pc + 5 * (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount,
            padded := false,
            halted := none,
            workMem := fun a =>
              if base ≤ a ∧ a < base + N then
                if ch (r + 41 + 42 * (a - base)) then 1 else 0
              else m.workMem a,
            outMem := m.outMem }
          (r + 42 * N + 36) (rem - (42 * N + 36)))
      else none := by
  set loop := RStmt.whileLt rIdx rBound
    (rSeqList [rChoice rVal, rStoreWork rVal rAddr, rAdd rAddr rAddr rOne, rAdd rIdx rIdx rOne])
  have h2w_gt1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hmaskN : ramWordMask w N = N := Nat.mod_eq_of_lt hN
  have hmask1 : ramWordMask w 1 = 1 := Nat.mod_eq_of_lt h2w_gt1
  have hmaskB : ramWordMask w base = base := Nat.mod_eq_of_lt (by omega)
  have hmask0 : ramWordMask w 0 = 0 := by simp [ramWordMask]
  have hpc_ic : (rCollectChoices N base rIdx rBound rAddr rVal rOne).instrCount =
      4 + loop.instrCount := by
    simp [rCollectChoices, rSeqList, loop, rImm, rChoice, rStoreWork, rAdd, RStmt.instrCount]
  dsimp only [rCollectChoices, rSeqList, rImm]
  by_cases hpre : ∀ pos < 24, ch (r + pos) = false
  · have h6_0 : ∀ d < 6, ch (r + d) = false := fun d hd => hpre d (by omega)
    have h6_1 : ∀ d < 6, ch (r + 6 + d) = false := fun d hd => by
      rw [Nat.add_assoc]; exact hpre (6 + d) (by omega)
    have h6_2 : ∀ d < 6, ch (r + 12 + d) = false := fun d hd => by
      rw [Nat.add_assoc]; exact hpre (12 + d) (by omega)
    have h6_3 : ∀ d < 6, ch (r + 18 + d) = false := fun d hd => by
      rw [Nat.add_assoc]; exact hpre (18 + d) (by omega)
    rw [evalRStmt_seq,
      evalRStmt_nonctrl w R A u Dc ch (op := .loadImm) ⟨by decide, by decide, by decide, by decide⟩
        rIdx 0 0 0 m r rem hp hh (by omega) h6_0]
    simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
      hmask0, show m.pc + 5 < 2 ^ w by omega]
    rw [evalRStmt_seq,
      evalRStmt_nonctrl w R A u Dc ch (op := .loadImm) ⟨by decide, by decide, by decide, by decide⟩
        rBound 0 0 N _ (r + 6) (rem - 6) rfl rfl (by omega) h6_1]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      hmaskN, show m.pc + 5 + 5 < 2 ^ w by omega]
    rw [evalRStmt_seq, show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega,
      evalRStmt_nonctrl w R A u Dc ch (op := .loadImm) ⟨by decide, by decide, by decide, by decide⟩
        rOne 0 0 1 _ (r + 12) (rem - 12) rfl rfl (by omega) h6_2]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      hmask1, show m.pc + 5 + 5 + 5 < 2 ^ w by omega]
    rw [evalRStmt_seq, show r + 12 + 6 = r + 18 by omega, show rem - 12 - 6 = rem - 18 by omega,
      evalRStmt_nonctrl w R A u Dc ch (op := .loadImm) ⟨by decide, by decide, by decide, by decide⟩
        rAddr 0 0 base _ (r + 18) (rem - 18) rfl rfl (by omega) h6_3]
    simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
      hmaskB, show m.pc + 5 + 5 + 5 + 5 < 2 ^ w by omega]
    let m4 : SeqMachine :=
      { regs := Function.update (Function.update (Function.update (Function.update m.regs rIdx 0)
          rBound N) rOne 1) rAddr base,
        pc := m.pc + 20, padded := false, halted := none,
        workMem := m.workMem, outMem := m.outMem }
    have hm4_zero : m4.regs rZeroReg = 0 := by
      simp only [m4, Function.update_of_ne h4.1.symm, Function.update_of_ne h3.1.symm,
        Function.update_of_ne h2.1.symm, Function.update_of_ne h1.1.symm, hz]
    have hloop := evalRStmt_rCollectChoices_loop w R A u Dc ch N base rIdx rBound rAddr rVal rOne
      h1 h2 h3 h4 h5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hw hN hBase N
      m4 (r + 24) (rem - 24) rfl rfl hm4_zero
      (by simp only [m4]; rw [Function.update_of_ne hd14, Function.update_of_ne hd13,
        Function.update_of_ne hd12, Function.update_self, Nat.sub_self])
      (by simp only [m4]; rw [Function.update_of_ne hd24, Function.update_of_ne hd23,
        Function.update_self])
      (by simp only [m4]; rw [Function.update_of_ne hd34, Function.update_self])
      (by simp only [m4]; rw [Function.update_self, Nat.sub_self, Nat.add_zero])
      le_rfl (by omega)
      (by change m.pc + 20 + 5 * loop.instrCount < 2 ^ w; rw [hpc_ic, Nat.mul_add] at hpc; omega)
    dsimp only [m4, rSeqList] at hloop
    rw [show r + 18 + 6 = r + 24 by omega,
      show rem - 18 - 6 = rem - 24 by omega,
      show m.pc + 5 + 5 + 5 + 5 = m.pc + 20 by omega]
    rw [hloop]
    have hiff : (∀ pos < 42 * N + 12, (∀ j < N, pos ≠ 17 + 42 * j) →
          ch (r + 24 + pos) = false) ↔
        (∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) → ch (r + pos) = false) := by
      constructor
      · intro H pos hpos hj
        by_cases hp24 : pos < 24
        · exact hpre pos hp24
        · have h := H (pos - 24) (by omega) fun j hj0 => by
            have := hj j hj0; omega
          rwa [show r + 24 + (pos - 24) = r + pos by omega] at h
      · intro H pos hpos hj
        have h := H (24 + pos) (by omega) fun j hj0 => by
          have := hj j hj0; omega
        rwa [← Nat.add_assoc] at h
    by_cases hloopC : ∀ pos < 42 * N + 12, (∀ j < N, pos ≠ 17 + 42 * j) →
        ch (r + 24 + pos) = false
    · rw [if_pos hloopC, if_pos (hiff.mp hloopC)]
      rw [Option.some.injEq, ROutcome.exited.injEq, SeqMachine.mk.injEq]
      refine ⟨⟨?_, ?_, rfl, rfl, ?_, rfl⟩, by omega, by omega⟩
      · funext reg
        by_cases hr_tmp : reg = rTmpReg
        · subst hr_tmp; rw [if_pos rfl, if_pos rfl]
        · by_cases hr_idx : reg = rIdx
          · subst hr_idx
            rw [if_neg h1.2, if_pos rfl, if_neg h1.2, if_pos rfl]
          · by_cases hr_bd : reg = rBound
            · subst hr_bd
              rw [if_neg h2.2, if_neg hd12.symm, if_neg hd24, if_neg hd25,
                if_neg h2.2, if_neg hd12.symm, if_pos rfl,
                Function.update_of_ne hd24, Function.update_of_ne hd23, Function.update_self]
            · by_cases hr_one : reg = rOne
              · subst hr_one
                rw [if_neg h3.2, if_neg hd13.symm, if_neg hd34, if_neg hd35,
                  if_neg h3.2, if_neg hd13.symm, if_neg hd23.symm, if_pos rfl,
                  Function.update_of_ne hd34, Function.update_self]
              · by_cases hr_addr : reg = rAddr
                · subst hr_addr
                  rw [if_neg h4.2, if_neg hd14.symm, if_pos rfl,
                    if_neg h4.2, if_neg hd14.symm, if_neg hd24.symm, if_neg hd34.symm,
                    if_pos rfl]
                · by_cases hr_val : reg = rVal
                  · subst hr_val
                    rw [if_neg h5.2, if_neg hd15.symm, if_neg hd45.symm, if_pos rfl,
                      if_neg h5.2, if_neg hd15.symm, if_neg hd25.symm, if_neg hd35.symm,
                      if_neg hd45.symm, if_pos rfl]
                    cases N with
                    | zero =>
                      rw [if_pos rfl, if_pos rfl, Function.update_of_ne hd45.symm,
                        Function.update_of_ne hd35.symm, Function.update_of_ne hd25.symm,
                        Function.update_of_ne hd15.symm]
                    | succ N' =>
                      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                  · rw [if_neg hr_tmp, if_neg hr_idx, if_neg hr_addr, if_neg hr_val,
                      if_neg hr_tmp, if_neg hr_idx, if_neg hr_bd, if_neg hr_one,
                      if_neg hr_addr, if_neg hr_val, Function.update_of_ne hr_addr,
                      Function.update_of_ne hr_one, Function.update_of_ne hr_bd,
                      Function.update_of_ne hr_idx]
      · simp only [RStmt.instrCount]; omega
      · funext a
        simp [Nat.add_assoc]
    · rw [if_neg hloopC, if_neg (fun h => hloopC (hiff.mpr h))]
  · have hnot_all : ¬ (∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) →
        ch (r + pos) = false) := by
      intro H; apply hpre; intro pos hp24; exact H pos (by omega) (fun j _ => by omega)
    rw [if_neg hnot_all]
    -- One of the 4 initial `rImm` statements sees a `true` bit in `ch` and returns `none`:
    by_cases h0 : ∀ d < 6, ch (r + d) = false
    · rw [evalRStmt_seq,
        evalRStmt_nonctrl w R A u Dc ch (op := .loadImm)
          ⟨by decide, by decide, by decide, by decide⟩ rIdx 0 0 0 m r rem hp hh (by omega) h0]
      simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
        hmask0, show m.pc + 5 < 2 ^ w by omega]
      by_cases h1c : ∀ d < 6, ch (r + 6 + d) = false
      · rw [evalRStmt_seq,
          evalRStmt_nonctrl w R A u Dc ch (op := .loadImm)
            ⟨by decide, by decide, by decide, by decide⟩ rBound 0 0 N _ (r + 6) (rem - 6)
            rfl rfl (by omega) h1c]
        simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
          hmaskN, show m.pc + 5 + 5 < 2 ^ w by omega]
        by_cases h2c : ∀ d < 6, ch (r + 12 + d) = false
        · rw [evalRStmt_seq, show r + 6 + 6 = r + 12 by omega,
            show rem - 6 - 6 = rem - 12 by omega,
            evalRStmt_nonctrl w R A u Dc ch (op := .loadImm)
              ⟨by decide, by decide, by decide, by decide⟩ rOne 0 0 1 _ (r + 12) (rem - 12)
              rfl rfl (by omega) h2c]
          simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
            hmask1, show m.pc + 5 + 5 + 5 < 2 ^ w by omega]
          have h3c : ¬ ∀ d < 6, ch (r + 18 + d) = false := by
            intro H; apply hpre; intro pos hp24
            by_cases p6 : pos < 6
            · exact h0 pos p6
            · by_cases p12 : pos < 12
              · have := h1c (pos - 6) (by omega)
                rwa [show r + 6 + (pos - 6) = r + pos by omega] at this
              · by_cases p18 : pos < 18
                · have := h2c (pos - 12) (by omega)
                  rwa [show r + 12 + (pos - 12) = r + pos by omega] at this
                · have := H (pos - 18) (by omega)
                  rwa [show r + 18 + (pos - 18) = r + pos by omega] at this
          rw [evalRStmt_seq, show r + 12 + 6 = r + 18 by omega,
            show rem - 12 - 6 = rem - 18 by omega]
          cases hst : evalRStmt w R A u Dc ch (.single .loadImm rAddr 0 0 base) _
              (r + 18) (rem - 18) with
          | none => rfl
          | some _ => exfalso; exact h3c (evalRStmt_rImm_ch_false hst)
        · rw [evalRStmt_seq, show r + 6 + 6 = r + 12 by omega,
            show rem - 6 - 6 = rem - 12 by omega]
          cases hst : evalRStmt w R A u Dc ch (.single .loadImm rOne 0 0 1) _
              (r + 12) (rem - 12) with
          | none => rfl
          | some _ => exfalso; exact h2c (evalRStmt_rImm_ch_false hst)
      · rw [evalRStmt_seq]
        cases hst : evalRStmt w R A u Dc ch (.single .loadImm rBound 0 0 N) _
            (r + 6) (rem - 6) with
        | none => rfl
        | some _ => exfalso; exact h1c (evalRStmt_rImm_ch_false hst)
    · rw [evalRStmt_seq]
      cases hst : evalRStmt w R A u Dc ch (.single .loadImm rIdx 0 0 0) m r rem with
      | none => rfl
      | some _ => exfalso; exact h0 (evalRStmt_rImm_ch_false hst)

/-- Collapsing `diagProgWrapper (.seq (rCollectChoices N base ...) sTail)` over `ch` down to an
exact sum over `b : Fin N → Bool` evaluated on `ChoiceFree` `sTail` with `fun _ => false`. -/
theorem sum_runRAMSeq_diagProgWrapper_collectChoices_eq
    (qOracle : (k : ℕ) → (Fin k → Bool) → Bool)
    (w R A u k N base : ℕ) (Dc : Fin (R * A) → ℕ)
    (rIdx rBound rAddr rVal rOne : Fin 16) (sTail : RStmt)
    (h1 : rIdx ≠ rZeroReg ∧ rIdx ≠ rTmpReg) (h2 : rBound ≠ rZeroReg ∧ rBound ≠ rTmpReg)
    (h3 : rOne ≠ rZeroReg ∧ rOne ≠ rTmpReg) (h4 : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (h5 : rVal ≠ rZeroReg ∧ rVal ≠ rTmpReg) (hrVal0 : rVal ≠ 0)
    (hd12 : rIdx ≠ rBound) (hd13 : rIdx ≠ rOne) (hd14 : rIdx ≠ rAddr) (hd15 : rIdx ≠ rVal)
    (hd23 : rBound ≠ rOne) (hd24 : rBound ≠ rAddr) (hd25 : rBound ≠ rVal)
    (hd34 : rOne ≠ rAddr) (hd35 : rOne ≠ rVal) (hd45 : rAddr ≠ rVal)
    (htail_safe : sTail.SafeRegs) (htail_cf : sTail.ChoiceFree)
    (hw : 2 ≤ w) (hN : N < 2 ^ w) (hBase : base + N < 2 ^ w)
    (hsteps : 48 + 42 * N ≤ ramSeqNumSteps R A u)
    (hu16 : 0 < u / 16)
    (hprog : ProgramLoaded R A 0 (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
      (compileRStmt 0 (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
        sTail))))
    (hw_pc : 5 * (diagProgWrapper (.seq (rCollectChoices N base rIdx rBound rAddr rVal rOne)
      sTail)).instrCount < 2 ^ w) :
    let col := rCollectChoices N base rIdx rBound rAddr rVal rOne
    let _branch1 := RStmt.seq col sTail
    let mAfter : (Fin N → Bool) → SeqMachine := fun b =>
      { regs := fun reg =>
          if reg = rTmpReg then 0
          else if reg = rIdx then N
          else if reg = rBound then N
          else if reg = rOne then 1
          else if reg = rAddr then base + N
          else if reg = rVal then
            if hN0 : N = 0 then 0 else if b ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0)
              Nat.one_pos⟩ then 1 else 0
          else Function.update (fun _ => 0) 0 1 reg,
        pc := 10 + 5 * col.instrCount,
        padded := false,
        halted := none,
        workMem := fun a =>
          if h : base ≤ a ∧ a < base + N then
            if b ⟨a - base, by omega⟩ then 1 else 0
          else 0,
        outMem := fun _ => 0 }
    (∑ ch : Fin (ramSeqNumSteps R A u) → Bool,
      match runRAMSeq w R A u Dc ch with
      | none => 0
      | some outMem =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0) =
    1 + ∑ b : Fin N → Bool,
      match evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
          (fun _ => false) sTail (mAfter b)
          (R * A + 48 + 42 * N) (ramSeqNumSteps R A u - (48 + 42 * N)) with
      | some (.halted outMem) =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0
      | _ => 0 := by
  intro col branch1 mAfter
  have hcol_safe : col.SafeRegs := rCollectChoices_safe h1 h2 h3 h4 h5
  have hbase_eq := sum_runRAMSeq_diagProgWrapper_eq_one_add qOracle 0 w R A u k Dc branch1
    ⟨hcol_safe, htail_safe⟩ (by omega) hu16 hprog hw_pc
  rw [hbase_eq]
  congr 1
  -- Decompose `{ ch : Fin S → Bool // ch 5 = true }` into `(Fin N → Bool) × (Rest → Bool)`:
  let S := ramSeqNumSteps R A u
  have hS_gt12 : 12 < S := by dsimp only [S]; omega
  let IsChoice : Fin S → Prop := fun p => ∃ j < N, p.val = 53 + 42 * j
  have h5_not_ch : ¬ IsChoice ⟨5, by omega⟩ := fun ⟨j, _, hj⟩ => by dsimp only at hj; omega
  let Rest := { p : Fin S // p.val ≠ 5 ∧ ¬ IsChoice p }
  have hChoice_lt : ∀ j : Fin N, 53 + 42 * j.val < S := fun j => by
    have hj : (j : ℕ) + 1 ≤ N := j.isLt
    have h42 : 42 * ((j : ℕ) + 1) ≤ 42 * N := Nat.mul_le_mul_left 42 hj
    rw [Nat.mul_add] at h42
    dsimp only [S]; omega
  let toFun : { ch : Fin S → Bool // ch ⟨5, by omega⟩ = true } →
      (Fin N → Bool) × (Rest → Bool) := fun ch =>
    (fun j => ch.1 ⟨53 + 42 * j.val, hChoice_lt j⟩, fun p => ch.1 p.1)
  let invFun : (Fin N → Bool) × (Rest → Bool) →
      { ch : Fin S → Bool // ch ⟨5, by omega⟩ = true } := fun ⟨b, rfn⟩ =>
    ⟨fun p =>
      if hp5 : p.val = 5 then true
      else if hpc : IsChoice p then
        let j := (p.val - 53) / 42
        if hj : j < N then b ⟨j, hj⟩ else false
      else rfn ⟨p, hp5, hpc⟩,
      by simp⟩
  let hEquiv : { ch : Fin S → Bool // ch ⟨5, by omega⟩ = true } ≃
      (Fin N → Bool) × (Rest → Bool) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨ch, hc5⟩ => by
        ext p
        dsimp only [toFun, invFun]
        split_ifs with hp5 hpc hj
        · have hp_eq : p = ⟨5, by omega⟩ := Fin.ext hp5
          rw [hp_eq, hc5]
        · rcases hpc with ⟨j0, hj0, hpeq⟩
          congr 1; apply Fin.ext; dsimp; omega
        · rcases hpc with ⟨j0, hj0, hpeq⟩
          exfalso; apply hj; omega
        · rfl
      right_inv := fun ⟨b, rfn⟩ => by
        ext x
        · simp only [toFun, invFun]
          split_ifs with h1 h2 h3
          · omega
          · congr 1; apply Fin.ext; dsimp; omega
          · exfalso; apply h3; omega
          · exfalso; apply h2; exact ⟨x.val, x.isLt, rfl⟩
        · dsimp only [toFun, invFun]
          rw [dif_neg x.2.1, dif_neg x.2.2] }
  let termFn : { ch : Fin S → Bool // ch ⟨5, by omega⟩ = true } → ZMod 2 := fun ch =>
    if ch.1 ⟨0, by omega⟩ = false ∧ ch.1 ⟨1, by omega⟩ = false ∧
        ch.1 ⟨2, by omega⟩ = false ∧ ch.1 ⟨3, by omega⟩ = false ∧
        ch.1 ⟨4, by omega⟩ = false ∧ ch.1 ⟨6, by omega⟩ = false ∧
        ch.1 ⟨7, by omega⟩ = false ∧ ch.1 ⟨8, by omega⟩ = false ∧
        ch.1 ⟨9, by omega⟩ = false ∧ ch.1 ⟨10, by omega⟩ = false ∧
        ch.1 ⟨11, by omega⟩ = false then
      match evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
          (fun r => if hr : R * A ≤ r ∧ r - R * A < S then ch.1 ⟨r - R * A, hr.2⟩ else false)
          branch1 ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
          (R * A + 12) (S - 12) with
      | some (.halted outMem) =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0
      | _ => 0
    else 0
  have hsum_eq := Fintype.sum_equiv hEquiv termFn (fun p => termFn (invFun p))
    (fun x => by rw [show invFun (hEquiv x) = x from hEquiv.left_inv x])
  change (∑ ch, termFn ch) = _
  rw [hsum_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hr_eq : termFn (invFun (b, fun _ => false)) =
      match evalRStmt w R A u (fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0)
          (fun _ => false) sTail (mAfter b) (R * A + 48 + 42 * N) (S - (48 + 42 * N)) with
      | some (.halted outMem) =>
        ∏ i : Fin R,
          if checkJobStreamWith qOracle w k
              (fun j => if j < u / 16 then decide (outMem (i.val + R * j) % 2 = 1) else false)
              (u / 16) 0 (u / 16 + 1)
          then (1 : ZMod 2) else 0
      | _ => 0 := by
    set ch0 := invFun (b, fun _ => false)
    have hch0_hd : ch0.1 ⟨0, by omega⟩ = false ∧ ch0.1 ⟨1, by omega⟩ = false ∧
        ch0.1 ⟨2, by omega⟩ = false ∧ ch0.1 ⟨3, by omega⟩ = false ∧
        ch0.1 ⟨4, by omega⟩ = false ∧ ch0.1 ⟨6, by omega⟩ = false ∧
        ch0.1 ⟨7, by omega⟩ = false ∧ ch0.1 ⟨8, by omega⟩ = false ∧
        ch0.1 ⟨9, by omega⟩ = false ∧ ch0.1 ⟨10, by omega⟩ = false ∧
        ch0.1 ⟨11, by omega⟩ = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · dsimp only [ch0, invFun]
          rw [dif_neg (by omega), dif_neg]
          rintro ⟨j, _, hj⟩
          dsimp only at hj
          omega
    dsimp only [termFn]
    rw [if_pos hch0_hd]
    let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < S then ch0.1 ⟨r - R * A, hr.2⟩ else false
    have hcol_pc : 10 + 5 * col.instrCount < 2 ^ w := by
      have hdw : (diagProgWrapper (col.seq sTail)).instrCount =
          5 + (col.instrCount + sTail.instrCount) := by
        simp [diagProgWrapper, rChoice, rAccept, rReject, rSeqList, RStmt.instrCount]; omega
      change 5 * (diagProgWrapper (col.seq sTail)).instrCount < 2 ^ w at hw_pc
      omega
    have hcol_ev := evalRStmt_rCollectChoices w R A u DcNat chNat N base rIdx rBound rAddr rVal rOne
      h1 h2 h3 h4 h5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hw hN hBase
      ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
      (R * A + 12) (S - 12) rfl rfl
      (by dsimp only; rw [Function.update_of_ne (by decide : rZeroReg ≠ 0)])
      (by dsimp only [S]; omega) hcol_pc
    have hcol_zero : ∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) →
        chNat (R * A + 12 + pos) = false := by
      intro pos hpos hj
      dsimp only [chNat]
      have hr : R * A ≤ R * A + 12 + pos ∧ (R * A + 12 + pos) - R * A < S := by
        dsimp only [S]; omega
      rw [dif_pos hr]
      dsimp only [ch0, invFun]
      rw [dif_neg (by omega), dif_neg]
      rintro ⟨j0, hj0, hpeq⟩
      dsimp only at hpeq
      have hpeq' : 12 + pos = 53 + 42 * j0 := by
        simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using hpeq
      exact hj j0 hj0 (by omega)
    rw [if_pos hcol_zero] at hcol_ev
    have hm_eq :
        { regs := fun reg =>
            if reg = rTmpReg then 0
            else if reg = rIdx then N
            else if reg = rBound then N
            else if reg = rOne then 1
            else if reg = rAddr then base + N
            else if reg = rVal then
              if N = 0 then Function.update (fun _ => 0) 0 1 rVal
              else if chNat (R * A + 12 + 41 + 42 * (N - 1)) then 1 else 0
            else Function.update (fun _ => 0) 0 1 reg,
          pc := 10 + 5 * col.instrCount,
          padded := false,
          halted := none,
          workMem := fun a =>
            if base ≤ a ∧ a < base + N then
              if chNat (R * A + 12 + 41 + 42 * (a - base)) then 1 else 0
            else 0,
          outMem := fun _ => 0 } = mAfter b := by
      dsimp only [mAfter]
      rw [SeqMachine.mk.injEq]
      refine ⟨?_, rfl, rfl, rfl, ?_, rfl⟩
      · funext reg
        by_cases hrv : reg = rVal
        · subst hrv
          simp only [h5.2, hd15.symm, hd25.symm, hd35.symm, hd45.symm, ↓reduceIte]
          by_cases hN0 : N = 0
          · rw [if_pos hN0, dif_pos hN0, Function.update_of_ne hrVal0]
          · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
            rw [if_neg hN0, dif_neg hN0]
            have hpos : chNat (R * A + 12 + 41 + 42 * (N - 1)) =
                b ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.one_pos⟩ := by
              dsimp only [chNat]
              have hr : R * A ≤ R * A + 12 + 41 + 42 * (N - 1) ∧
                  R * A + 12 + 41 + 42 * (N - 1) - R * A < S := by
                dsimp only [S]; omega
              rw [dif_pos hr]
              dsimp only [ch0, invFun]
              split_ifs with hp5 hpc hj
              · omega
              · congr 1; apply Fin.ext; dsimp; omega
              · exfalso; apply hj; omega
              · exfalso; apply hpc
                refine ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.one_pos, ?_⟩
                dsimp only; omega
            rw [hpos]
        · simp only [hrv, ↓reduceIte]
      · funext a
        by_cases ha : base ≤ a ∧ a < base + N
        · rw [if_pos ha, dif_pos ha]
          have hpos : chNat (R * A + 12 + 41 + 42 * (a - base)) = b ⟨a - base, by omega⟩ := by
            dsimp only [chNat]
            have hr : R * A ≤ R * A + 12 + 41 + 42 * (a - base) ∧
                R * A + 12 + 41 + 42 * (a - base) - R * A < S := by
              have haN : a - base + 1 ≤ N := by omega
              have h42 : 42 * (a - base + 1) ≤ 42 * N := Nat.mul_le_mul_left 42 haN
              rw [Nat.mul_add] at h42
              dsimp only [S]; omega
            rw [dif_pos hr]
            dsimp only [ch0, invFun]
            split_ifs with hp5 hpc hj
            · omega
            · congr 1; apply Fin.ext; dsimp; omega
            · exfalso; apply hj; omega
            · exfalso; apply hpc; refine ⟨a - base, by omega, ?_⟩; dsimp only; omega
          rw [hpos]
        · rw [if_neg ha, dif_neg ha]
    dsimp only [branch1]
    rw [evalRStmt_seq, hcol_ev, hm_eq]
    have hrem_eq : S - 12 - (42 * N + 36) = S - (48 + 42 * N) := by omega
    have hr_add : R * A + 12 + 42 * N + 36 = R * A + 48 + 42 * N := by omega
    rw [hrem_eq, hr_add]
    dsimp only
    have htail_congr : ∀ k < S - (48 + 42 * N), chNat (R * A + 48 + 42 * N + k) = false := by
      intro k hk
      dsimp only [chNat]
      have hr : R * A ≤ R * A + 48 + 42 * N + k ∧ R * A + 48 + 42 * N + k - R * A < S := by
        dsimp only [S]; omega
      rw [dif_pos hr]
      dsimp only [ch0, invFun]
      rw [dif_neg (by omega), dif_neg]
      rintro ⟨j0, hj0, hpeq⟩
      dsimp only at hpeq
      have h42 : 42 * (j0 + 1) ≤ 42 * N := Nat.mul_le_mul_left 42 hj0
      rw [Nat.mul_add] at h42
      have hpeq' : 48 + 42 * N + k = 53 + 42 * j0 := by
        simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using hpeq
      omega
    rw [evalRStmt_congr w R A u DcNat (S - (48 + 42 * N)) sTail chNat (fun _ => false)
      (mAfter b) (R * A + 48 + 42 * N) htail_congr]
  refine (Finset.sum_eq_single (fun _ => false) ?_
    (fun h => absurd (Finset.mem_univ _) h)).trans hr_eq
  intro rfn _ hne
  have hex : ∃ p : Rest, rfn p = true := by
    by_contra hnone; push Not at hnone
    apply hne; funext p; exact Bool.eq_false_of_not_eq_true (hnone p)
  rcases hex with ⟨p, hp⟩
  set ch := invFun (b, rfn)
  dsimp only [termFn]
  by_cases hch_hd : ch.1 ⟨0, by omega⟩ = false ∧ ch.1 ⟨1, by omega⟩ = false ∧
      ch.1 ⟨2, by omega⟩ = false ∧ ch.1 ⟨3, by omega⟩ = false ∧
      ch.1 ⟨4, by omega⟩ = false ∧ ch.1 ⟨6, by omega⟩ = false ∧
      ch.1 ⟨7, by omega⟩ = false ∧ ch.1 ⟨8, by omega⟩ = false ∧
      ch.1 ⟨9, by omega⟩ = false ∧ ch.1 ⟨10, by omega⟩ = false ∧
      ch.1 ⟨11, by omega⟩ = false
  · rw [if_pos hch_hd]
    let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
    let chNat : ℕ → Bool := fun r =>
      if hr : R * A ≤ r ∧ r - R * A < S then ch.1 ⟨r - R * A, hr.2⟩ else false
    have hch_p : ch.1 p.1 = true := by
      dsimp only [ch, invFun]
      rw [dif_neg p.2.1, dif_neg p.2.2]
      exact hp
    have hp_ge12 : 12 ≤ p.1.val := by
      by_contra hlt
      rcases hch_hd with ⟨c0, c1, c2, c3, c4, c6, c7, c8, c9, c10, c11⟩
      have chk : ∀ {j : ℕ} (hj : j < S), p.1.val = j → ch.1 ⟨j, hj⟩ = false → False :=
        fun {j} hj hpv hc => by
          have hpeq : p.1 = ⟨j, hj⟩ := Fin.ext hpv
          rw [← hpeq, hch_p] at hc; cases hc
      match hpv : p.1.val with
      | 0 => exact chk (by omega) hpv c0
      | 1 => exact chk (by omega) hpv c1
      | 2 => exact chk (by omega) hpv c2
      | 3 => exact chk (by omega) hpv c3
      | 4 => exact chk (by omega) hpv c4
      | 5 => exact p.2.1 hpv
      | 6 => exact chk (by omega) hpv c6
      | 7 => exact chk (by omega) hpv c7
      | 8 => exact chk (by omega) hpv c8
      | 9 => exact chk (by omega) hpv c9
      | 10 => exact chk (by omega) hpv c10
      | 11 => exact chk (by omega) hpv c11
      | _ + 12 => omega
    have hcol_pc : 10 + 5 * col.instrCount < 2 ^ w := by
      have hdw : (diagProgWrapper (col.seq sTail)).instrCount =
          5 + (col.instrCount + sTail.instrCount) := by
        simp [diagProgWrapper, rChoice, rAccept, rReject, rSeqList, RStmt.instrCount]; omega
      change 5 * (diagProgWrapper (col.seq sTail)).instrCount < 2 ^ w at hw_pc
      omega
    have hcol_ev := evalRStmt_rCollectChoices w R A u DcNat chNat N base rIdx rBound rAddr rVal rOne
      h1 h2 h3 h4 h5 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 hw hN hBase
      ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
      (R * A + 12) (S - 12) rfl rfl
      (by dsimp only; rw [Function.update_of_ne (by decide : rZeroReg ≠ 0)])
      (by dsimp only [S]; omega) hcol_pc
    by_cases hp_in : p.1.val < 48 + 42 * N
    · have hnot_zero : ¬ (∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) →
          chNat (R * A + 12 + pos) = false) := by
        intro H
        have h := H (p.1.val - 12) (by omega) fun j hj hpe => by
          apply p.2.2; exact ⟨j, hj, by omega⟩
        dsimp only [chNat] at h
        have hr : R * A ≤ R * A + 12 + (p.1.val - 12) ∧
            R * A + 12 + (p.1.val - 12) - R * A < S := by dsimp only [S]; omega
        rw [dif_pos hr] at h
        have hpeq : (⟨R * A + 12 + (p.1.val - 12) - R * A, hr.2⟩ : Fin S) = p.1 := by
          ext; dsimp only; omega
        rw [hpeq, hch_p] at h
        cases h
      rw [if_neg hnot_zero] at hcol_ev
      dsimp only [branch1]
      rw [evalRStmt_seq, hcol_ev]
    · have hp_ge48 : 48 + 42 * N ≤ p.1.val := by omega
      cases hev_b : evalRStmt w R A u DcNat chNat branch1
          ⟨Function.update (fun _ => 0) 0 1, 10, false, none, fun _ => 0, fun _ => 0⟩
          (R * A + 12) (S - 12) with
      | none => rfl
      | some out =>
        cases out with
        | exited _ _ _ => rfl
        | halted om =>
          exfalso
          dsimp only [branch1] at hev_b
          rw [evalRStmt_seq, hcol_ev] at hev_b
          by_cases hcol_z : ∀ pos < 42 * N + 36, (∀ j < N, pos ≠ 41 + 42 * j) →
              chNat (R * A + 12 + pos) = false
          · rw [if_pos hcol_z] at hev_b
            have hrem_eq : S - 12 - (42 * N + 36) = S - (48 + 42 * N) := by omega
            have hr_add : R * A + 12 + 42 * N + 36 = R * A + 48 + 42 * N := by omega
            rw [hrem_eq, hr_add] at hev_b
            have htail_z := evalRStmt_choiceFree_forces_false w R A u DcNat chNat
              (S - (48 + 42 * N)) sTail _ (R * A + 48 + 42 * N) (.halted om) htail_cf hev_b
            have hp_tail := htail_z (p.1.val - (48 + 42 * N)) (by dsimp only [S]; omega)
            dsimp only [chNat] at hp_tail
            have hr : R * A ≤ R * A + 48 + 42 * N + (p.1.val - (48 + 42 * N)) ∧
                R * A + 48 + 42 * N + (p.1.val - (48 + 42 * N)) - R * A < S := by
              dsimp only [S]; omega
            rw [dif_pos hr] at hp_tail
            have hpeq : (⟨R * A + 48 + 42 * N + (p.1.val - (48 + 42 * N)) - R * A, hr.2⟩ :
                Fin S) = p.1 := by ext; dsimp only; omega
            rw [hpeq, hch_p] at hp_tail
            cases hp_tail
          · rw [if_neg hcol_z] at hev_b
            cases hev_b
  · rw [if_neg hch_hd]


end Superlinear.CompressionBridge
