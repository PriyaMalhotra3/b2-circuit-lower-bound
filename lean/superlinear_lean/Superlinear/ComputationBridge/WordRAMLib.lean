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

public import Superlinear.ComputationBridge.WordRAMRunProof

/-!
# Relocatable WordRAM Combinators and Execution Library

Provides target-shifting relocation (`shiftWordInstr`, `shiftBlock`, `seqProg`, `RelocatesTo`),
continuation-passing execution specifications (`HaltsWith`, `BlockOk`), primitive instruction
wrappers, and structured control flow (`blockOk_seq`, `blockOk_ifRegNz`, `blockOk_whileRegNz`).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.WordRAM

open Superlinear Superlinear.ComputationBridge

section Relocation

/-- Shift all jump targets in a `WordInstr` by `off`. -/
def shiftWordInstr {R : ℕ} (off : ℕ) : WordInstr R → WordInstr R
  | .initTape next => .initTape (off + next)
  | .growWidth next => .growWidth (off + next)
  | .zero dst next => .zero dst (off + next)
  | .inc dst onOv next => .inc dst (off + onOv) (off + next)
  | .dec dst onUnd next => .dec dst (off + onUnd) (off + next)
  | .copy dst src next => .copy dst src (off + next)
  | .add dst r1 r2 next => .add dst r1 r2 (off + next)
  | .sub dst r1 r2 onUnd next => .sub dst r1 r2 (off + onUnd) (off + next)
  | .band dst r1 r2 next => .band dst r1 r2 (off + next)
  | .bxor dst r1 r2 next => .bxor dst r1 r2 (off + next)
  | .shl1 dst src next => .shl1 dst src (off + next)
  | .shr1 dst src next => .shr1 dst src (off + next)
  | .cmpLt r1 r2 onLt onGe => .cmpLt r1 r2 (off + onLt) (off + onGe)
  | .jz reg onZero onNz => .jz reg (off + onZero) (off + onNz)
  | .dataReset next => .dataReset (off + next)
  | .dataStep on0 on1 onOOB => .dataStep (off + on0) (off + on1) (off + onOOB)
  | .witReset next => .witReset (off + next)
  | .witStep on0 on1 onOOB => .witStep (off + on0) (off + on1) (off + onOOB)
  | .allocWord next => .allocWord (off + next)
  | .memLoad dst addr next => .memLoad dst addr (off + next)
  | .memStore addr val next => .memStore addr val (off + next)
  | .accept => .accept
  | .reject => .reject

@[simp]
theorem shiftWordInstr_zero {R : ℕ} (ins : WordInstr R) : shiftWordInstr 0 ins = ins := by
  cases ins <;> simp [shiftWordInstr]

theorem shiftWordInstr_add {R : ℕ} (a b : ℕ) (ins : WordInstr R) :
    shiftWordInstr a (shiftWordInstr b ins) = shiftWordInstr (a + b) ins := by
  cases ins <;> simp [shiftWordInstr, Nat.add_assoc]

/-- Shift every instruction in `blk` by `off`. -/
def shiftBlock {R : ℕ} (off : ℕ) (blk : List (WordInstr R)) : List (WordInstr R) :=
  blk.map (shiftWordInstr off)

@[simp]
theorem shiftBlock_length {R : ℕ} (off : ℕ) (blk : List (WordInstr R)) :
    (shiftBlock off blk).length = blk.length := by
  simp [shiftBlock]

@[simp]
theorem shiftBlock_zero {R : ℕ} (blk : List (WordInstr R)) : shiftBlock 0 blk = blk := by
  induction blk with
  | nil => rfl
  | cons x xs ih =>
    simp only [shiftBlock, List.map_cons, shiftWordInstr_zero] at ih ⊢
    exact congrArg (x :: ·) ih

/-- Sequential composition of two 0-based `WordInstr` blocks. -/
def seqProg {R : ℕ} (b1 b2 : List (WordInstr R)) : List (WordInstr R) :=
  b1 ++ shiftBlock b1.length b2

@[simp]
theorem seqProg_length {R : ℕ} (b1 b2 : List (WordInstr R)) :
    (seqProg b1 b2).length = b1.length + b2.length := by
  simp [seqProg, shiftBlock]

/-- Conditional block: if `regs rCond ≠ 0` run `bThen`, else run `bElse`. -/
def ifRegNzProg {R : ℕ} (rCond : Fin R) (bThen bElse : List (WordInstr R)) :
    List (WordInstr R) :=
  let elseOff := 1 + bThen.length + 1
  let exitOff := elseOff + bElse.length
  [.jz rCond elseOff 1] ++ shiftBlock 1 bThen ++
    [.jz rCond exitOff exitOff] ++ shiftBlock elseOff bElse

@[simp]
theorem ifRegNzProg_length {R : ℕ} (rCond : Fin R) (bThen bElse : List (WordInstr R)) :
    (ifRegNzProg rCond bThen bElse).length = 2 + bThen.length + bElse.length := by
  simp [ifRegNzProg, shiftBlock]; omega

/-- Loop block: run `condBlk`; while `regs rCond ≠ 0`, run `bodyBlk` and repeat. -/
def whileRegNzProg {R : ℕ} (condBlk : List (WordInstr R)) (rCond : Fin R)
    (bodyBlk : List (WordInstr R)) : List (WordInstr R) :=
  let bodyOff := condBlk.length + 1
  let exitOff := bodyOff + bodyBlk.length + 1
  condBlk ++ [.jz rCond exitOff bodyOff] ++ shiftBlock bodyOff bodyBlk ++ [.jz rCond 0 0]

@[simp]
theorem whileRegNzProg_length {R : ℕ} (condBlk : List (WordInstr R)) (rCond : Fin R)
    (bodyBlk : List (WordInstr R)) :
    (whileRegNzProg condBlk rCond bodyBlk).length = condBlk.length + bodyBlk.length + 2 := by
  simp [whileRegNzProg, shiftBlock]; omega

/-- A 0-based block `blk` appears relocated at offset `off` inside `prog`. -/
def RelocatesTo {R : ℕ} (blk prog : List (WordInstr R)) (off : ℕ) : Prop :=
  off + blk.length ≤ prog.length ∧
  ∀ i (hi : i < blk.length), prog[off + i]? = some (shiftWordInstr off (blk[i]'hi))

theorem relocatesTo_self {R : ℕ} (prog : List (WordInstr R)) : RelocatesTo prog prog 0 := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [Nat.zero_add, List.getElem?_eq_getElem hi, shiftWordInstr_zero]

theorem relocatesTo_seq_left {R : ℕ} {b1 b2 prog : List (WordInstr R)} {off : ℕ}
    (h : RelocatesTo (seqProg b1 b2) prog off) : RelocatesTo b1 prog off := by
  rcases h with ⟨hlen, hget⟩
  rw [seqProg_length] at hlen
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : i < (seqProg b1 b2).length := by rw [seqProg_length]; omega
  simpa [seqProg, List.getElem_append_left hi] using hget i hi'

theorem relocatesTo_seq_right {R : ℕ} {b1 b2 prog : List (WordInstr R)} {off : ℕ}
    (h : RelocatesTo (seqProg b1 b2) prog off) : RelocatesTo b2 prog (off + b1.length) := by
  rcases h with ⟨hlen, hget⟩
  rw [seqProg_length] at hlen
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : b1.length + i < (seqProg b1 b2).length := by rw [seqProg_length]; omega
  have h1 := hget (b1.length + i) hi'
  have hge : b1.length ≤ b1.length + i := Nat.le_add_right _ _
  have hidx : (seqProg b1 b2)[b1.length + i]'hi' = shiftWordInstr b1.length (b2[i]'hi) := by
    simp only [seqProg]
    rw [List.getElem_append_right hge]
    simp [shiftBlock]
  rw [hidx, shiftWordInstr_add] at h1
  rwa [Nat.add_assoc]

private theorem relocatesTo_append_left {R : ℕ} {b1 b2 prog : List (WordInstr R)} {off : ℕ}
    (h : RelocatesTo (b1 ++ b2) prog off) : RelocatesTo b1 prog off := by
  rcases h with ⟨hlen, hget⟩
  simp only [List.length_append] at hlen
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : i < (b1 ++ b2).length := by simp only [List.length_append]; omega
  simpa [List.getElem_append_left hi] using hget i hi'

private theorem relocatesTo_append_mid_shift {R : ℕ} {b1 b2 b3 prog : List (WordInstr R)}
    {off off2 : ℕ} (hoff : off2 = b1.length)
    (h : RelocatesTo (b1 ++ shiftBlock off2 b2 ++ b3) prog off) :
    RelocatesTo b2 prog (off + b1.length) := by
  subst hoff
  rcases h with ⟨hlen, hget⟩
  simp only [List.length_append, shiftBlock_length] at hlen
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : b1.length + i < (b1 ++ shiftBlock b1.length b2 ++ b3).length := by
    simp only [List.length_append, shiftBlock_length]; omega
  have h1 := hget (b1.length + i) hi'
  have hlt : b1.length + i < (b1 ++ shiftBlock b1.length b2).length := by
    simp only [List.length_append, shiftBlock_length]; omega
  have hge : b1.length ≤ b1.length + i := Nat.le_add_right _ _
  have hidx : (b1 ++ shiftBlock b1.length b2 ++ b3)[b1.length + i]'hi' =
      shiftWordInstr b1.length (b2[i]'hi) := by
    rw [List.getElem_append_left hlt, List.getElem_append_right hge]
    simp [shiftBlock]
  rw [hidx, shiftWordInstr_add] at h1
  rwa [Nat.add_assoc]

private theorem relocatesTo_append_right_shift {R : ℕ} {b1 b2 prog : List (WordInstr R)}
    {off off2 : ℕ} (hoff : off2 = b1.length)
    (h : RelocatesTo (b1 ++ shiftBlock off2 b2) prog off) :
    RelocatesTo b2 prog (off + b1.length) := by
  have h' : RelocatesTo (b1 ++ shiftBlock off2 b2 ++ []) prog off := by
    simpa using h
  exact relocatesTo_append_mid_shift hoff h'

private theorem relocatesTo_singleton_mid {R : ℕ} {b1 b2 : List (WordInstr R)}
    {ins : WordInstr R} {prog : List (WordInstr R)} {off : ℕ}
    (h : RelocatesTo (b1 ++ [ins] ++ b2) prog off) :
    prog[off + b1.length]? = some (shiftWordInstr off ins) := by
  have hi : b1.length < (b1 ++ [ins] ++ b2).length := by simp
  have h1 := h.2 b1.length hi
  have hlt : b1.length < (b1 ++ [ins]).length := by simp
  have hge : b1.length ≤ b1.length := le_refl _
  have hidx : (b1 ++ [ins] ++ b2)[b1.length]'hi = ins := by
    rw [List.getElem_append_left hlt, List.getElem_append_right hge]
    simp
  rwa [hidx] at h1

private theorem relocatesTo_singleton_end {R : ℕ} {b1 : List (WordInstr R)}
    {ins : WordInstr R} {prog : List (WordInstr R)} {off : ℕ}
    (h : RelocatesTo (b1 ++ [ins]) prog off) :
    prog[off + b1.length]? = some (shiftWordInstr off ins) := by
  have h' : RelocatesTo (b1 ++ [ins] ++ []) prog off := by simpa using h
  exact relocatesTo_singleton_mid h'

theorem relocatesTo_get {R : ℕ} {blk prog : List (WordInstr R)} {off i : ℕ}
    (hrel : RelocatesTo blk prog off) (hi : i < blk.length) :
    prog[off + i]? = some (shiftWordInstr off (blk[i]'hi)) :=
  hrel.2 i hi

theorem relocatesTo_at {R : ℕ} {blk prog : List (WordInstr R)} {off i : ℕ} {ins : WordInstr R}
    (hrel : RelocatesTo blk prog off) (hi : i < blk.length) (hblk : blk[i]'hi = ins) :
    prog[off + i]? = some (shiftWordInstr off ins) := by
  rw [← hblk]; exact hrel.2 i hi

end Relocation

section ExecutionSpec

/-- Exact safe termination predicate on `WordState R`. -/
def HaltsWith {R : ℕ} (prog : List (WordInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ) (st : WordState R) (b : Bool)
    (fuel : ℕ) : Prop :=
  WordExecSafe prog dataBits M witBits wLen maxW maxMem fuel st ∧
  execWordExact prog dataBits M witBits wLen maxW maxMem fuel st = some b

theorem haltsWith_mono {R : ℕ} {prog : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} {st : WordState R} {b : Bool}
    {f1 f2 : ℕ} (hle : f1 ≤ f2)
    (h : HaltsWith prog dataBits M witBits wLen maxW maxMem st b f1) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b f2 := by
  induction f1 generalizing f2 st with
  | zero =>
    rcases h with ⟨_, hex⟩
    simp [execWordExact] at hex
  | succ f' ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0) with ⟨f2', rfl⟩
    rcases h with ⟨⟨ins, hins, hsafe, hnext⟩, hex⟩
    unfold execWordExact at hex
    cases hstep : stepWordInstr prog dataBits M witBits wLen st with
    | inl b' =>
      rw [hstep] at hex
      simp only [Option.some.injEq] at hex
      subst hex
      refine ⟨⟨ins, hins, hsafe, ?_⟩, ?_⟩
      · rw [hstep]; trivial
      · unfold execWordExact; rw [hstep]
    | inr st' =>
      rw [hstep] at hnext hex
      dsimp only at hnext hex
      split_ifs at hex with hinv
      have ih' := ih (Nat.le_of_succ_le_succ hle) ⟨hnext, hex⟩
      refine ⟨⟨ins, hins, hsafe, ?_⟩, ?_⟩
      · rw [hstep]; exact ih'.1
      · unfold execWordExact; rw [hstep]; dsimp only
        rw [if_pos hinv]; exact ih'.2

theorem haltsWith_step {R : ℕ} {prog : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} {st st' : WordState R}
    {ins : WordInstr R} {b : Bool} {fuel : ℕ}
    (hins : prog[st.pc]? = some ins)
    (hsafe : WordStepSafe prog.length maxW maxMem st ins)
    (hstep : stepWordInstr prog dataBits M witBits wLen st = Sum.inr st')
    (hstInv' : st'.width ≤ maxW ∧ st'.mem.length ≤ maxMem)
    (hcont : HaltsWith prog dataBits M witBits wLen maxW maxMem st' b fuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b (fuel + 1) := by
  refine ⟨⟨ins, hins, hsafe, ?_⟩, ?_⟩
  · rw [hstep]; exact hcont.1
  · unfold execWordExact; rw [hstep]; dsimp only
    rw [if_pos hstInv']; exact hcont.2

theorem haltsWith_accept {R : ℕ} {prog : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} {st : WordState R}
    (hins : prog[st.pc]? = some WordInstr.accept) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st true 1 := by
  have hstep : stepWordInstr prog dataBits M witBits wLen st = Sum.inl true := by
    simp [stepWordInstr, hins]
  refine ⟨⟨.accept, hins, trivial, ?_⟩, ?_⟩
  · rw [hstep]; trivial
  · unfold execWordExact; rw [hstep]

theorem haltsWith_reject {R : ℕ} {prog : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} {st : WordState R}
    (hins : prog[st.pc]? = some WordInstr.reject) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st false 1 := by
  have hstep : stepWordInstr prog dataBits M witBits wLen st = Sum.inl false := by
    simp [stepWordInstr, hins]
  refine ⟨⟨.reject, hins, trivial, ?_⟩, ?_⟩
  · rw [hstep]; trivial
  · unfold execWordExact; rw [hstep]

/-- Continuation-passing specification for a single-exit relocatable block `blk`. -/
def BlockOk {R : ℕ} (blk : List (WordInstr R)) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen maxW maxMem : ℕ)
    (Pre : WordState R → Prop) (Post : WordState R → WordState R → Prop)
    (Bound : WordState R → ℕ) : Prop :=
  ∀ (prog : List (WordInstr R)) (off : ℕ) (st : WordState R) (b : Bool) (remFuel : ℕ),
    RelocatesTo blk prog off →
    off + blk.length < prog.length →
    st.pc = off →
    WordStateInv M wLen maxW maxMem st →
    Pre st →
    (∀ st', st'.pc = off + blk.length → WordStateInv M wLen maxW maxMem st' →
      Post st st' → HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) →
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b (Bound st + remFuel)

theorem blockOk_mono {R : ℕ} {blk : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre Pre' : WordState R → Prop} {Post Post' : WordState R → WordState R → Prop}
    {B B' : WordState R → ℕ}
    (hpre : ∀ st, Pre' st → Pre st)
    (hpost : ∀ st st', Pre' st → Post st st' → Post' st st')
    (hB : ∀ st, Pre' st → B st ≤ B' st)
    (hok : BlockOk blk dataBits M witBits wLen maxW maxMem Pre Post B) :
    BlockOk blk dataBits M witBits wLen maxW maxMem Pre' Post' B' := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre' hcont
  apply haltsWith_mono (Nat.add_le_add_right (hB st hpre') remFuel)
  exact hok prog off st b remFuel hrel hlen hpc hinv (hpre st hpre')
    (fun st' hpc' hinv' hp => hcont st' hpc' hinv' (hpost st st' hpre' hp))

theorem blockOk_seq {R : ℕ} {b1 b2 : List (WordInstr R)} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre Mid : WordState R → Prop} {Post1 Post2 : WordState R → WordState R → Prop}
    {B1 B2 Bseq : WordState R → ℕ}
    (hok1 : BlockOk b1 dataBits M witBits wLen maxW maxMem Pre Post1 B1)
    (hok2 : BlockOk b2 dataBits M witBits wLen maxW maxMem Mid Post2 B2)
    (hmid : ∀ st st', Pre st → Post1 st st' → Mid st')
    (hB1 : ∀ st, Pre st → B1 st ≤ Bseq st)
    (hB : ∀ st st', Pre st → Post1 st st' → B1 st + B2 st' ≤ Bseq st) :
    BlockOk (seqProg b1 b2) dataBits M witBits wLen maxW maxMem
      Pre (fun st st'' => ∃ st', Post1 st st' ∧ Post2 st' st'') Bseq := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  rw [seqProg_length] at hlen
  have hrel1 := relocatesTo_seq_left hrel
  have hrel2 := relocatesTo_seq_right hrel
  have h1 := hok1 prog off st b (Bseq st - B1 st + remFuel) hrel1 (by omega) hpc hinv hpre
    (fun st' hpc' hinv' hp1 => by
      have hB12 := hB st st' hpre hp1
      have hle : B2 st' + remFuel ≤ Bseq st - B1 st + remFuel := by omega
      apply haltsWith_mono hle
      exact hok2 prog (off + b1.length) st' b remFuel hrel2 (by omega) hpc' hinv'
        (hmid st st' hpre hp1)
        (fun st'' hpc'' hinv'' hp2 => by
          rw [Nat.add_assoc, ← seqProg_length b1 b2] at hpc''
          exact hcont st'' hpc'' hinv'' ⟨st', hp1, hp2⟩))
  have hB1st := hB1 st hpre
  rwa [← Nat.add_assoc, Nat.add_sub_cancel' hB1st] at h1

theorem blockOk_ifRegNz {R : ℕ} {rCond : Fin R} {bThen bElse : List (WordInstr R)}
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre : WordState R → Prop} {Post : WordState R → WordState R → Prop}
    {BThen BElse BIf : WordState R → ℕ}
    (hW1 : ∀ st, Pre st → 1 ≤ st.width)
    (hW1Post : ∀ st st', Pre st → Post st st' → 1 ≤ st'.width)
    (hPcPre : ∀ st p, Pre st → Pre { st with pc := p })
    (hPcPost : ∀ st p1 p2 st', Post { st with pc := p1 } st' → Post st { st' with pc := p2 })
    (hPcBThen : ∀ st p, BThen { st with pc := p } ≤ BThen st)
    (hPcBElse : ∀ st p, BElse { st with pc := p } ≤ BElse st)
    (hokThen : BlockOk bThen dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ st.regs rCond ≠ 0) Post BThen)
    (hokElse : BlockOk bElse dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ st.regs rCond = 0) Post BElse)
    (hBThen : ∀ st, Pre st → st.regs rCond ≠ 0 → BThen st + 2 ≤ BIf st)
    (hBElse : ∀ st, Pre st → st.regs rCond = 0 → BElse st + 1 ≤ BIf st) :
    BlockOk (ifRegNzProg rCond bThen bElse) dataBits M witBits wLen maxW maxMem Pre Post BIf := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  rw [ifRegNzProg_length] at hlen
  have hW1st := hW1 st hpre
  have hins0 : prog[off]? = some (.jz rCond (off + (1 + bThen.length + 1)) (off + 1)) := by
    have hget := relocatesTo_get hrel (i := 0) (by simp [ifRegNzProg])
    simpa [ifRegNzProg, shiftWordInstr] using hget
  have hsafe0 : WordStepSafe prog.length maxW maxMem st
      (.jz rCond (off + (1 + bThen.length + 1)) (off + 1)) :=
    ⟨hW1st, by omega, by omega⟩
  have hrelThen : RelocatesTo bThen prog (off + 1) := by
    have h1 : RelocatesTo ([.jz rCond (1 + bThen.length + 1) 1] ++ shiftBlock 1 bThen ++
        ([.jz rCond (1 + bThen.length + 1 + bElse.length)
          (1 + bThen.length + 1 + bElse.length)] ++
          shiftBlock (1 + bThen.length + 1) bElse)) prog off := by
      simpa [ifRegNzProg, List.append_assoc] using hrel
    simpa using relocatesTo_append_mid_shift rfl h1
  have hrelElse : RelocatesTo bElse prog (off + (1 + bThen.length + 1)) := by
    have h1 : RelocatesTo (([.jz rCond (1 + bThen.length + 1) 1] ++ shiftBlock 1 bThen ++
        [.jz rCond (1 + bThen.length + 1 + bElse.length)
          (1 + bThen.length + 1 + bElse.length)]) ++
        shiftBlock (1 + bThen.length + 1) bElse) prog off := by
      simpa [ifRegNzProg, List.append_assoc] using hrel
    have h2 := relocatesTo_append_right_shift (by simp [shiftBlock]; omega) h1
    simp only [List.length_append, List.length_singleton, shiftBlock_length] at h2
    simpa only [Nat.add_assoc, show bThen.length + 2 = 1 + (bThen.length + 1) by omega] using h2
  by_cases hc : st.regs rCond = 0
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + (1 + bThen.length + 1) } := by
      simp [stepWordInstr, hpc, hins0, hW1st, hc]
    have hpreElse := hPcPre st (off + (1 + bThen.length + 1)) hpre
    have hcontElse := hokElse prog (off + (1 + bThen.length + 1))
      { st with pc := off + (1 + bThen.length + 1) } b remFuel hrelElse (by omega) rfl hinv
      ⟨hpreElse, hc⟩ (fun st' hpc' hinv' hp =>
        hcont st' (by rw [ifRegNzProg_length]; omega) hinv'
          (by simpa using hPcPost st (off + (1 + bThen.length + 1)) st'.pc st' hp))
    have hst1 := haltsWith_step (hpc ▸ hins0) hsafe0 hstep0 ⟨hinv.1, hinv.2.1⟩ hcontElse
    have hB1 := hPcBElse st (off + (1 + bThen.length + 1))
    exact haltsWith_mono (by have := hBElse st hpre hc; omega) hst1
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1 } := by
      simp [stepWordInstr, hpc, hins0, hW1st, hc]
    have hpreThen := hPcPre st (off + 1) hpre
    have hcontThen := hokThen prog (off + 1) { st with pc := off + 1 } b (1 + remFuel)
      hrelThen (by omega) rfl hinv ⟨hpreThen, hc⟩ (fun st' hpc' hinv' hp => by
        have h1 : RelocatesTo (([.jz rCond (1 + bThen.length + 1) 1] ++ shiftBlock 1 bThen) ++
            [.jz rCond (1 + bThen.length + 1 + bElse.length)
              (1 + bThen.length + 1 + bElse.length)] ++
            shiftBlock (1 + bThen.length + 1) bElse) prog off := by
          simpa [ifRegNzProg, List.append_assoc] using hrel
        have hinsJ := relocatesTo_singleton_mid h1
        have hlen1 : ([WordInstr.jz rCond (1 + bThen.length + 1) 1] ++
            shiftBlock 1 bThen).length = 1 + bThen.length := by
          simp [shiftBlock]; omega
        rw [hlen1] at hinsJ
        simp only [shiftWordInstr] at hinsJ
        rw [show off + (1 + bThen.length + 1 + bElse.length) =
          off + (2 + bThen.length + bElse.length) by omega] at hinsJ
        have hpcJ : st'.pc = off + (1 + bThen.length) := by omega
        have hp' : Post st st' := by simpa using hPcPost st (off + 1) st'.pc st' hp
        have hW1st' := hW1Post st st' hpre hp'
        have hsafeJ : WordStepSafe prog.length maxW maxMem st'
            (.jz rCond (off + (2 + bThen.length + bElse.length))
              (off + (2 + bThen.length + bElse.length))) :=
          ⟨hW1st', by omega, by omega⟩
        have hstepJ : stepWordInstr prog dataBits M witBits wLen st' =
            Sum.inr { st' with pc := off + (ifRegNzProg rCond bThen bElse).length } := by
          simp only [stepWordInstr, hpcJ, hinsJ, hW1st', ↓reduceIte]
          rw [ifRegNzProg_length]
          split_ifs <;> rfl
        have hpEnd := hPcPost st (off + 1) (off + (ifRegNzProg rCond bThen bElse).length) st' hp
        have hcontEnd := hcont { st' with pc := off + (ifRegNzProg rCond bThen bElse).length }
          rfl hinv' hpEnd
        rw [Nat.add_comm 1 remFuel]
        exact haltsWith_step (hpcJ ▸ hinsJ) hsafeJ hstepJ ⟨hinv'.1, hinv'.2.1⟩ hcontEnd)
    have hst1 := haltsWith_step (hpc ▸ hins0) hsafe0 hstep0 ⟨hinv.1, hinv.2.1⟩ hcontThen
    have hB1 := hPcBThen st (off + 1)
    exact haltsWith_mono (by have := hBThen st hpre hc; omega) hst1

theorem blockOk_whileRegNz {R : ℕ} {condBlk bodyBlk : List (WordInstr R)} {rCond : Fin R}
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Inv BodyPre : WordState R → Prop} {CondPost : WordState R → WordState R → Prop}
    {Post : WordState R → Prop} {Var : WordState R → ℕ}
    {BCond BBody : WordState R → ℕ} (BCondMax BBodyMax : ℕ)
    (hW1 : ∀ st, Inv st → 1 ≤ st.width)
    (hW1Cond : ∀ st stc, Inv st → CondPost st stc → 1 ≤ stc.width)
    (hPcInv : ∀ st p, Inv st → Inv { st with pc := p })
    (hPcBody : ∀ st p, BodyPre st → BodyPre { st with pc := p })
    (hPcPost : ∀ st p, Post st → Post { st with pc := p })
    (hPcVar : ∀ st p, Var { st with pc := p } = Var st)
    (hPcBBody : ∀ st p, BBody { st with pc := p } ≤ BBody st)
    (hokCond : BlockOk condBlk dataBits M witBits wLen maxW maxMem Inv CondPost BCond)
    (hokBody : BlockOk bodyBlk dataBits M witBits wLen maxW maxMem BodyPre
      (fun stc st' => Inv st' ∧ Var st' < Var stc) BBody)
    (hcondDone : ∀ st stc, Inv st → CondPost st stc → stc.regs rCond = 0 → Post stc)
    (hcondCont : ∀ st stc, Inv st → CondPost st stc → stc.regs rCond ≠ 0 →
      BodyPre stc ∧ Var stc ≤ Var st)
    (hvarPos : ∀ stc, BodyPre stc → 0 < Var stc)
    (hBCondMax : ∀ st, Inv st → BCond st ≤ BCondMax)
    (hBBodyMax : ∀ stc, BodyPre stc → BBody stc ≤ BBodyMax) :
    BlockOk (whileRegNzProg condBlk rCond bodyBlk) dataBits M witBits wLen maxW maxMem
      Inv (fun _ st' => Post st') (fun st => (Var st + 1) * (BCondMax + BBodyMax + 2)) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  rw [whileRegNzProg_length] at hlen
  have hrelCond : RelocatesTo condBlk prog off := by
    have h1 : RelocatesTo (condBlk ++ ([.jz rCond (condBlk.length + 1 + bodyBlk.length + 1)
        (condBlk.length + 1)] ++ shiftBlock (condBlk.length + 1) bodyBlk ++ [.jz rCond 0 0]))
        prog off := by
      simpa [whileRegNzProg, List.append_assoc] using hrel
    exact relocatesTo_append_left h1
  have hrelBody : RelocatesTo bodyBlk prog (off + (condBlk.length + 1)) := by
    have h1 : RelocatesTo ((condBlk ++ [.jz rCond (condBlk.length + 1 + bodyBlk.length + 1)
        (condBlk.length + 1)]) ++ shiftBlock (condBlk.length + 1) bodyBlk ++
        [.jz rCond 0 0]) prog off := by
      simpa [whileRegNzProg, List.append_assoc] using hrel
    have h2 := relocatesTo_append_mid_shift (by simp) h1
    simpa [Nat.add_assoc] using h2
  have hinsJ : prog[off + condBlk.length]? =
      some (.jz rCond (off + (condBlk.length + bodyBlk.length + 2))
        (off + (condBlk.length + 1))) := by
    have h1 : RelocatesTo (condBlk ++ [.jz rCond (condBlk.length + 1 + bodyBlk.length + 1)
        (condBlk.length + 1)] ++ (shiftBlock (condBlk.length + 1) bodyBlk ++ [.jz rCond 0 0]))
        prog off := by
      simpa [whileRegNzProg, List.append_assoc] using hrel
    have hget := relocatesTo_singleton_mid h1
    simp only [shiftWordInstr] at hget
    rwa [show off + (condBlk.length + 1 + bodyBlk.length + 1) =
      off + (condBlk.length + bodyBlk.length + 2) by omega] at hget
  have hinsBack : prog[off + (condBlk.length + 1 + bodyBlk.length)]? =
      some (.jz rCond off off) := by
    have h1 : RelocatesTo ((condBlk ++ [.jz rCond (condBlk.length + 1 + bodyBlk.length + 1)
        (condBlk.length + 1)] ++ shiftBlock (condBlk.length + 1) bodyBlk) ++
        [.jz rCond 0 0]) prog off := by
      simpa [whileRegNzProg, List.append_assoc] using hrel
    have hget := relocatesTo_singleton_end h1
    have hlen1 : (condBlk ++ [WordInstr.jz rCond (condBlk.length + 1 + bodyBlk.length + 1)
        (condBlk.length + 1)] ++ shiftBlock (condBlk.length + 1) bodyBlk).length =
        condBlk.length + 1 + bodyBlk.length := by
      simp [shiftBlock]; omega
    rw [hlen1] at hget
    simpa [shiftWordInstr] using hget
  suffices hgen : ∀ (v : ℕ) (st : WordState R),
      st.pc = off → WordStateInv M wLen maxW maxMem st → Inv st → Var st ≤ v →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st b
        ((v + 1) * (BCondMax + BBodyMax + 2) + remFuel) by
    exact hgen (Var st) st hpc hinv hpre (le_refl _)
  intro v
  induction v with
  | zero =>
    intro st hpc hinv hpre hvar
    have hstepBound := hBCondMax st hpre
    have h1 := hokCond prog off st b (1 + remFuel) hrelCond (by omega) hpc hinv hpre
      (fun stc hpcC hinvC hpC => by
        have hW1c := hW1Cond st stc hpre hpC
        have hsafeJ : WordStepSafe prog.length maxW maxMem stc
            (.jz rCond (off + (condBlk.length + bodyBlk.length + 2))
              (off + (condBlk.length + 1))) := ⟨hW1c, by omega, by omega⟩
        by_cases hc : stc.regs rCond = 0
        · have hstepJ : stepWordInstr prog dataBits M witBits wLen stc =
              Sum.inr { stc with pc := off + (whileRegNzProg condBlk rCond bodyBlk).length } := by
            simp only [stepWordInstr, hpcC, hinsJ, hW1c, hc, ↓reduceIte]
            rw [whileRegNzProg_length]
          have hcontEnd := hcont
            { stc with pc := off + (whileRegNzProg condBlk rCond bodyBlk).length }
            rfl hinvC (hPcPost stc _ (hcondDone st stc hpre hpC hc))
          rw [Nat.add_comm 1 remFuel]
          exact haltsWith_step (hpcC ▸ hinsJ) hsafeJ hstepJ ⟨hinvC.1, hinvC.2.1⟩ hcontEnd
        · obtain ⟨hbp, hvarLe⟩ := hcondCont st stc hpre hpC hc
          exact absurd (hvarPos stc hbp) (by omega))
    exact haltsWith_mono (by omega) h1
  | succ v' ih =>
    intro st hpc hinv hpre hvar
    have hstepBound := hBCondMax st hpre
    let iterBound := BCondMax + BBodyMax + 2
    have h1 := hokCond prog off st b (1 + BBodyMax + 1 + (v' + 1) * iterBound + remFuel)
      hrelCond (by omega) hpc hinv hpre (fun stc hpcC hinvC hpC => by
        have hW1c := hW1Cond st stc hpre hpC
        have hsafeJ : WordStepSafe prog.length maxW maxMem stc
            (.jz rCond (off + (condBlk.length + bodyBlk.length + 2))
              (off + (condBlk.length + 1))) := ⟨hW1c, by omega, by omega⟩
        by_cases hc : stc.regs rCond = 0
        · have hstepJ : stepWordInstr prog dataBits M witBits wLen stc =
              Sum.inr { stc with pc := off + (whileRegNzProg condBlk rCond bodyBlk).length } := by
            simp only [stepWordInstr, hpcC, hinsJ, hW1c, hc, ↓reduceIte]
            rw [whileRegNzProg_length]
          have hcontEnd := hcont
            { stc with pc := off + (whileRegNzProg condBlk rCond bodyBlk).length }
            rfl hinvC (hPcPost stc _ (hcondDone st stc hpre hpC hc))
          have hst1 := haltsWith_step (hpcC ▸ hinsJ) hsafeJ hstepJ ⟨hinvC.1, hinvC.2.1⟩ hcontEnd
          exact haltsWith_mono (by omega) hst1
        · obtain ⟨hbp, hvarLe⟩ := hcondCont st stc hpre hpC hc
          have hstepJ : stepWordInstr prog dataBits M witBits wLen stc =
              Sum.inr { stc with pc := off + (condBlk.length + 1) } := by
            simp [stepWordInstr, hpcC, hinsJ, hW1c, hc]
          have hBB := hBBodyMax stc hbp
          have hbp' := hPcBody stc (off + (condBlk.length + 1)) hbp
          have hcontB := hokBody prog (off + (condBlk.length + 1))
            { stc with pc := off + (condBlk.length + 1) } b (1 + (v' + 1) * iterBound + remFuel)
            hrelBody (by omega) rfl hinvC hbp' (fun st' hpc' hinv' ⟨hinvSt', hdec⟩ => by
              have hW1' := hW1 st' hinvSt'
              have hsafeBack : WordStepSafe prog.length maxW maxMem st'
                  (.jz rCond off off) := ⟨hW1', by omega, by omega⟩
              have hpc'' : st'.pc = off + (condBlk.length + 1 + bodyBlk.length) := by omega
              have hstepBack : stepWordInstr prog dataBits M witBits wLen st' =
                  Sum.inr { st' with pc := off } := by
                simp only [stepWordInstr, hpc'', hinsBack, hW1', ↓reduceIte]
                split_ifs <;> rfl
              have hinvSt'' := hPcInv st' off hinvSt'
              have hvar' : Var { st' with pc := off } ≤ v' := by
                rw [hPcVar]
                rw [hPcVar stc (off + (condBlk.length + 1))] at hdec
                omega
              have hih := ih { st' with pc := off } rfl hinv' hinvSt'' hvar'
              have hstBack := haltsWith_step (hpc'' ▸ hinsBack) hsafeBack hstepBack
                ⟨hinv'.1, hinv'.2.1⟩ hih
              dsimp only [iterBound]
              exact haltsWith_mono (by omega) hstBack)
          have hBbp := hPcBBody stc (off + (condBlk.length + 1))
          have hcontB' : HaltsWith prog dataBits M witBits wLen maxW maxMem
              { stc with pc := off + (condBlk.length + 1) } b
              (BBodyMax + 1 + (v' + 1) * iterBound + remFuel) :=
            haltsWith_mono (by omega) hcontB
          have hst1 := haltsWith_step (hpcC ▸ hinsJ) hsafeJ hstepJ ⟨hinvC.1, hinvC.2.1⟩ hcontB'
          exact haltsWith_mono (by omega) hst1)
    have hmul : (v' + 1 + 1) * iterBound = iterBound + (v' + 1) * iterBound := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hle : BCond st + (1 + BBodyMax + 1 + (v' + 1) * iterBound + remFuel) ≤
        (v' + 1 + 1) * (BCondMax + BBodyMax + 2) + remFuel := by
      dsimp only [iterBound] at hmul ⊢
      omega
    exact haltsWith_mono hle h1

end ExecutionSpec

section Primitives

private theorem blockOk_single {R : ℕ} {ins : WordInstr R} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre : WordState R → Prop} {Post : WordState R → WordState R → Prop}
    (hsafe : ∀ (progLen off : ℕ) (st : WordState R),
      off + 1 < progLen → st.pc = off → WordStateInv M wLen maxW maxMem st → Pre st →
      WordStepSafe progLen maxW maxMem st (shiftWordInstr off ins))
    (hstep : ∀ (prog : List (WordInstr R)) (off : ℕ) (st : WordState R),
      off + 1 < prog.length → st.pc = off →
      prog[off]? = some (shiftWordInstr off ins) →
      WordStateInv M wLen maxW maxMem st → Pre st →
      ∃ st', stepWordInstr prog dataBits M witBits wLen st = Sum.inr st' ∧
        st'.pc = off + 1 ∧ WordStateInv M wLen maxW maxMem st' ∧ Post st st') :
    BlockOk [ins] dataBits M witBits wLen maxW maxMem Pre Post (fun _ => 1) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  simp only [List.length_singleton] at hlen
  have hins : prog[off]? = some (shiftWordInstr off ins) := by
    simpa using relocatesTo_get hrel (i := 0) (by simp)
  rcases hstep prog off st hlen hpc hins hinv hpre with ⟨st', hs, hpc', hinv', hp'⟩
  have hsf := hsafe prog.length off st hlen hpc hinv hpre
  have hct := hcont st' hpc' hinv' hp'
  rw [Nat.add_comm 1 remFuel]
  exact haltsWith_step (hpc ▸ hins) hsf hs ⟨hinv'.1, hinv'.2.1⟩ hct

theorem blockOk_initTape {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} (hmaxW : 1 ≤ maxW) :
    BlockOk ([.initTape 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => st.width = 0 ∧ st.mem = [])
      (fun st st' => st' = { st with pc := st'.pc, width := 1, regs := fun _ => 0 })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ hinv hpre
    exact ⟨hpre.1, hpre.2, hmaxW, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, width := 1, regs := fun _ => 0 }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hpre.2]
    · refine ⟨hmaxW, hinv.2.1, fun j => by simp,
        fun x hx => by rw [hpre.2] at hx; simp at hx, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩

theorem blockOk_growWidth {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk ([.growWidth 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.mem = [] ∧ st.width + 1 ≤ maxW)
      (fun st st' => st' = { st with pc := st'.pc, width := st.width + 1 }) (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, hpre.2.1, hpre.2.2, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, width := st.width + 1 }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hpre.2.1]
    · refine ⟨hpre.2.2, hinv.2.1, fun j => ?_, fun x hx => ?_, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      · dsimp only
        exact lt_of_lt_of_le (hinv.2.2.1 j) (Nat.pow_le_pow_right (by omega) (by omega))
      · rw [hpre.2.1] at hx; simp at hx

theorem blockOk_zero {R : ℕ} (dst : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.zero dst 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with pc := st'.pc, regs := Function.update st.regs dst 0 })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst 0 },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_inc {R : ℕ} (dst : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.inc dst 1 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs dst + 1 < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs dst + 1) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, by omega, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hmod : wordMask st.width (st.regs dst + 1) = st.regs dst + 1 :=
      Nat.mod_eq_of_lt hpre.2
    have hne : st.regs dst + 1 ≠ 2 ^ st.width := by omega
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst (st.regs dst + 1) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hne, hmod]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp [hpre.2]
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_dec {R : ℕ} (dst : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.dec dst 1 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 0 < st.regs dst)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs dst - 1) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, by omega, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hne : st.regs dst ≠ 0 := by omega
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst (st.regs dst - 1) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hne]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (hinv.2.2.1 j)
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_copy {R : ℕ} (dst src : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.copy dst src 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs src) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst (st.regs src) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp [hinv.2.2.1 src]
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_add {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.add dst r1 r2 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs r1 + st.regs r2 < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs r1 + st.regs r2) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hmod : wordMask st.width (st.regs r1 + st.regs r2) = st.regs r1 + st.regs r2 :=
      Nat.mod_eq_of_lt hpre.2
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (st.regs r1 + st.regs r2) }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hmod]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp [hpre.2]
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_sub {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.sub dst r1 r2 1 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs r2 ≤ st.regs r1)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs r1 - st.regs r2) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, by omega, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hnlt : ¬ (st.regs r1 < st.regs r2) := by omega
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (st.regs r1 - st.regs r2) }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hnlt]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (hinv.2.2.1 r1)
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_band {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.band dst r1 r2 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 &&& st.regs r2)) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 &&& st.regs r2)) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_bxor {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.bxor dst r1 r2 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 ^^^ st.regs r2)) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 ^^^ st.regs r2)) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_shl1 {R : ℕ} (dst src : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.shl1 dst src 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 2 * st.regs src < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (2 * st.regs src) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hmod : wordMask st.width (st.regs src * 2) = 2 * st.regs src := by
      rw [Nat.mul_comm]; exact Nat.mod_eq_of_lt hpre.2
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst (2 * st.regs src) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hmod]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp [hpre.2]
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_shr1 {R : ℕ} (dst src : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.shr1 dst src 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (st.regs src / 2) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, regs := Function.update st.regs dst (st.regs src / 2) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]
        exact lt_of_le_of_lt (Nat.div_le_self _ 2) (hinv.2.2.1 src)
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

theorem blockOk_dataReset {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk ([.dataReset 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with pc := st'.pc, dataHead := 1 }) (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, dataHead := 1 }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by simp, hinv.2.2.2.2.2.1,
        fun h => absurd h (by dsimp only; omega)⟩

theorem blockOk_witReset {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk ([.witReset 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with pc := st'.pc, witHead := 1 }) (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, witHead := 1 }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, by simp,
        fun h => absurd h (by dsimp only; omega)⟩

theorem blockOk_allocWord {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk ([.allocWord 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.mem.length + 1 ≤ maxMem)
      (fun st st' => st' = { st with pc := st'.pc, mem := st.mem ++ [0] }) (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, hpre.2, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    refine ⟨{ st with pc := off + 1, mem := st.mem ++ [0] }, ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1]
    · refine ⟨hinv.1, by simp only [List.length_append, List.length_singleton]; exact hpre.2,
        hinv.2.2.1, fun x hx => ?_, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hinv.2.2.2.1 x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact Nat.two_pow_pos _

theorem blockOk_memLoad {R : ℕ} (dst addr : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.memLoad dst addr 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs addr < st.mem.length)
      (fun st st' => ∃ h : st.regs addr < st.mem.length,
        st' = { st with
          pc := st'.pc
          regs := Function.update (Function.update st.regs addr 0) dst (st.mem[st.regs addr]'h) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, hpre.2, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hlt := hpre.2
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update (Function.update st.regs addr 0) dst (st.mem[st.regs addr]'hlt) },
      ?_, rfl, ?_, ⟨hlt, rfl⟩⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hlt]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simp only [Function.update_self]; exact hinv.2.2.2.1 _ (List.getElem_mem hlt)
      · rw [Function.update_of_ne hj]
        by_cases ha : j = addr
        · subst ha; simp
        · simp [Function.update_of_ne ha, hinv.2.2.1 j]

theorem blockOk_memStore {R : ℕ} (addr val : Fin R) (hne : val ≠ addr)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.memStore addr val 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.regs addr < st.mem.length)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs addr 0
        mem := st.mem.set (st.regs addr) (st.regs val) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, hne, hpre.2, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hlt := hpre.2
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs addr 0
        mem := st.mem.set (st.regs addr) (st.regs val) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hlt]
    · refine ⟨hinv.1, by simp [hinv.2.1], fun j => ?_, fun x hx => ?_, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      · by_cases ha : j = addr
        · subst ha; simp
        · simp [Function.update_of_ne ha, hinv.2.2.1 j]
      · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have hi0 : i < st.mem.length := by simpa only [List.length_set] using hi
        dsimp only
        by_cases hi' : i = st.regs addr
        · subst hi'; rw [List.getElem_set_self]; exact hinv.2.2.1 val
        · rw [List.getElem_set_ne (Ne.symm hi')]; exact hinv.2.2.2.1 _ (List.getElem_mem hi0)

end Primitives

section SmallHelpers

/-- Sets `dst := if regs r1 < regs r2 then 1 else 0` in ≤ 3 steps. -/
def cmpLtToRegProg {R : ℕ} (dst r1 r2 : Fin R) : List (WordInstr R) :=
  [.cmpLt r1 r2 1 3, .zero dst 2, .inc dst 4 4, .zero dst 4]

@[simp]
theorem cmpLtToRegProg_length {R : ℕ} (dst r1 r2 : Fin R) :
    (cmpLtToRegProg dst r1 r2).length = 4 := rfl

theorem blockOk_cmpLtToReg {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (cmpLtToRegProg dst r1 r2) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (if st.regs r1 < st.regs r2 then 1 else 0) })
      (fun _ => 3) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  simp only [cmpLtToRegProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .cmpLt r1 r2 1 3) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .zero dst 2) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .inc dst 4 4) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .zero dst 4) hrel (i := 3) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3
  rw [Nat.add_zero] at hi0
  have h1lt2 : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre
    omega
  have hinv0 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  have hinv1 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 4, regs := Function.update st.regs dst 1 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp [h1lt2]
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  by_cases hlt : st.regs r1 < st.regs r2
  · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hlt]
    have hst1 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 1 } =
        Sum.inr { st with pc := off + 2, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi1, hpre]
    have hst2 : stepWordInstr prog dataBits M witBits wLen
        { st with pc := off + 2, regs := Function.update st.regs dst 0 } =
        Sum.inr { st with pc := off + 4, regs := Function.update st.regs dst 1 } := by
      simp only [stepWordInstr, hi2, hpre, ↓reduceIte, Function.update_self, Function.update_idem]
      rw [if_neg (by omega), wordMask, Nat.mod_eq_of_lt h1lt2]
    have hct := hcont { st with pc := off + 4, regs := Function.update st.regs dst 1 }
      rfl hinv1 (by simp [hlt])
    have s2 := haltsWith_step
      (st := { st with pc := off + 2, regs := Function.update st.regs dst 0 })
      (ins := .inc dst (off + 4) (off + 4)) hi2
      ⟨hpre, by omega, by omega⟩ hst2 ⟨hinv1.1, hinv1.2.1⟩ hct
    have s1 := haltsWith_step (st := { st with pc := off + 1 })
      (ins := .zero dst (off + 2)) hi1 ⟨hpre, by omega⟩ hst1
      ⟨hinv.1, hinv.2.1⟩ s2
    have s0 := haltsWith_step (ins := .cmpLt r1 r2 (off + 1) (off + 3)) (hpc ▸ hi0)
      ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
    exact haltsWith_mono (by dsimp only; omega) s0
  · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 3 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hlt]
    have hst3 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 3 } =
        Sum.inr { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi3, hpre]
    have hct := hcont { st with pc := off + 4, regs := Function.update st.regs dst 0 }
      rfl hinv0 (by simp [hlt])
    have s3 := haltsWith_step (st := { st with pc := off + 3 }) (ins := .zero dst (off + 4)) hi3
      ⟨hpre, by omega⟩ hst3 ⟨hinv0.1, hinv0.2.1⟩ hct
    have s0 := haltsWith_step (ins := .cmpLt r1 r2 (off + 1) (off + 3)) (hpc ▸ hi0)
      ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s3
    exact haltsWith_mono (by dsimp only; omega) s0

/-- Sets `dst := if regs r1 = regs r2 then 1 else 0` in ≤ 4 steps. -/
def cmpEqToRegProg {R : ℕ} (dst r1 r2 : Fin R) : List (WordInstr R) :=
  [.cmpLt r1 r2 4 1, .cmpLt r2 r1 4 2, .zero dst 3, .inc dst 5 5, .zero dst 5]

@[simp]
theorem cmpEqToRegProg_length {R : ℕ} (dst r1 r2 : Fin R) :
    (cmpEqToRegProg dst r1 r2).length = 5 := rfl

theorem blockOk_cmpEqToReg {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (cmpEqToRegProg dst r1 r2) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (if st.regs r1 = st.regs r2 then 1 else 0) })
      (fun _ => 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  simp only [cmpEqToRegProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .cmpLt r1 r2 4 1) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .cmpLt r2 r1 4 2) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .zero dst 3) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .inc dst 5 5) hrel (i := 3) (by simp) rfl
  have hi4 := relocatesTo_at (ins := .zero dst 5) hrel (i := 4) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3 hi4
  rw [Nat.add_zero] at hi0
  have h1lt2 : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre
    omega
  have hinv0 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 5, regs := Function.update st.regs dst 0 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  have hinv1 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 5, regs := Function.update st.regs dst 1 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp [h1lt2]
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  by_cases hlt1 : st.regs r1 < st.regs r2
  · have hne : st.regs r1 ≠ st.regs r2 := by omega
    have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 4 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hlt1]
    have hst4 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 4 } =
        Sum.inr { st with pc := off + 5, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi4, hpre]
    have hct := hcont { st with pc := off + 5, regs := Function.update st.regs dst 0 }
      rfl hinv0 (by simp [hne])
    have s4 := haltsWith_step (st := { st with pc := off + 4 })
      (ins := .zero dst (off + 5)) hi4 ⟨hpre, by omega⟩ hst4
      ⟨hinv0.1, hinv0.2.1⟩ hct
    have s0 := haltsWith_step (ins := .cmpLt r1 r2 (off + 4) (off + 1)) (hpc ▸ hi0)
      ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s4
    exact haltsWith_mono (by dsimp only; omega) s0
  · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hlt1]
    by_cases hlt2 : st.regs r2 < st.regs r1
    · have hne : st.regs r1 ≠ st.regs r2 := by omega
      have hst1 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 1 } =
          Sum.inr { st with pc := off + 4 } := by
        simp [stepWordInstr, hi1, hpre, hlt2]
      have hst4 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 4 } =
          Sum.inr { st with pc := off + 5, regs := Function.update st.regs dst 0 } := by
        simp [stepWordInstr, hi4, hpre]
      have hct := hcont { st with pc := off + 5, regs := Function.update st.regs dst 0 }
        rfl hinv0 (by simp [hne])
      have s4 := haltsWith_step (st := { st with pc := off + 4 })
        (ins := .zero dst (off + 5)) hi4 ⟨hpre, by omega⟩ hst4
        ⟨hinv0.1, hinv0.2.1⟩ hct
      have s1 := haltsWith_step (st := { st with pc := off + 1 })
        (ins := .cmpLt r2 r1 (off + 4) (off + 2)) hi1
        ⟨hpre, by omega, by omega⟩ hst1 ⟨hinv.1, hinv.2.1⟩ s4
      have s0 := haltsWith_step (ins := .cmpLt r1 r2 (off + 4) (off + 1)) (hpc ▸ hi0)
        ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
      exact haltsWith_mono (by dsimp only; omega) s0
    · have heq : st.regs r1 = st.regs r2 := by omega
      have hst1 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 1 } =
          Sum.inr { st with pc := off + 2 } := by
        simp [stepWordInstr, hi1, hpre, hlt2]
      have hst2 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 2 } =
          Sum.inr { st with pc := off + 3, regs := Function.update st.regs dst 0 } := by
        simp [stepWordInstr, hi2, hpre]
      have hst3 : stepWordInstr prog dataBits M witBits wLen
          { st with pc := off + 3, regs := Function.update st.regs dst 0 } =
          Sum.inr { st with pc := off + 5, regs := Function.update st.regs dst 1 } := by
        simp only [stepWordInstr, hi3, hpre, ↓reduceIte, Function.update_self, Function.update_idem]
        rw [if_neg (by omega), wordMask, Nat.mod_eq_of_lt h1lt2]
      have hct := hcont { st with pc := off + 5, regs := Function.update st.regs dst 1 }
        rfl hinv1 (by simp [heq])
      have s3 := haltsWith_step
        (st := { st with pc := off + 3, regs := Function.update st.regs dst 0 })
        (ins := .inc dst (off + 5) (off + 5)) hi3
        ⟨hpre, by omega, by omega⟩ hst3 ⟨hinv1.1, hinv1.2.1⟩ hct
      have s2 := haltsWith_step (st := { st with pc := off + 2 })
        (ins := .zero dst (off + 3)) hi2 ⟨hpre, by omega⟩ hst2
        ⟨hinv.1, hinv.2.1⟩ s3
      have s1 := haltsWith_step (st := { st with pc := off + 1 })
        (ins := .cmpLt r2 r1 (off + 4) (off + 2)) hi1
        ⟨hpre, by omega, by omega⟩ hst1 ⟨hinv.1, hinv.2.1⟩ s2
      have s0 := haltsWith_step (ins := .cmpLt r1 r2 (off + 4) (off + 1)) (hpc ▸ hi0)
        ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
      exact haltsWith_mono (by dsimp only; omega) s0

/-- Sets `dst := if regs src = 0 then 1 else 0` in ≤ 3 steps. -/
def notBoolProg {R : ℕ} (dst src : Fin R) : List (WordInstr R) :=
  [.jz src 1 3, .zero dst 2, .inc dst 4 4, .zero dst 4]

@[simp]
theorem notBoolProg_length {R : ℕ} (dst src : Fin R) : (notBoolProg dst src).length = 4 := rfl

theorem blockOk_notBool {R : ℕ} (dst src : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (notBoolProg dst src) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (if st.regs src = 0 then 1 else 0) })
      (fun _ => 3) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  simp only [notBoolProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .jz src 1 3) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .zero dst 2) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .inc dst 4 4) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .zero dst 4) hrel (i := 3) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3
  rw [Nat.add_zero] at hi0
  have h1lt2 : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre
    omega
  have hinv0 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  have hinv1 : WordStateInv M wLen maxW maxMem
      { st with pc := off + 4, regs := Function.update st.regs dst 1 } := by
    refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
    by_cases hj : j = dst
    · subst hj; simp [h1lt2]
    · simp [Function.update_of_ne hj, hinv.2.2.1 j]
  by_cases hz : st.regs src = 0
  · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hz]
    have hst1 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 1 } =
        Sum.inr { st with pc := off + 2, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi1, hpre]
    have hst2 : stepWordInstr prog dataBits M witBits wLen
        { st with pc := off + 2, regs := Function.update st.regs dst 0 } =
        Sum.inr { st with pc := off + 4, regs := Function.update st.regs dst 1 } := by
      simp only [stepWordInstr, hi2, hpre, ↓reduceIte, Function.update_self, Function.update_idem]
      rw [if_neg (by omega), wordMask, Nat.mod_eq_of_lt h1lt2]
    have hct := hcont { st with pc := off + 4, regs := Function.update st.regs dst 1 }
      rfl hinv1 (by simp [hz])
    have s2 := haltsWith_step
      (st := { st with pc := off + 2, regs := Function.update st.regs dst 0 })
      (ins := .inc dst (off + 4) (off + 4)) hi2
      ⟨hpre, by omega, by omega⟩ hst2 ⟨hinv1.1, hinv1.2.1⟩ hct
    have s1 := haltsWith_step (st := { st with pc := off + 1 })
      (ins := .zero dst (off + 2)) hi1 ⟨hpre, by omega⟩ hst1
      ⟨hinv.1, hinv.2.1⟩ s2
    have s0 := haltsWith_step (ins := .jz src (off + 1) (off + 3)) (hpc ▸ hi0)
      ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
    exact haltsWith_mono (by dsimp only; omega) s0
  · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 3 } := by
      simp [stepWordInstr, hpc, hi0, hpre, hz]
    have hst3 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 3 } =
        Sum.inr { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi3, hpre]
    have hct := hcont { st with pc := off + 4, regs := Function.update st.regs dst 0 }
      rfl hinv0 (by simp [hz])
    have s3 := haltsWith_step (st := { st with pc := off + 3 }) (ins := .zero dst (off + 4)) hi3
      ⟨hpre, by omega⟩ hst3 ⟨hinv0.1, hinv0.2.1⟩ hct
    have s0 := haltsWith_step (ins := .jz src (off + 1) (off + 3)) (hpc ▸ hi0)
      ⟨hpre, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s3
    exact haltsWith_mono (by dsimp only; omega) s0

/-- Loads constant `val` into `dst`. -/
def loadConstProg {R : ℕ} (dst : Fin R) : ℕ → List (WordInstr R)
  | 0 => [.zero dst 1]
  | n + 1 =>
    let pre := loadConstProg dst ((n + 1) / 2)
    if (n + 1) % 2 = 0 then seqProg pre [.shl1 dst dst 1]
    else seqProg (seqProg pre [.shl1 dst dst 1]) [.inc dst 1 1]
termination_by val => val
decreasing_by omega

theorem loadConstProg_length_le {R : ℕ} (dst : Fin R) (val : ℕ) :
    (loadConstProg dst val).length ≤ 3 * Nat.clog 2 (val + 1) + 1 := by
  induction val using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero => simp [loadConstProg]
    | succ v' =>
      have hdiv : (v' + 1) / 2 < v' + 1 := by omega
      have ih' := ih ((v' + 1) / 2) hdiv
      have hclog : Nat.clog 2 (v' + 1 + 1) = Nat.clog 2 ((v' + 1) / 2 + 1) + 1 := by
        rw [Nat.clog_of_one_lt (by omega) (by omega)]
        congr 2; omega
      rw [loadConstProg, hclog]
      split_ifs <;> simp [seqProg_length] <;> omega

theorem blockOk_loadConst {R : ℕ} (dst : Fin R) (val : ℕ) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (loadConstProg dst val) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ val < 2 ^ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst val })
      (fun _ => 3 * Nat.clog 2 (val + 1) + 1) := by
  induction val using Nat.strong_induction_on with
  | h v ih =>
    cases v with
    | zero =>
      have h0 : loadConstProg dst 0 = [.zero dst 1] := by simp [loadConstProg]
      rw [h0]
      exact blockOk_mono (fun _ h => h.1)
        (fun st st' _ hp => hp)
        (fun _ _ => by simp)
        (blockOk_zero dst)
    | succ v' =>
      have hdiv : (v' + 1) / 2 < v' + 1 := by omega
      have ih' := ih ((v' + 1) / 2) hdiv
      have ihw := blockOk_mono (Pre' := fun st => 1 ≤ st.width ∧ v' + 1 < 2 ^ st.width)
        (fun _ h => ⟨h.1, by omega⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _) ih'
      have hclog : Nat.clog 2 (v' + 1 + 1) = Nat.clog 2 ((v' + 1) / 2 + 1) + 1 := by
        rw [Nat.clog_of_one_lt (by omega) (by omega)]
        congr 2; omega
      rw [loadConstProg]
      by_cases heven : (v' + 1) % 2 = 0
      · rw [if_pos heven]
        have hstep1 := blockOk_seq (Bseq := fun _ => 3 * Nat.clog 2 (v' + 1 + 1) + 1)
          ihw (blockOk_shl1 dst dst)
          (fun _ st1 hpre hp1 => by
            rw [hp1]
            refine ⟨hpre.1, ?_⟩
            simp only [Function.update_self]
            omega)
          (fun _ _ => by rw [hclog]; omega)
          (fun _ _ _ _ => by rw [hclog]; omega)
        refine blockOk_mono (fun _ h => h) (fun st st'' hpre h => ?_)
          (fun _ _ => le_refl _) hstep1
        rcases h with ⟨st1, h1, h2⟩
        rw [h2, h1]
        simp only [Function.update_idem]
        have hval : 2 * Function.update st.regs dst ((v' + 1) / 2) dst = v' + 1 := by
          simp only [Function.update_self]; omega
        rw [hval]
      · rw [if_neg heven]
        have hstep1 := blockOk_seq (Bseq := fun _ => 3 * Nat.clog 2 ((v' + 1) / 2 + 1) + 2)
          ihw (blockOk_shl1 dst dst)
          (fun _ st1 hpre hp1 => by
            rw [hp1]
            refine ⟨hpre.1, ?_⟩
            simp only [Function.update_self]
            omega)
          (fun _ _ => by omega)
          (fun _ _ _ _ => by omega)
        have hstep2 := blockOk_seq (Bseq := fun _ => 3 * Nat.clog 2 (v' + 1 + 1) + 1)
          hstep1 (blockOk_inc dst)
          (fun _ st2 hpre h => by
            rcases h with ⟨st1, h1, h2⟩
            rw [h2, h1]
            refine ⟨hpre.1, ?_⟩
            simp only [Function.update_self]
            omega)
          (fun _ _ => by rw [hclog]; omega)
          (fun _ _ _ _ => by rw [hclog]; omega)
        refine blockOk_mono (fun _ h => h) (fun st st'' hpre h => ?_)
          (fun _ _ => le_refl _) hstep2
        rcases h with ⟨st2, ⟨st1, h1, h2⟩, h3⟩
        rw [h3, h2, h1]
        simp only [Function.update_idem]
        have hval : Function.update st.regs dst
            (2 * Function.update st.regs dst ((v' + 1) / 2) dst) dst + 1 = v' + 1 := by
          simp only [Function.update_self]; omega
        rw [hval]

end SmallHelpers

section ArithmeticAndBitMacros

/-- Unconditional modular addition `dst := wordMask W (regs r1 + regs r2)`. -/
theorem blockOk_add_mod {R : ℕ} (dst r1 r2 : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.add dst r1 r2 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 + st.regs r2)) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hlt : wordMask st.width (st.regs r1 + st.regs r2) < 2 ^ st.width :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (wordMask st.width (st.regs r1 + st.regs r2)) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simpa using hlt
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

/-- Unconditional modular left shift `dst := wordMask W (regs src * 2)`. -/
theorem blockOk_shl1_mod {R : ℕ} (dst src : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk [.shl1 dst src 1] dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst (wordMask st.width (st.regs src * 2)) })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hlt : wordMask st.width (st.regs src * 2) < 2 ^ st.width :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    refine ⟨{ st with
        pc := off + 1
        regs := Function.update st.regs dst (wordMask st.width (st.regs src * 2)) },
      ?_, rfl, ?_, rfl⟩
    · simp [stepWordInstr, hpc, hins, shiftWordInstr, hpre]
    · refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => absurd h (by dsimp only; omega)⟩
      dsimp only
      by_cases hj : j = dst
      · subst hj; simpa using hlt
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]

/-- No-op empty block (`0` steps). -/
theorem blockOk_nop {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk ([] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun _ => True)
      (fun st st' => st' = { st with pc := st'.pc })
      (fun _ => 0) := by
  intro prog off st b remFuel _ _ hpc hinv _ hcont
  simpa using hcont st (by simpa using hpc) hinv rfl

private theorem xor_and_eq_or (a b : ℕ) : (a ^^^ b) ^^^ (a &&& b) = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl

/-- Computes `dst := regs r1 ||| regs r2` in `3` steps (`tmp ∉ {dst, r1, r2}`). -/
def borProg {R : ℕ} (dst r1 r2 tmp : Fin R) : List (WordInstr R) :=
  [.band tmp r1 r2 1, .bxor dst r1 r2 2, .bxor dst dst tmp 3]

@[simp]
theorem borProg_length {R : ℕ} (dst r1 r2 tmp : Fin R) : (borProg dst r1 r2 tmp).length = 3 := rfl

theorem blockOk_bor {R : ℕ} (dst r1 r2 tmp : Fin R) (hdt : dst ≠ tmp)
    (hr1t : tmp ≠ r1) (hr2t : tmp ≠ r2) {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk (borProg dst r1 r2 tmp) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = (st.regs r1 ||| st.regs r2) ∧
        (∀ r, r ≠ dst → r ≠ tmp → st'.regs r = st.regs r))
      (fun _ => 3) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  have h1 : BlockOk ([.band tmp r1 r2 1] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tmp (wordMask s.width (s.regs r1 &&& s.regs r2)) })
      (fun _ => 1) := blockOk_band tmp r1 r2
  have h2 := blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
    h1 (blockOk_bxor dst r1 r2)
    (fun _ s1 hp hs1 => by rw [hs1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have h3 := blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 1) (Bseq := fun _ => 3)
    h2 (blockOk_bxor dst dst tmp)
    (fun _ s2 hp ⟨_, hs1, hs2⟩ => by rw [hs2, hs1]; exact hp)
    (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  refine h3 prog off st b remFuel hrel hlen hpc hinv hpre
    (fun st' hpc' hinv' ⟨st2, ⟨st1, hst1, hst2⟩, hst3⟩ => ?_)
  have hr1lt := hinv.2.2.1 r1
  have hr2lt := hinv.2.2.1 r2
  have handLt : (st.regs r1 &&& st.regs r2) < 2 ^ st.width :=
    Nat.lt_of_le_of_lt Nat.and_le_left hr1lt
  have hxorLt : (st.regs r1 ^^^ st.regs r2) < 2 ^ st.width :=
    Nat.xor_lt_two_pow hr1lt hr2lt
  have horLt : (st.regs r1 ||| st.regs r2) < 2 ^ st.width :=
    Nat.or_lt_two_pow hr1lt hr2lt
  have hr1' : Function.update st.regs tmp (wordMask st.width (st.regs r1 &&& st.regs r2)) r1 =
      st.regs r1 := Function.update_of_ne hr1t.symm _ _
  have hr2' : Function.update st.regs tmp (wordMask st.width (st.regs r1 &&& st.regs r2)) r2 =
      st.regs r2 := Function.update_of_ne hr2t.symm _ _
  refine hcont st' hpc' hinv' ?_
  rw [hst3, hst2, hst1]
  have hd1 : Function.update (Function.update (Function.update st.regs tmp
      (wordMask st.width (st.regs r1 &&& st.regs r2))) dst
      (wordMask st.width (Function.update st.regs tmp
        (wordMask st.width (st.regs r1 &&& st.regs r2)) r1 ^^^
        Function.update st.regs tmp
          (wordMask st.width (st.regs r1 &&& st.regs r2)) r2))) dst
      (wordMask st.width (Function.update (Function.update st.regs tmp
        (wordMask st.width (st.regs r1 &&& st.regs r2))) dst
        (wordMask st.width (Function.update st.regs tmp
          (wordMask st.width (st.regs r1 &&& st.regs r2)) r1 ^^^
          Function.update st.regs tmp
            (wordMask st.width (st.regs r1 &&& st.regs r2)) r2)) dst ^^^
        Function.update (Function.update st.regs tmp
          (wordMask st.width (st.regs r1 &&& st.regs r2))) dst
          (wordMask st.width (Function.update st.regs tmp
            (wordMask st.width (st.regs r1 &&& st.regs r2)) r1 ^^^
            Function.update st.regs tmp
              (wordMask st.width (st.regs r1 &&& st.regs r2)) r2)) tmp)) dst =
      st.regs r1 ||| st.regs r2 := by
    simp only [Function.update_self, Function.update_of_ne hdt.symm, hr1', hr2']
    simp only [wordMask]
    rw [Nat.mod_eq_of_lt handLt, Nat.mod_eq_of_lt hxorLt, xor_and_eq_or, Nat.mod_eq_of_lt horLt]
  refine ⟨rfl, rfl, rfl, rfl, hd1, fun r hrd hrt => ?_⟩
  simp [Function.update_of_ne hrd, Function.update_of_ne hrt]

/-- Conditional jump on `regs r1 < regs r2`. Uses scratch `rCmp` disjoint from preserved set. -/
def ifLtRegProg {R : ℕ} (rCmp r1 r2 : Fin R) (bThen bElse : List (WordInstr R)) :
    List (WordInstr R) :=
  seqProg (cmpLtToRegProg rCmp r1 r2) (ifRegNzProg rCmp bThen bElse)

@[simp]
theorem ifLtRegProg_length {R : ℕ} (rCmp r1 r2 : Fin R) (bThen bElse : List (WordInstr R)) :
    (ifLtRegProg rCmp r1 r2 bThen bElse).length =
      4 + (2 + bThen.length + bElse.length) := by
  simp [ifLtRegProg]

theorem blockOk_ifLtReg {R : ℕ} {rCmp r1 r2 : Fin R} {bThen bElse : List (WordInstr R)}
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre : WordState R → Prop} {Post : WordState R → WordState R → Prop}
    {BThen BElse BIf : WordState R → ℕ}
    (hW1 : ∀ st, Pre st → 1 ≤ st.width)
    (hW1Post : ∀ st st', Pre st → Post st st' → 1 ≤ st'.width)
    (hPcPre : ∀ st p, Pre st → Pre { st with pc := p })
    (hPcPost : ∀ st p1 p2 st', Post { st with pc := p1 } st' → Post st { st' with pc := p2 })
    (hPcBThen : ∀ st p, BThen { st with pc := p } ≤ BThen st)
    (hPcBElse : ∀ st p, BElse { st with pc := p } ≤ BElse st)
    (hCmpPre : ∀ st, Pre st → st.regs r1 < st.regs r2 →
      Pre { st with regs := Function.update st.regs rCmp 1 })
    (hCmpPreGe : ∀ st, Pre st → ¬ st.regs r1 < st.regs r2 →
      Pre { st with regs := Function.update st.regs rCmp 0 })
    (hCmpPost : ∀ st st', Pre st → st.regs r1 < st.regs r2 →
      Post { st with regs := Function.update st.regs rCmp 1 } st' → Post st st')
    (hCmpPostGe : ∀ st st', Pre st → ¬ st.regs r1 < st.regs r2 →
      Post { st with regs := Function.update st.regs rCmp 0 } st' → Post st st')
    (hokThen : BlockOk bThen dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ st.regs rCmp ≠ 0) Post BThen)
    (hokElse : BlockOk bElse dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ st.regs rCmp = 0) Post BElse)
    (hBThen : ∀ st, Pre st → st.regs r1 < st.regs r2 →
      BThen { st with regs := Function.update st.regs rCmp 1 } + 6 ≤ BIf st)
    (hBElse : ∀ st, Pre st → ¬ st.regs r1 < st.regs r2 →
      BElse { st with regs := Function.update st.regs rCmp 0 } + 5 ≤ BIf st) :
    BlockOk (ifLtRegProg rCmp r1 r2 bThen bElse) dataBits M witBits wLen maxW maxMem
      Pre Post BIf := by
  unfold ifLtRegProg
  have hIf : BlockOk (ifRegNzProg rCmp bThen bElse) dataBits M witBits wLen maxW maxMem
      Pre Post (fun st => if st.regs rCmp = 0 then BElse st + 1 else BThen st + 2) :=
    blockOk_ifRegNz hW1 hW1Post hPcPre hPcPost hPcBThen hPcBElse hokThen hokElse
      (fun _ _ h => by simp [h]) (fun _ _ h => by simp [h])
  have hseq := blockOk_seq (B1 := fun _ => 3)
    (B2 := fun st => if st.regs rCmp = 0 then BElse st + 1 else BThen st + 2) (Bseq := BIf)
    (blockOk_mono hW1 (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_cmpLtToReg rCmp r1 r2))
    hIf
    (fun st st1 hpre h1 => by
      rw [h1]
      by_cases hlt : st.regs r1 < st.regs r2
      · simpa [hlt] using hPcPre _ st1.pc (hCmpPre st hpre hlt)
      · simpa [hlt] using hPcPre _ st1.pc (hCmpPreGe st hpre hlt))
    (fun st hpre => by
      by_cases hlt : st.regs r1 < st.regs r2
      · have := hBThen st hpre hlt; omega
      · have := hBElse st hpre hlt; omega)
    (fun st st1 hpre h1 => by
      rw [h1]
      by_cases hlt : st.regs r1 < st.regs r2
      · simp only [hlt, ↓reduceIte, Function.update_self, one_ne_zero]
        have hle := hPcBThen { st with regs := Function.update st.regs rCmp 1 } st1.pc
        dsimp only at hle
        have hb := hBThen st hpre hlt
        omega
      · simp only [hlt, ↓reduceIte, Function.update_self]
        have hle := hPcBElse { st with regs := Function.update st.regs rCmp 0 } st1.pc
        dsimp only at hle
        have hb := hBElse st hpre hlt
        omega)
  exact blockOk_mono (fun _ h => h) (fun st st'' hpre ⟨st1, h1, h2⟩ => by
    rw [h1] at h2
    by_cases hlt : st.regs r1 < st.regs r2
    · simp only [hlt, ↓reduceIte] at h2
      exact hCmpPost st st'' hpre hlt (hPcPost _ st1.pc st''.pc st'' h2)
    · simp only [hlt, ↓reduceIte] at h2
      exact hCmpPostGe st st'' hpre hlt (hPcPost _ st1.pc st''.pc st'' h2))
    (fun _ _ => le_refl _) hseq

/-- Exact `<`-branch combinator passing `s.regs r1 < s.regs r2` into `bThen` and
`¬ s.regs r1 < s.regs r2` into `bElse`, without requiring `Pre` to constrain `rCmp` on entry. -/
theorem blockOk_ifLtRegExact {R : ℕ} {rCmp r1 r2 : Fin R} {bThen bElse : List (WordInstr R)}
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {Pre : WordState R → Prop} {Post : WordState R → WordState R → Prop}
    {BThen BElse BIf : WordState R → ℕ}
    (hc1 : rCmp ≠ r1) (hc2 : rCmp ≠ r2)
    (hW1 : ∀ st, Pre st → 1 ≤ st.width)
    (hW1Post : ∀ st st', Pre st → Post st st' → 1 ≤ st'.width)
    (hPcPre : ∀ st p, Pre st → Pre { st with pc := p })
    (hPcPost : ∀ st p1 p2 st', Post { st with pc := p1 } st' → Post st { st' with pc := p2 })
    (hPcBThen : ∀ st p, BThen { st with pc := p } ≤ BThen st)
    (hPcBElse : ∀ st p, BElse { st with pc := p } ≤ BElse st)
    (hCmpPre : ∀ st v, Pre st → Pre { st with regs := Function.update st.regs rCmp v })
    (hCmpPost : ∀ st v st', Pre st →
      Post { st with regs := Function.update st.regs rCmp v } st' → Post st st')
    (hokThen : BlockOk bThen dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ st.regs r1 < st.regs r2 ∧ st.regs rCmp ≠ 0) Post BThen)
    (hokElse : BlockOk bElse dataBits M witBits wLen maxW maxMem
      (fun st => Pre st ∧ ¬ st.regs r1 < st.regs r2 ∧ st.regs rCmp = 0) Post BElse)
    (hBThen : ∀ st, Pre st → st.regs r1 < st.regs r2 →
      BThen { st with regs := Function.update st.regs rCmp 1 } + 6 ≤ BIf st)
    (hBElse : ∀ st, Pre st → ¬ st.regs r1 < st.regs r2 →
      BElse { st with regs := Function.update st.regs rCmp 0 } + 5 ≤ BIf st) :
    BlockOk (ifLtRegProg rCmp r1 r2 bThen bElse) dataBits M witBits wLen maxW maxMem
      Pre Post BIf := by
  unfold ifLtRegProg
  let MidPre : WordState R → Prop := fun s =>
    Pre s ∧ (s.regs rCmp ≠ 0 ↔ s.regs r1 < s.regs r2)
  have hIf : BlockOk (ifRegNzProg rCmp bThen bElse) dataBits M witBits wLen maxW maxMem
      MidPre Post (fun s => if s.regs rCmp = 0 then BElse s + 1 else BThen s + 2) :=
    blockOk_ifRegNz (Pre := MidPre) (Post := Post)
      (fun _ h => hW1 _ h.1) (fun _ _ h hp => hW1Post _ _ h.1 hp)
      (fun _ p ⟨h1, h2⟩ => ⟨hPcPre _ p h1, h2⟩)
      (fun _ p1 p2 st' hp => hPcPost _ p1 p2 st' hp)
      hPcBThen hPcBElse
      (blockOk_mono (fun _ ⟨⟨h1, h2⟩, hnz⟩ => ⟨h1, h2.mp hnz, hnz⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hokThen)
      (blockOk_mono (fun _ ⟨⟨h1, h2⟩, hz⟩ => ⟨h1, fun hlt => absurd hz (h2.mpr hlt), hz⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) hokElse)
      (fun _ _ h => by simp [h]) (fun _ _ h => by simp [h])
  have hseq := blockOk_seq (B1 := fun _ => 3)
    (B2 := fun st => if st.regs rCmp = 0 then BElse st + 1 else BThen st + 2) (Bseq := BIf)
    (blockOk_mono hW1 (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_cmpLtToReg rCmp r1 r2))
    hIf
    (fun st st1 hpre h1 => by
      rw [h1]
      refine ⟨hPcPre _ st1.pc (hCmpPre st _ hpre), ?_⟩
      simp only [Function.update_self, Function.update_of_ne hc1.symm,
        Function.update_of_ne hc2.symm]
      by_cases hlt : st.regs r1 < st.regs r2 <;> simp [hlt])
    (fun st hpre => by
      by_cases hlt : st.regs r1 < st.regs r2
      · have := hBThen st hpre hlt; omega
      · have := hBElse st hpre hlt; omega)
    (fun st st1 hpre h1 => by
      rw [h1]
      by_cases hlt : st.regs r1 < st.regs r2
      · simp only [hlt, ↓reduceIte, Function.update_self, one_ne_zero]
        have hle := hPcBThen { st with regs := Function.update st.regs rCmp 1 } st1.pc
        dsimp only at hle
        have hb := hBThen st hpre hlt
        omega
      · simp only [hlt, ↓reduceIte, Function.update_self]
        have hle := hPcBElse { st with regs := Function.update st.regs rCmp 0 } st1.pc
        dsimp only at hle
        have hb := hBElse st hpre hlt
        omega)
  exact blockOk_mono (fun _ h => h) (fun st st'' hpre ⟨st1, h1, h2⟩ => by
    rw [h1] at h2
    exact hCmpPost st _ st'' hpre (hPcPost _ st1.pc st''.pc st'' h2))
    (fun _ _ => le_refl _) hseq

/-- Sets `dst := wordMask W (regs r1 * regs r2)` in `O(W)` steps.
Requires `{dst, tA, tB, tBit, tOne}` pairwise distinct and disjoint from `{r1, r2}`. -/
def mulProg {R : ℕ} (dst r1 r2 tA tB tBit tOne : Fin R) : List (WordInstr R) :=
  let init := seqProg
    (seqProg [.zero dst 1] [.copy tA r1 1])
    (seqProg [.copy tB r2 1] (seqProg [.zero tOne 1] [.inc tOne 1 1]))
  let body := seqProg
    (seqProg [.band tBit tB tOne 1] (ifRegNzProg tBit [.add dst dst tA 1] []))
    (seqProg [.shl1 tA tA 1] [.shr1 tB tB 1])
  seqProg init (whileRegNzProg [] tB body)

theorem mulProg_length_le {R : ℕ} (dst r1 r2 tA tB tBit tOne : Fin R) :
    (mulProg dst r1 r2 tA tB tBit tOne).length ≤ 14 := by
  simp [mulProg]

theorem blockOk_mul {R : ℕ} (dst r1 r2 tA tB tBit tOne : Fin R)
    (hdA : dst ≠ tA) (hdB : dst ≠ tB) (hdBit : dst ≠ tBit) (hdO : dst ≠ tOne)
    (hAB : tA ≠ tB) (hABit : tA ≠ tBit) (hAO : tA ≠ tOne)
    (hBBit : tB ≠ tBit) (hBO : tB ≠ tOne) (hBitO : tBit ≠ tOne)
    (hr1d : r1 ≠ dst)
    (hr2d : r2 ≠ dst) (hr2A : r2 ≠ tA)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (mulProg dst r1 r2 tA tB tBit tOne) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = wordMask st.width (st.regs r1 * st.regs r2) ∧
        (∀ r, r ≠ dst → r ≠ tA → r ≠ tB → r ≠ tBit → r ≠ tOne → st'.regs r = st.regs r))
      (fun st => 6 + (st.width + 1) * 11) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let init := seqProg
    (seqProg ([.zero dst 1] : List (WordInstr R)) [.copy tA r1 1])
    (seqProg [.copy tB r2 1] (seqProg [.zero tOne 1] [.inc tOne 1 1]))
  let body := seqProg
    (seqProg ([.band tBit tB tOne 1] : List (WordInstr R))
      (ifRegNzProg tBit [.add dst dst tA 1] []))
    (seqProg [.shl1 tA tA 1] [.shr1 tB tB 1])
  let P0 := wordMask st.width (st.regs r1 * st.regs r2)
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs tOne = 1 ∧ s.regs tB < 2 ^ s.width ∧
    wordMask s.width (s.regs dst + s.regs tA * s.regs tB) = P0 ∧
    (∀ r, r ≠ dst → r ≠ tA → r ≠ tB → r ≠ tBit → r ≠ tOne → s.regs r = st.regs r)
  have h1lt : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre; omega
  have hinit1 : BlockOk (seqProg ([.zero dst 1] : List (WordInstr R)) [.copy tA r1 1])
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width)
      (fun s s' => ∃ (s1 : WordState R),
        s1 = { s with pc := s1.pc, regs := Function.update s.regs dst 0 } ∧
        s' = { s1 with pc := s'.pc, regs := Function.update s1.regs tA (s1.regs r1) })
      (fun _ => 2) :=
    blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
      (blockOk_zero dst) (blockOk_copy tA r1)
      (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hinit2 : BlockOk (seqProg [.copy tB r2 1] (seqProg ([.zero tOne 1] : List (WordInstr R))
      [.inc tOne 1 1])) dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width)
      (fun s s' => ∃ (s1 : WordState R),
        s1 = { s with pc := s1.pc, regs := Function.update s.regs tB (s.regs r2) } ∧
        ∃ (s2 : WordState R),
          s2 = { s1 with pc := s2.pc, regs := Function.update s1.regs tOne 0 } ∧
          s' = { s2 with pc := s'.pc, regs := Function.update s2.regs tOne (s2.regs tOne + 1) })
      (fun _ => 3) :=
    blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
      (blockOk_copy tB r2)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_zero tOne) (blockOk_inc tOne)
        (fun _ s1 hp h1 => by rw [h1]; exact ⟨hp, by simp; omega⟩)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
      (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hinit : BlockOk init dataBits M witBits wLen maxW maxMem
      (fun s => s = st) (fun _ s' => Inv s') (fun _ => 5) := by
    have hseq := blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 3) (Bseq := fun _ => 5)
      hinit1 hinit2
      (fun _ s1 hp h1 => by
        rcases h1 with ⟨s0, hs0, hs1⟩
        rw [hs1, hs0]
        exact hp)
      (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    refine blockOk_mono (fun s hs => by subst hs; exact hpre) (fun s s' hs h => ?_)
      (fun _ _ => le_refl _) hseq
    subst hs
    rcases h with ⟨s2, ⟨s1, hs1, hs2⟩, ⟨s3, hs3, ⟨s4, hs4, hs5⟩⟩⟩
    rw [hs5, hs4, hs3, hs2, hs1]
    refine ⟨hpre, rfl, rfl, rfl, rfl, by simp,
      by
        simp only [Function.update_self, Function.update_of_ne hBO,
          Function.update_of_ne hr2A, Function.update_of_ne hr2d]
        exact hinv.2.2.1 r2,
      ?_, fun r hrd hrA hrB hrBit hrO => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdB,
        Function.update_of_ne hAB, Function.update_of_ne hdO,
        Function.update_of_ne hAO, Function.update_of_ne hBO,
        Function.update_of_ne hdA, Function.update_of_ne hr1d,
        Function.update_of_ne hr2d, Function.update_of_ne hr2A, P0,
        Nat.zero_add]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrA,
        Function.update_of_ne hrB, Function.update_of_ne hrO]
  have hbody1 : BlockOk (seqProg ([.band tBit tB tOne 1] : List (WordInstr R))
      (ifRegNzProg tBit [.add dst dst tA 1] [])) dataBits M witBits wLen maxW maxMem
      Inv
      (fun s s' => ∃ (s1 : WordState R),
        s1 = { s with
          pc := s1.pc
          regs := Function.update s.regs tBit (s.regs tB &&& s.regs tOne) } ∧
        s' = { s1 with
          pc := s'.pc
          regs := if s1.regs tBit ≠ 0 then
            Function.update s1.regs dst (wordMask s1.width (s1.regs dst + s1.regs tA))
          else s1.regs })
      (fun _ => 4) := by
    have hIf : BlockOk (ifRegNzProg tBit [.add dst dst tA 1] [])
        dataBits M witBits wLen maxW maxMem
        (fun s : WordState R => 1 ≤ s.width)
        (fun s s' : WordState R => s' = { s with
          pc := s'.pc
          regs := if s.regs tBit ≠ 0 then
            Function.update s.regs dst (wordMask s.width (s.regs dst + s.regs tA))
          else s.regs })
        (fun _ => 3) := blockOk_ifRegNz
      (bThen := [.add dst dst tA 1]) (bElse := [])
      (Pre := fun s : WordState R => 1 ≤ s.width)
      (Post := fun s s' : WordState R => s' = { s with
        pc := s'.pc
        regs := if s.regs tBit ≠ 0 then
          Function.update s.regs dst (wordMask s.width (s.regs dst + s.regs tA))
        else s.regs })
      (BThen := fun _ => 1) (BElse := fun _ => 0) (BIf := fun _ => 3)
      (fun _ h => h) (fun _ _ h h' => by rw [h']; exact h)
      (fun _ _ h => h) (fun _ _ _ _ h => by rw [h])
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono (fun _ h => h.1) (fun s s' h h' => by
        rw [h']; simp [h.2]) (fun _ _ => le_refl _) (blockOk_add_mod dst dst tA))
      (blockOk_mono (fun _ _ => trivial) (fun s s' h h' => by
        rw [h']; simp [h.2]) (fun _ _ => le_refl _) blockOk_nop)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    have hBnd : BlockOk ([.band tBit tB tOne 1] : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem Inv
        (fun s s1 => s1 = { s with
          pc := s1.pc
          regs := Function.update s.regs tBit (s.regs tB &&& s.regs tOne) })
        (fun _ => 1) := by
      intro p o s b' rF hr hl hp hi' hpre' hc'
      refine blockOk_band tBit tB tOne p o s b' rF hr hl hp hi' hpre'.1
        (fun s1 hp1 hi1 heq => ?_)
      have htOLt : (s.regs tB &&& s.regs tOne) < 2 ^ s.width :=
        Nat.lt_of_le_of_lt Nat.and_le_left (hi'.2.2.1 tB)
      dsimp only at heq
      unfold wordMask at heq
      rw [Nat.mod_eq_of_lt htOLt] at heq
      exact hc' s1 hp1 hi1 heq
    exact blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3) (Bseq := fun _ => 4)
      hBnd hIf (fun _ s1 h hs1 => by rw [hs1]; exact h.1)
      (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hbody2 : BlockOk (seqProg ([.shl1 tA tA 1] : List (WordInstr R)) [.shr1 tB tB 1])
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width)
      (fun s s' => ∃ (s1 : WordState R), s1 = { s with
        pc := s1.pc, regs := Function.update s.regs tA (wordMask s.width (s.regs tA * 2)) } ∧
        s' = { s1 with pc := s'.pc, regs := Function.update s1.regs tB (s1.regs tB / 2) })
      (fun _ => 2) :=
    blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
      (blockOk_shl1_mod tA tA) (blockOk_shr1 tB tB)
      (fun _ s1 hp hs1 => by rw [hs1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hbody1' : BlockOk (seqProg ([.band tBit tB tOne 1] : List (WordInstr R))
      (ifRegNzProg tBit [.add dst dst tA 1] [])) dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tB ≠ 0)
      (fun s s' => ∃ (s1 : WordState R),
        s1 = { s with
          pc := s1.pc
          regs := Function.update s.regs tBit (s.regs tB &&& s.regs tOne) } ∧
        s' = { s1 with
          pc := s'.pc
          regs := if s1.regs tBit ≠ 0 then
            Function.update s1.regs dst (wordMask s1.width (s1.regs dst + s1.regs tA))
          else s1.regs })
      (fun _ => 4) :=
    blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _) hbody1
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tB ≠ 0)
      (fun sc s' => Inv s' ∧ Nat.clog 2 (s'.regs tB + 1) < Nat.clog 2 (sc.regs tB + 1))
      (fun _ => 6) := by
    have hseq := blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 2) (Bseq := fun _ => 6)
      hbody1' hbody2
      (fun _ _ h hs => by
        rcases hs with ⟨s1, hs1, hsm⟩
        rw [hsm, hs1]; exact h.1.1)
      (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hinvS, hnz⟩ ⟨sm, ⟨s1, hs1, hsm⟩, ⟨s2, hs2, hs'⟩⟩ => ?_)
      (fun _ _ => le_refl _) hseq
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, hone, htbLt, hprod, hpres⟩
    rw [hs', hs2, hsm, hs1]
    have htO : s.regs tB &&& s.regs tOne = s.regs tB % 2 := by
      rw [hone, Nat.and_one_is_mod]
    have hclog : Nat.clog 2 (s.regs tB / 2 + 1) < Nat.clog 2 (s.regs tB + 1) := by
      have h1 := Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < s.regs tB + 1)
      have hdiv : (s.regs tB + 1 + 2 - 1) / 2 = s.regs tB / 2 + 1 := by omega
      rw [h1, hdiv]; omega
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, ?_, ?_, fun r hrd hrA hrB hrBit hrO => ?_⟩, ?_⟩
    · split_ifs <;> simp [Function.update_of_ne hBO.symm, Function.update_of_ne hAO.symm,
        Function.update_of_ne hdO.symm, Function.update_of_ne hBitO.symm, hone]
    · split_ifs <;> simp only [Function.update_self, Function.update_of_ne hBBit,
        Function.update_of_ne hdB.symm, Function.update_of_ne hAB.symm] <;>
        exact lt_of_le_of_lt (Nat.div_le_self _ 2) htbLt
    · split_ifs with hbit
      · have hmod1 : s.regs tB % 2 = 1 := by
          simp only [htO, Function.update_self] at hbit
          have := Nat.mod_two_eq_zero_or_one (s.regs tB); omega
        have hbdiv : s.regs tB = 2 * (s.regs tB / 2) + 1 := by omega
        simp only [Function.update_self, Function.update_of_ne hdB, Function.update_of_ne hdA,
          Function.update_of_ne hAB, Function.update_of_ne hdBit, Function.update_of_ne hABit,
          Function.update_of_ne hAB.symm, Function.update_of_ne hdB.symm,
          Function.update_of_ne hBBit, Function.update_of_ne hdA.symm]
        rw [wordMask] at hprod ⊢
        rw [← hprod, wordMask, wordMask]
        conv_lhs =>
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        conv_rhs => rw [hbdiv]
        congr 1; ring
      · have hmod0 : s.regs tB % 2 = 0 := by
          simp only [htO, Function.update_self, ne_eq, Decidable.not_not] at hbit
          exact hbit
        have hbdiv : s.regs tB = 2 * (s.regs tB / 2) := by omega
        simp only [Function.update_self, Function.update_of_ne hdB, Function.update_of_ne hdA,
          Function.update_of_ne hdBit, Function.update_of_ne hAB, Function.update_of_ne hABit,
          Function.update_of_ne hAB.symm, Function.update_of_ne hBBit]
        rw [wordMask] at hprod ⊢
        rw [← hprod, wordMask]
        conv_lhs =>
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        conv_rhs => rw [hbdiv]
        congr 1; ring
    · split_ifs <;> simp [Function.update_of_ne hrB, Function.update_of_ne hrA,
        Function.update_of_ne hrd, Function.update_of_ne hrBit, hpres r hrd hrA hrB hrBit hrO]
    · split_ifs <;> simpa [Function.update_self, Function.update_of_ne hBBit,
        Function.update_of_ne hdB.symm, Function.update_of_ne hAB.symm] using hclog
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tB)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tB ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tB = 0)
    (Var := fun s => Nat.clog 2 (s.regs tB + 1))
    0 6
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.clog_pos (by decide) (by omega))
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hfull := blockOk_seq (B1 := fun _ => 5)
    (B2 := fun st' => (Nat.clog 2 (st'.regs tB + 1) + 1) * (0 + 6 + 2))
    (Bseq := fun s => 6 + (s.width + 1) * 11)
    hinit hwhile (fun _ _ _ h => h)
    (fun s hs => by subst hs; omega)
    (fun s s1 hs h1 => by
      subst hs
      have hclog : Nat.clog 2 (s1.regs tB + 1) ≤ s.width :=
        Nat.clog_le_of_le_pow (by rw [← h1.2.1]; exact Nat.succ_le_of_lt h1.2.2.2.2.2.2.1)
      have := Nat.mul_le_mul_right 8 (by omega : Nat.clog 2 (s1.regs tB + 1) + 1 ≤ s.width + 1)
      omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hinvEnd, htb0⟩ => ?_)
  rcases hinvEnd with ⟨_, hweq, hmem, hdh, hwh, _, _, hprod, hpres⟩
  have hdst : st'.regs dst = P0 := by
    rw [← hprod, htb0, Nat.mul_zero, Nat.add_zero, wordMask]
    exact (Nat.mod_eq_of_lt (hinv'.2.2.1 dst)).symm
  exact hcont st' hpc' hinv' ⟨hweq, hmem, hdh, hwh, hdst, hpres⟩

/-- Left-shift `dst := wordMask W (regs rA <<< regs rS)`. Requires `dst ≠ tCnt`, `rS ≠ dst`. -/
def shlProg {R : ℕ} (dst rA rS tCnt : Fin R) : List (WordInstr R) :=
  seqProg (seqProg [.copy dst rA 1] [.copy tCnt rS 1])
    (whileRegNzProg [] tCnt (seqProg [.shl1 dst dst 1] [.dec tCnt 1 1]))

theorem blockOk_shl {R : ℕ} (dst rA rS tCnt : Fin R) (hdC : dst ≠ tCnt) (hrSd : rS ≠ dst)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (shlProg dst rA rS tCnt) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = wordMask st.width (st.regs rA <<< st.regs rS) ∧
        (∀ r, r ≠ dst → r ≠ tCnt → st'.regs r = st.regs r))
      (fun st => 3 + (st.regs rS + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let P0 := wordMask st.width (st.regs rA <<< st.regs rS)
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    wordMask s.width (s.regs dst <<< s.regs tCnt) = P0 ∧
    (∀ r, r ≠ dst → r ≠ tCnt → s.regs r = st.regs r)
  have hinit1 : BlockOk (seqProg ([.copy dst rA 1] : List (WordInstr R)) [.copy tCnt rS 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => Inv s' ∧ s'.regs tCnt = st.regs rS) (fun _ => 2) := by
    refine blockOk_mono (fun s hs => by subst hs; exact hpre) (fun s s' hs h => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_copy dst rA) (blockOk_copy tCnt rS)
        (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    subst hs
    rcases h with ⟨s1, hs1, hs2⟩
    rw [hs2, hs1]
    refine ⟨⟨hpre, rfl, rfl, rfl, rfl, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp [Function.update_of_ne hdC, Function.update_of_ne hrSd, P0]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc]
    · simp [Function.update_of_ne hrSd]
  let body := seqProg ([.shl1 dst dst 1] : List (WordInstr R)) [.dec tCnt 1 1]
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tCnt ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs tCnt < sc.regs tCnt) (fun _ => 2) := by
    have hshl1 : BlockOk ([.shl1 dst dst 1] : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem (fun s => Inv s ∧ s.regs tCnt ≠ 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs dst (wordMask s.width (s.regs dst * 2)) })
        (fun _ => 1) :=
      blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_shl1_mod dst dst)
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinvS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        hshl1 (blockOk_dec tCnt)
        (fun _ s1 h hs1 => by
          rw [hs1]; refine ⟨h.1.1, ?_⟩
          simp only [Function.update_of_ne hdC.symm]; exact Nat.pos_of_ne_zero h.2)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, hshift, hpres⟩
    rw [hs', hs1]
    have hcnt : s.regs tCnt = (s.regs tCnt - 1) + 1 := by omega
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdC, Function.update_of_ne hdC.symm]
      rw [wordMask] at hshift ⊢
      rw [← hshift, Nat.shiftLeft_eq, Nat.shiftLeft_eq, wordMask]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      conv_rhs => rw [hcnt, pow_succ']
      congr 1; ring
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc, hpres r hrd hrc]
    · simp only [Function.update_self, Function.update_of_ne hdC.symm]; omega
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tCnt)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tCnt ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tCnt = 0)
    (Var := fun s => s.regs tCnt) 0 2
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hfull := blockOk_seq (B1 := fun _ => 2)
    (B2 := fun st' => (st'.regs tCnt + 1) * (0 + 2 + 2))
    (Bseq := fun s => 3 + (s.regs rS + 1) * 4)
    hinit1 hwhile (fun _ _ _ h => h.1)
    (fun s hs => by subst hs; omega)
    (fun s _ hs ⟨_, hcnt⟩ => by subst hs; rw [hcnt]; omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hinvEnd, hc0⟩ => ?_)
  rcases hinvEnd with ⟨_, hweq, hmem, hdh, hwh, hshift, hpres⟩
  have hdst : st'.regs dst = P0 := by
    rw [← hshift, hc0, Nat.shiftLeft_zero, wordMask]
    exact (Nat.mod_eq_of_lt (hinv'.2.2.1 dst)).symm
  exact hcont st' hpc' hinv' ⟨hweq, hmem, hdh, hwh, hdst, hpres⟩

/-- Right-shift `dst := regs rA >>> regs rS`. Requires `dst ≠ tCnt`, `rS ≠ dst`. -/
def shrProg {R : ℕ} (dst rA rS tCnt : Fin R) : List (WordInstr R) :=
  seqProg (seqProg [.copy dst rA 1] [.copy tCnt rS 1])
    (whileRegNzProg [] tCnt (seqProg [.shr1 dst dst 1] [.dec tCnt 1 1]))

theorem blockOk_shr {R : ℕ} (dst rA rS tCnt : Fin R) (hdC : dst ≠ tCnt) (hrSd : rS ≠ dst)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (shrProg dst rA rS tCnt) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = st.regs rA >>> st.regs rS ∧
        (∀ r, r ≠ dst → r ≠ tCnt → st'.regs r = st.regs r))
      (fun st => 3 + (st.regs rS + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let P0 := st.regs rA >>> st.regs rS
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs dst >>> s.regs tCnt = P0 ∧
    (∀ r, r ≠ dst → r ≠ tCnt → s.regs r = st.regs r)
  have hinit1 : BlockOk (seqProg ([.copy dst rA 1] : List (WordInstr R)) [.copy tCnt rS 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => Inv s' ∧ s'.regs tCnt = st.regs rS) (fun _ => 2) := by
    refine blockOk_mono (fun s hs => by subst hs; exact hpre) (fun s s' hs h => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_copy dst rA) (blockOk_copy tCnt rS)
        (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    subst hs
    rcases h with ⟨s1, hs1, hs2⟩
    rw [hs2, hs1]
    refine ⟨⟨hpre, rfl, rfl, rfl, rfl, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp [Function.update_of_ne hdC, Function.update_of_ne hrSd, P0]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc]
    · simp [Function.update_of_ne hrSd]
  let body := seqProg ([.shr1 dst dst 1] : List (WordInstr R)) [.dec tCnt 1 1]
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tCnt ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs tCnt < sc.regs tCnt) (fun _ => 2) := by
    have hshr1 : BlockOk ([.shr1 dst dst 1] : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem (fun s => Inv s ∧ s.regs tCnt ≠ 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs dst (s.regs dst / 2) })
        (fun _ => 1) :=
      blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_shr1 dst dst)
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinvS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        hshr1 (blockOk_dec tCnt)
        (fun _ s1 h hs1 => by
          rw [hs1]; refine ⟨h.1.1, ?_⟩
          simp only [Function.update_of_ne hdC.symm]; exact Nat.pos_of_ne_zero h.2)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, hshift, hpres⟩
    rw [hs', hs1]
    have hcnt : s.regs tCnt = (s.regs tCnt - 1) + 1 := by omega
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdC, Function.update_of_ne hdC.symm]
      rw [← hshift, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      congr 1; conv_rhs => rw [hcnt, Nat.pow_succ, Nat.mul_comm]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc, hpres r hrd hrc]
    · simp only [Function.update_self, Function.update_of_ne hdC.symm]; omega
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tCnt)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tCnt ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tCnt = 0)
    (Var := fun s => s.regs tCnt) 0 2
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hfull := blockOk_seq (B1 := fun _ => 2)
    (B2 := fun st' => (st'.regs tCnt + 1) * (0 + 2 + 2))
    (Bseq := fun s => 3 + (s.regs rS + 1) * 4)
    hinit1 hwhile (fun _ _ _ h => h.1)
    (fun s hs => by subst hs; omega)
    (fun s _ hs ⟨_, hcnt⟩ => by subst hs; rw [hcnt]; omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hinvEnd, hc0⟩ => ?_)
  rcases hinvEnd with ⟨_, hweq, hmem, hdh, hwh, hshift, hpres⟩
  have hdst : st'.regs dst = P0 := by simpa [hc0] using hshift
  exact hcont st' hpc' hinv' ⟨hweq, hmem, hdh, hwh, hdst, hpres⟩

/-- Bit test `dst := if (regs rA).testBit (regs rI) then 1 else 0`.
Requires `{dst, tCnt, tOne}` pairwise distinct and `rI ≠ dst`. -/
def testBitProg {R : ℕ} (dst rA rI tCnt tOne : Fin R) : List (WordInstr R) :=
  seqProg (shrProg dst rA rI tCnt) (seqProg (loadConstProg tOne 1) [.band dst dst tOne 1])

theorem blockOk_testBit {R : ℕ} (dst rA rI tCnt tOne : Fin R)
    (hdC : dst ≠ tCnt) (hdO : dst ≠ tOne) (hrId : rI ≠ dst)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (testBitProg dst rA rI tCnt tOne) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = (if (st.regs rA).testBit (st.regs rI) then 1 else 0) ∧
        (∀ r, r ≠ dst → r ≠ tCnt → r ≠ tOne → st'.regs r = st.regs r))
      (fun st => 9 + (st.regs rI + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  have h1lt : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre; omega
  have htail : BlockOk (seqProg (loadConstProg tOne 1)
      ([.band dst dst tOne 1] : List (WordInstr R)))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width)
      (fun s s' => s'.width = s.width ∧ s'.mem = s.mem ∧
        s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
        s'.regs dst = (s.regs dst) % 2 ∧
        (∀ r, r ≠ dst → r ≠ tOne → s'.regs r = s.regs r))
      (fun _ => 5) := by
    have hlc1 : BlockOk (loadConstProg tOne 1) dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width)
        (fun s s' => s' = { s with pc := s'.pc, regs := Function.update s.regs tOne 1 })
        (fun _ => 4) :=
      blockOk_mono
        (fun s hs => ⟨hs, by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs; omega⟩)
        (fun _ _ _ h => h) (fun _ _ => by decide) (blockOk_loadConst tOne 1)
    refine blockOk_mono (fun _ h => h)
      (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 1) (Bseq := fun _ => 5)
        hlc1 (blockOk_band dst dst tOne)
        (fun _ s1 h hs1 => by rw [hs1]; exact h)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rw [hs', hs1]
    have hm : (s.regs dst &&& 1) < 2 ^ s.width := by
      rw [Nat.and_one_is_mod]
      have hpow : 2 ≤ 2 ^ s.width := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs
      have h2 : s.regs dst % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun r hrd hro => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdO]
      rw [Nat.and_one_is_mod, wordMask, Nat.mod_eq_of_lt]
      rw [Nat.and_one_is_mod] at hm
      exact hm
    · simp [Function.update_of_ne hrd, Function.update_of_ne hro]
  have hseq := blockOk_seq
    (B1 := fun s => 3 + (s.regs rI + 1) * 4) (B2 := fun _ => 5)
    (Bseq := fun s => 9 + (s.regs rI + 1) * 4)
    (blockOk_shr dst rA rI tCnt hdC hrId) htail
    (fun s _ h1 ⟨hw, _⟩ => by rw [hw]; exact h1)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hseq prog off st b remFuel hrel hlen hpc hinv hpre
    (fun st' hpc' hinv' ⟨s1, hs1, hst'⟩ => ?_)
  rcases hs1 with ⟨hw1, hmem1, hdh1, hwh1, hr1, hpres1⟩
  rcases hst' with ⟨hw2, hmem2, hdh2, hwh2, hr2, hpres2⟩
  have htb : (st.regs rA >>> st.regs rI) % 2 =
      if (st.regs rA).testBit (st.regs rI) then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    cases hmod : (st.regs rA / 2 ^ st.regs rI) % 2 with
    | zero => simp
    | succ k =>
      have hlt : (st.regs rA / 2 ^ st.regs rI) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hk0 : k = 0 := by omega
      subst hk0; simp
  refine hcont st' hpc' hinv' ⟨hw2.trans hw1, hmem2.trans hmem1, hdh2.trans hdh1, hwh2.trans hwh1,
    ?_, fun r hrd hrc hro => ?_⟩
  · rw [hr2, hr1, htb]
  · rw [hpres2 r hrd hro, hpres1 r hrd hrc]

/-- Sets `dst := wordMask W (2 ^ regs rE)` in `5 + (regs rE + 1) * 4` steps.
Requires `dst ≠ tCnt`, `rE ≠ dst`. -/
def pow2Prog {R : ℕ} (dst rE tCnt : Fin R) : List (WordInstr R) :=
  seqProg (seqProg (loadConstProg dst 1) [.copy tCnt rE 1])
    (whileRegNzProg [] tCnt (seqProg [.shl1 dst dst 1] [.dec tCnt 1 1]))

theorem blockOk_pow2 {R : ℕ} (dst rE tCnt : Fin R) (hdC : dst ≠ tCnt) (hrEd : rE ≠ dst)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (pow2Prog dst rE tCnt) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = wordMask st.width (2 ^ st.regs rE) ∧
        (∀ r, r ≠ dst → r ≠ tCnt → st'.regs r = st.regs r))
      (fun st => 6 + (st.regs rE + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let P0 := wordMask st.width (2 ^ st.regs rE)
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    wordMask s.width (s.regs dst * 2 ^ s.regs tCnt) = P0 ∧
    (∀ r, r ≠ dst → r ≠ tCnt → s.regs r = st.regs r)
  have h1lt : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre; omega
  have hinit1 : BlockOk (seqProg (loadConstProg dst 1) ([.copy tCnt rE 1] : List (WordInstr R)))
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => Inv s' ∧ s'.regs tCnt = st.regs rE) (fun _ => 5) := by
    have hlc1 : BlockOk (loadConstProg dst 1) dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ 1 < 2 ^ s.width)
        (fun s s' => s' = { s with pc := s'.pc, regs := Function.update s.regs dst 1 })
        (fun _ => 4) :=
      blockOk_mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => by decide)
        (blockOk_loadConst dst 1)
    refine blockOk_mono (fun s hs => by subst hs; exact ⟨hpre, h1lt⟩) (fun s s' hs h => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 1) (Bseq := fun _ => 5)
        hlc1 (blockOk_copy tCnt rE)
        (fun _ s1 hp h1 => by rw [h1]; exact hp.1) (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    subst hs
    rcases h with ⟨s1, hs1, hs2⟩
    rw [hs2, hs1]
    refine ⟨⟨hpre, rfl, rfl, rfl, rfl, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp [Function.update_of_ne hdC, Function.update_of_ne hrEd, P0]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc]
    · simp [Function.update_of_ne hrEd]
  let body := seqProg ([.shl1 dst dst 1] : List (WordInstr R)) [.dec tCnt 1 1]
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tCnt ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs tCnt < sc.regs tCnt) (fun _ => 2) := by
    have hshl1 : BlockOk ([.shl1 dst dst 1] : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem (fun s => Inv s ∧ s.regs tCnt ≠ 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs dst (wordMask s.width (s.regs dst * 2)) })
        (fun _ => 1) :=
      blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_shl1_mod dst dst)
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinvS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        hshl1 (blockOk_dec tCnt)
        (fun _ s1 h hs1 => by
          rw [hs1]; refine ⟨h.1.1, ?_⟩
          simp only [Function.update_of_ne hdC.symm]; exact Nat.pos_of_ne_zero h.2)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, hpow, hpres⟩
    rw [hs', hs1]
    have hcnt : s.regs tCnt = (s.regs tCnt - 1) + 1 := by omega
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, fun r hrd hrc => ?_⟩, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdC, Function.update_of_ne hdC.symm]
      rw [wordMask] at hpow ⊢
      rw [← hpow, wordMask]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      conv_rhs => rw [hcnt, pow_succ']
      congr 1; ring
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrc, hpres r hrd hrc]
    · simp only [Function.update_self, Function.update_of_ne hdC.symm]; omega
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tCnt)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tCnt ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tCnt = 0)
    (Var := fun s => s.regs tCnt) 0 2
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hfull := blockOk_seq (B1 := fun _ => 5)
    (B2 := fun st' => (st'.regs tCnt + 1) * (0 + 2 + 2))
    (Bseq := fun s => 6 + (s.regs rE + 1) * 4)
    hinit1 hwhile (fun _ _ _ h => h.1)
    (fun s hs => by subst hs; omega)
    (fun s _ hs ⟨_, hcnt⟩ => by subst hs; rw [hcnt]; omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hinvEnd, hc0⟩ => ?_)
  rcases hinvEnd with ⟨_, hweq, hmem, hdh, hwh, hpow, hpres⟩
  have hdst : st'.regs dst = P0 := by
    rw [← hpow, hc0, pow_zero, Nat.mul_one, wordMask]
    exact (Nat.mod_eq_of_lt (hinv'.2.2.1 dst)).symm
  exact hcont st' hpc' hinv' ⟨hweq, hmem, hdh, hwh, hdst, hpres⟩

/-- Skips 1 witness bit (`witHead := witHead + 1` when `witHead ≤ wLen`). -/
def witStepSkipProg {R : ℕ} : List (WordInstr R) := [.witStep 1 1 1]

@[simp]
theorem witStepSkipProg_length {R : ℕ} : (witStepSkipProg : List (WordInstr R)).length = 1 := rfl

theorem blockOk_witStepSkip {R : ℕ} {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (witStepSkipProg : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 ≤ st.witHead ∧ st.witHead ≤ wLen)
      (fun st st' => st' = { st with pc := st'.pc, witHead := st.witHead + 1 })
      (fun _ => 1) := by
  apply blockOk_single
  · intro _ off st hlen _ _ hpre
    exact ⟨hpre.1, hpre.2.1, by omega, by omega, by omega⟩
  · intro prog off st hlen hpc hins hinv hpre
    have hwh0 : st.witHead ≠ 0 := by omega
    refine ⟨{ st with pc := off + 1, witHead := st.witHead + 1 }, ?_, rfl, ?_, rfl⟩
    · simp only [stepWordInstr, hpc, hins, shiftWordInstr, hpre.1, hwh0, hpre.2.2, ↓reduceIte]
      split_ifs <;> rfl
    · exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
        by dsimp only; omega, hinv.2.2.2.2.2.2⟩

/-- Reads 1 witness bit into `dst` (0 if OOB or false, 1 if in-bounds and true). -/
def witStepToRegProg {R : ℕ} (dst : Fin R) : List (WordInstr R) :=
  [.witStep 1 2 1, .zero dst 4, .zero dst 3, .inc dst 4 4]

@[simp]
theorem witStepToRegProg_length {R : ℕ} (dst : Fin R) :
    (witStepToRegProg dst).length = 4 := rfl

theorem blockOk_witStepToReg {R : ℕ} (dst : Fin R) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (witStepToRegProg dst) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 ≤ st.witHead)
      (fun st st' => st' = { st with
        pc := st'.pc
        regs := Function.update st.regs dst
          (if st.witHead ≤ wLen ∧ witBits (st.witHead - 1) then 1 else 0)
        witHead := if st.witHead ≤ wLen then st.witHead + 1 else st.witHead })
      (fun _ => 3) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  simp only [witStepToRegProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .witStep 1 2 1) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .zero dst 4) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .zero dst 3) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .inc dst 4 4) hrel (i := 3) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3
  rw [Nat.add_zero] at hi0
  have h1lt : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre.1; omega
  have hwh0 : st.witHead ≠ 0 := by omega
  by_cases hle : st.witHead ≤ wLen
  · have hinv0 : WordStateInv M wLen maxW maxMem
        { st with
          pc := off + 4
          regs := Function.update st.regs dst 0
          witHead := st.witHead + 1 } := by
      refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        by dsimp only; omega, hinv.2.2.2.2.2.2⟩
      by_cases hj : j = dst
      · subst hj; simp
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]
    have hinv1 : WordStateInv M wLen maxW maxMem
        { st with
          pc := off + 4
          regs := Function.update st.regs dst 1
          witHead := st.witHead + 1 } := by
      refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        by dsimp only; omega, hinv.2.2.2.2.2.2⟩
      by_cases hj : j = dst
      · subst hj; simp [h1lt]
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]
    by_cases hbit : witBits (st.witHead - 1) = true
    · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
          Sum.inr { st with pc := off + 2, witHead := st.witHead + 1 } := by
        simp [stepWordInstr, hpc, hi0, hpre.1, hwh0, hle, hbit]
      have hst2 : stepWordInstr prog dataBits M witBits wLen
          { st with pc := off + 2, witHead := st.witHead + 1 } =
          Sum.inr { st with
            pc := off + 3
            regs := Function.update st.regs dst 0
            witHead := st.witHead + 1 } := by
        simp [stepWordInstr, hi2, hpre.1]
      have hst3 : stepWordInstr prog dataBits M witBits wLen
          { st with
            pc := off + 3
            regs := Function.update st.regs dst 0
            witHead := st.witHead + 1 } =
          Sum.inr { st with
            pc := off + 4
            regs := Function.update st.regs dst 1
            witHead := st.witHead + 1 } := by
        simp only [stepWordInstr, hi3, hpre.1, ↓reduceIte, Function.update_self,
          Function.update_idem]
        rw [if_neg (by omega), wordMask, Nat.mod_eq_of_lt h1lt]
      have hct := hcont { st with
          pc := off + 4
          regs := Function.update st.regs dst 1
          witHead := st.witHead + 1 } rfl hinv1 (by simp [hle, hbit])
      have s3 := haltsWith_step
        (st := { st with
          pc := off + 3
          regs := Function.update st.regs dst 0
          witHead := st.witHead + 1 })
        (ins := .inc dst (off + 4) (off + 4)) hi3
        ⟨hpre.1, by omega, by omega⟩ hst3 ⟨hinv1.1, hinv1.2.1⟩ hct
      have s2 := haltsWith_step (st := { st with pc := off + 2, witHead := st.witHead + 1 })
        (ins := .zero dst (off + 3)) hi2 ⟨hpre.1, by omega⟩ hst2 ⟨hinv.1, hinv.2.1⟩ s3
      have s0 := haltsWith_step (ins := .witStep (off + 1) (off + 2) (off + 1)) (hpc ▸ hi0)
        ⟨hpre.1, hpre.2, by omega, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s2
      exact haltsWith_mono (by dsimp only; omega) s0
    · have hst0 : stepWordInstr prog dataBits M witBits wLen st =
          Sum.inr { st with pc := off + 1, witHead := st.witHead + 1 } := by
        simp [stepWordInstr, hpc, hi0, hpre.1, hwh0, hle, hbit]
      have hst1 : stepWordInstr prog dataBits M witBits wLen
          { st with pc := off + 1, witHead := st.witHead + 1 } =
          Sum.inr { st with
            pc := off + 4
            regs := Function.update st.regs dst 0
            witHead := st.witHead + 1 } := by
        simp [stepWordInstr, hi1, hpre.1]
      have hct := hcont { st with
          pc := off + 4
          regs := Function.update st.regs dst 0
          witHead := st.witHead + 1 } rfl hinv0 (by simp [hle, hbit])
      have s1 := haltsWith_step (st := { st with pc := off + 1, witHead := st.witHead + 1 })
        (ins := .zero dst (off + 4)) hi1 ⟨hpre.1, by omega⟩ hst1 ⟨hinv0.1, hinv0.2.1⟩ hct
      have s0 := haltsWith_step (ins := .witStep (off + 1) (off + 2) (off + 1)) (hpc ▸ hi0)
        ⟨hpre.1, hpre.2, by omega, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
      exact haltsWith_mono (by dsimp only; omega) s0
  · have hinv0 : WordStateInv M wLen maxW maxMem
        { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
      refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2⟩
      by_cases hj : j = dst
      · subst hj; simp
      · simp [Function.update_of_ne hj, hinv.2.2.1 j]
    have hst0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1 } := by
      simp [stepWordInstr, hpc, hi0, hpre.1, hwh0, hle]
    have hst1 : stepWordInstr prog dataBits M witBits wLen { st with pc := off + 1 } =
        Sum.inr { st with pc := off + 4, regs := Function.update st.regs dst 0 } := by
      simp [stepWordInstr, hi1, hpre.1]
    have hct := hcont { st with pc := off + 4, regs := Function.update st.regs dst 0 }
      rfl hinv0 (by simp [hle])
    have s1 := haltsWith_step (st := { st with pc := off + 1 })
      (ins := .zero dst (off + 4)) hi1 ⟨hpre.1, by omega⟩ hst1 ⟨hinv0.1, hinv0.2.1⟩ hct
    have s0 := haltsWith_step (ins := .witStep (off + 1) (off + 2) (off + 1)) (hpc ▸ hi0)
      ⟨hpre.1, hpre.2, by omega, by omega, by omega⟩ hst0 ⟨hinv.1, hinv.2.1⟩ s1
    exact haltsWith_mono (by dsimp only; omega) s0

/-- Computes `dst := Nat.clog 2 (regs rV)` in `O(W)` steps.
Requires `dst ≠ tTmp`, `rV ≠ dst`, `rV ≠ tTmp`. -/
def clog2Prog {R : ℕ} (dst rV tTmp : Fin R) : List (WordInstr R) :=
  seqProg (loadConstProg tTmp 1)
    (ifLtRegProg dst tTmp rV
      (seqProg (seqProg [.zero dst 1] (seqProg [.copy tTmp rV 1] [.dec tTmp 1 1]))
        (whileRegNzProg [] tTmp (seqProg [.shr1 tTmp tTmp 1] [.inc dst 1 1])))
      [.zero dst 1])

theorem blockOk_clog2 {R : ℕ} (dst rV tTmp : Fin R)
    (hdT : dst ≠ tTmp) (hrVd : rV ≠ dst) (hrVT : rV ≠ tTmp)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (clog2Prog dst rV tTmp) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = Nat.clog 2 (st.regs rV) ∧
        (∀ r, r ≠ dst → r ≠ tTmp → st'.regs r = st.regs r))
      (fun st => 16 + (st.width + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  have h1lt : 1 < 2 ^ st.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpre; omega
  have hrvLt : st.regs rV < 2 ^ st.width := hinv.2.2.1 rV
  have hrvClog : Nat.clog 2 (st.regs rV) ≤ st.width :=
    Nat.clog_le_of_le_pow (le_of_lt hrvLt)
  have hWlt : st.width < 2 ^ st.width := Nat.lt_pow_self (by decide : 1 < 2)
  let PreIf : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs rV = st.regs rV ∧ s.regs tTmp = 1 ∧
    (∀ r, r ≠ dst → r ≠ tTmp → s.regs r = st.regs r)
  let PostIf : WordState R → WordState R → Prop := fun s s' =>
    s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
    s'.regs dst = Nat.clog 2 (st.regs rV) ∧
    (∀ r, r ≠ dst → r ≠ tTmp → s'.regs r = s.regs r)
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧
    s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs tTmp < 2 ^ s.width ∧
    s.regs dst + Nat.clog 2 (s.regs tTmp + 1) = Nat.clog 2 (st.regs rV) ∧
    (∀ r, r ≠ dst → r ≠ tTmp → s.regs r = st.regs r)
  let body := seqProg ([.shr1 tTmp tTmp 1] : List (WordInstr R)) [.inc dst 1 1]
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tTmp ≠ 0)
      (fun sc s' => Inv s' ∧ Nat.clog 2 (s'.regs tTmp + 1) < Nat.clog 2 (sc.regs tTmp + 1))
      (fun _ => 2) := by
    have hshr1 : BlockOk ([.shr1 tTmp tTmp 1] : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem (fun s => Inv s ∧ s.regs tTmp ≠ 0)
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tTmp (s.regs tTmp / 2) })
        (fun _ => 1) :=
      blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_shr1 tTmp tTmp)
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinvS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        hshr1 (blockOk_inc dst)
        (fun s s1 ⟨hinvS, hnz⟩ hs1 => by
          rw [hs1]; refine ⟨hinvS.1, ?_⟩
          simp only [Function.update_of_ne hdT]
          have hpos : 1 ≤ Nat.clog 2 (s.regs tTmp + 1) := Nat.clog_pos (by decide) (by omega)
          have hdstLt : s.regs dst + 1 ≤ st.width := by
            have := hinvS.2.2.2.2.2.2.1; omega
          rw [hinvS.2.1]; exact lt_of_le_of_lt hdstLt hWlt)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, httLt, hsum, hpres⟩
    rw [hs', hs1]
    have hclog1 : Nat.clog 2 (s.regs tTmp + 1) = Nat.clog 2 (s.regs tTmp / 2 + 1) + 1 := by
      rw [Nat.clog_of_one_lt (by decide) (by omega)]
      congr 1; congr 1; omega
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, ?_, fun r hrd hrt => ?_⟩, ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdT.symm]
      exact lt_of_le_of_lt (Nat.div_le_self _ 2) httLt
    · simp only [Function.update_self, Function.update_of_ne hdT, Function.update_of_ne hdT.symm]
      omega
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrt, hpres r hrd hrt]
    · simp only [Function.update_self, Function.update_of_ne hdT.symm]; omega
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tTmp)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tTmp ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tTmp = 0)
    (Var := fun s => Nat.clog 2 (s.regs tTmp + 1)) 0 2
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.clog_pos (by decide) (by omega))
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hthenInit : BlockOk (seqProg ([.zero dst 1] : List (WordInstr R))
      (seqProg [.copy tTmp rV 1] [.dec tTmp 1 1]))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ s.regs tTmp < s.regs rV ∧ s.regs dst ≠ 0)
      (fun _ s' => Inv s') (fun _ => 3) := by
    have hcopyDec : BlockOk (seqProg ([.copy tTmp rV 1] : List (WordInstr R)) [.dec tTmp 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ 0 < s.regs rV)
        (fun s s' => ∃ (s1 : WordState R),
          s1 = { s with pc := s1.pc, regs := Function.update s.regs tTmp (s.regs rV) } ∧
          s' = { s1 with pc := s'.pc, regs := Function.update s1.regs tTmp (s1.regs tTmp - 1) })
        (fun _ => 2) :=
      blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy tTmp rV))
        (blockOk_dec tTmp)
        (fun _ s1 h hs1 => by rw [hs1]; exact ⟨h.1, by simp [h.2]⟩)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    refine blockOk_mono (fun _ h => h) (fun s s' hpre' ⟨s1, hs1, ⟨s2, hs2, hs'⟩⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
        (blockOk_mono (fun _ h => h.1.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero dst))
        hcopyDec
        (fun _ s1 ⟨⟨hw1, _, _, _, _, _, ht1, _⟩, hlt, _⟩ hs1 => by
          rw [hs1]; refine ⟨hw1, ?_⟩
          simp only [Function.update_of_ne hrVd]; omega)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hpre' with ⟨⟨hw1, hweq, hmem, hdh, hwh, hrv, _, hpres⟩, hlt, _⟩
    rw [hs', hs2, hs1]
    have htLt' : s.regs rV - 1 < 2 ^ s.width :=
      lt_of_le_of_lt (Nat.sub_le _ 1) (by rw [hweq, hrv]; exact hrvLt)
    have hrvEq : st.regs rV = (st.regs rV - 1) + 1 := by omega
    refine ⟨hw1, hweq, hmem, hdh, hwh,
      by simpa [hrv, Function.update_of_ne hrVd] using htLt', ?_, fun r hrd hrt => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hdT, Function.update_of_ne hrVd]
      rw [Nat.zero_add, hrv, ← hrvEq]
    · simp [Function.update_of_ne hrd, Function.update_of_ne hrt, hpres r hrd hrt]
  have hthen : BlockOk
      (seqProg (seqProg [.zero dst 1] (seqProg [.copy tTmp rV 1] [.dec tTmp 1 1]))
        (whileRegNzProg [] tTmp body))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ s.regs tTmp < s.regs rV ∧ s.regs dst ≠ 0)
      PostIf (fun _ => 5 + (st.width + 1) * 4) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hpre', _, _⟩ ⟨s1, hs1, hinvEnd, ht0⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3)
        (B2 := fun st' => (Nat.clog 2 (st'.regs tTmp + 1) + 1) * (0 + 2 + 2))
        (Bseq := fun _ => 5 + (st.width + 1) * 4)
        hthenInit hwhile (fun _ _ _ h => h)
        (fun _ _ => by omega)
        (fun s s1 _ h1 => by
          have hclog : Nat.clog 2 (s1.regs tTmp + 1) ≤ st.width :=
            Nat.clog_le_of_le_pow (by rw [← h1.2.1]; exact Nat.succ_le_of_lt h1.2.2.2.2.2.1)
          have := Nat.mul_le_mul_right 4
            (by omega : Nat.clog 2 (s1.regs tTmp + 1) + 1 ≤ st.width + 1)
          omega))
    rcases hpre' with ⟨_, hweq, hmem, hdh, hwh, _, _, hpres⟩
    rcases hinvEnd with ⟨_, hweq', hmem', hdh', hwh', _, hsum, hpres'⟩
    refine ⟨hweq'.trans hweq.symm, hmem'.trans hmem.symm, hdh'.trans hdh.symm,
      hwh'.trans hwh.symm, ?_, fun r hrd hrt => (hpres' r hrd hrt).trans (hpres r hrd hrt).symm⟩
    simpa [ht0] using hsum
  have helse : BlockOk ([.zero dst 1] : List (WordInstr R))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ ¬ s.regs tTmp < s.regs rV ∧ s.regs dst = 0) PostIf (fun _ => 1) := by
    refine blockOk_mono (fun _ h => h.1.1) (fun s s' ⟨hpre', hnlt, _⟩ hs' => ?_)
      (fun _ _ => le_refl _) (blockOk_zero dst)
    rcases hpre' with ⟨_, _, _, _, _, hrv, ht1, _⟩
    have hclog0 : Nat.clog 2 (st.regs rV) = 0 := by
      rw [← hrv]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : s.regs rV ≤ 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hs']
    refine ⟨rfl, rfl, rfl, rfl, by simp [hclog0],
      fun r hrd _ => by simp [Function.update_of_ne hrd]⟩
  have hif : BlockOk (ifLtRegProg dst tTmp rV
      (seqProg (seqProg [.zero dst 1] (seqProg [.copy tTmp rV 1] [.dec tTmp 1 1]))
        (whileRegNzProg [] tTmp body))
      [.zero dst 1])
      dataBits M witBits wLen maxW maxMem
      PreIf PostIf (fun _ => 11 + (st.width + 1) * 4) :=
    blockOk_ifLtRegExact (rCmp := dst) (r1 := tTmp) (r2 := rV)
      (Pre := PreIf) (Post := PostIf)
      (BThen := fun _ => 5 + (st.width + 1) * 4) (BElse := fun _ => 1)
      (BIf := fun _ => 11 + (st.width + 1) * 4)
      hdT hrVd.symm
      (fun _ h => h.1) (fun _ _ h hp => by rw [hp.1]; exact h.1)
      (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)
      (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun s v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        ⟨h1, h2, h3, h4, h5, by simpa [Function.update_of_ne hrVd] using h6,
          by simpa [Function.update_of_ne hdT.symm] using h7,
          fun r hrd hrt => by simpa [Function.update_of_ne hrd] using h8 r hrd hrt⟩)
      (fun _ _ _ _ ⟨hw, hmem, hdh, hwh, hd, hpres⟩ =>
        ⟨hw, hmem, hdh, hwh, hd, fun r hrd hrt => by
          simpa [Function.update_of_ne hrd] using hpres r hrd hrt⟩)
      hthen helse
      (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hlc1 : BlockOk (loadConstProg tTmp 1) dataBits M witBits wLen maxW maxMem
      (fun s => s = st) (fun _ => PreIf) (fun _ => 4) := by
    refine blockOk_mono (fun s hs => by subst hs; exact ⟨hpre, h1lt⟩)
      (fun s s' hs hs' => ?_) (fun _ _ => by decide) (blockOk_loadConst tTmp 1)
    subst hs; rw [hs']
    refine ⟨hpre, rfl, rfl, rfl, rfl, by simp [hrVT], by simp,
      fun r _ hrt => by simp [Function.update_of_ne hrt]⟩
  have hfull := blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 11 + (st.width + 1) * 4)
    (Bseq := fun _ => 16 + (st.width + 1) * 4)
    hlc1 hif (fun _ _ _ h => h) (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨s1, hpre1, hw, hmem, hdh, hwh, hd, hpres⟩ => ?_)
  rcases hpre1 with ⟨_, hweq1, hmem1, hdh1, hwh1, _, _, hpres1⟩
  exact hcont st' hpc' hinv' ⟨hw.trans hweq1, hmem.trans hmem1, hdh.trans hdh1, hwh.trans hwh1,
    hd, fun r hrd hrt => (hpres r hrd hrt).trans (hpres1 r hrd hrt)⟩

/-- Reads witness bit `regs rIdx` into `dst` (0 if `regs rIdx ≥ wLen` or bit is false).
Requires `{dst, tCnt, tCmp}` pairwise distinct and `rIdx, rWLen ∉ {dst, tCnt, tCmp}`. -/
def readWitBitProg {R : ℕ} (dst rIdx rWLen tCnt tCmp : Fin R) : List (WordInstr R) :=
  ifLtRegProg tCmp rIdx rWLen
    (seqProg (seqProg [.witReset 1] [.copy tCnt rIdx 1])
      (seqProg
        (whileRegNzProg [] tCnt (seqProg witStepSkipProg [.dec tCnt 1 1]))
        (witStepToRegProg dst)))
    [.zero dst 1]

theorem blockOk_readWitBit {R : ℕ} (dst rIdx rWLen tCnt tCmp : Fin R)
    (hrIM : rIdx ≠ tCmp) (hrWM : rWLen ≠ tCmp)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (readWitBitProg dst rIdx rWLen tCnt tCmp) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 ≤ st.witHead ∧ st.regs rWLen = wLen)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ 1 ≤ st'.witHead ∧
        st'.regs dst = (if st.regs rIdx < wLen ∧ witBits (st.regs rIdx) then 1 else 0) ∧
        (∀ r, r ≠ dst → r ≠ tCnt → r ≠ tCmp → st'.regs r = st.regs r))
      (fun _ => 16 + (wLen + 1) * 4) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let PreIf : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧
    1 ≤ s.witHead ∧ s.regs rIdx = st.regs rIdx ∧ s.regs rWLen = wLen ∧
    (∀ r, r ≠ dst → r ≠ tCnt → r ≠ tCmp → s.regs r = st.regs r)
  let PostIf : WordState R → WordState R → Prop := fun s s' =>
    s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧ 1 ≤ s'.witHead ∧
    s'.regs dst = (if st.regs rIdx < wLen ∧ witBits (st.regs rIdx) then 1 else 0) ∧
    (∀ r, r ≠ dst → r ≠ tCnt → r ≠ tCmp → s'.regs r = s.regs r)
  let Inv : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧
    1 ≤ s.witHead ∧ s.witHead + s.regs tCnt = st.regs rIdx + 1 ∧
    st.regs rIdx < wLen ∧
    (∀ r, r ≠ dst → r ≠ tCnt → r ≠ tCmp → s.regs r = st.regs r)
  let body := seqProg (witStepSkipProg : List (WordInstr R)) [.dec tCnt 1 1]
  have hbody : BlockOk body dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs tCnt ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs tCnt < sc.regs tCnt) (fun _ => 2) := by
    have hskip : BlockOk (witStepSkipProg : List (WordInstr R))
        dataBits M witBits wLen maxW maxMem
        (fun s => Inv s ∧ s.regs tCnt ≠ 0)
        (fun s s' => s' = { s with pc := s'.pc, witHead := s.witHead + 1 })
        (fun _ => 1) :=
      blockOk_mono (fun _ ⟨h, hnz⟩ => ⟨h.1, h.2.2.2.2.1, by omega⟩)
        (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_witStepSkip
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinvS, hnz⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        hskip (blockOk_dec tCnt)
        (fun _ s1 ⟨h, hnz⟩ hs1 => by rw [hs1]; exact ⟨h.1, Nat.pos_of_ne_zero hnz⟩)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinvS with ⟨hw1, hweq, hmem, hdh, hwh, hsum, hlt, hpres⟩
    rw [hs', hs1]
    refine ⟨⟨hw1, hweq, hmem, hdh, by dsimp; omega, by simp; omega, hlt,
      fun r hrd hrc hrm => ?_⟩, ?_⟩
    · simp [Function.update_of_ne hrc, hpres r hrd hrc hrm]
    · simp only [Function.update_self]; omega
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := body) (rCond := tCnt)
    (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs tCnt ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs tCnt = 0)
    (Var := fun s => s.regs tCnt) 0 2
    (fun _ h => h.1) (fun _ _ h hc => by rw [hc]; exact h.1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody
    (fun _ _ hi hc hz => by rw [hc] at hz ⊢; exact ⟨hi, hz⟩)
    (fun _ _ hi hc hnz => by rw [hc] at hnz ⊢; exact ⟨⟨hi, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hthen : BlockOk
      (seqProg (seqProg [.witReset 1] [.copy tCnt rIdx 1])
        (seqProg (whileRegNzProg [] tCnt body) (witStepToRegProg dst)))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ s.regs rIdx < s.regs rWLen ∧ s.regs tCmp ≠ 0)
      PostIf (fun _ => 10 + (wLen + 1) * 4) := by
    have hinitT : BlockOk (seqProg ([.witReset 1] : List (WordInstr R)) [.copy tCnt rIdx 1])
        dataBits M witBits wLen maxW maxMem
        PreIf
        (fun s s' => s' = { s with
          pc := s'.pc
          regs := Function.update s.regs tCnt (s.regs rIdx)
          witHead := 1 }) (fun _ => 2) :=
      blockOk_mono (fun _ h => h.1) (fun s s' _ ⟨s1, hs1, hs2⟩ => by rw [hs2, hs1])
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_witReset) (blockOk_copy tCnt rIdx)
          (fun _ s1 hp hs1 => by rw [hs1]; exact hp)
          (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    have htailT : BlockOk (seqProg (whileRegNzProg [] tCnt body) (witStepToRegProg dst))
        dataBits M witBits wLen maxW maxMem
        Inv PostIf (fun s => 4 + (s.regs tCnt + 1) * 4) := by
      refine blockOk_mono (fun _ h => h)
        (fun s s' ⟨_, hweq, hmem, hdh, _, _, hlt', hpres⟩ ⟨s1, ⟨hinv1, ht0⟩, hs'⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun s => (s.regs tCnt + 1) * (0 + 2 + 2))
          (B2 := fun _ => 3) (Bseq := fun s => 4 + (s.regs tCnt + 1) * 4)
          hwhile (blockOk_witStepToReg dst)
          (fun _ _ _ ⟨hinv1, _⟩ => ⟨hinv1.1, hinv1.2.2.2.2.1⟩)
          (fun _ _ => by omega) (fun _ _ _ _ => by omega))
      rcases hinv1 with ⟨hw1, hweq1, hmem1, hdh1, hwh1, hsum1, _, hpres1⟩
      rw [hs']
      have hwhEq : s1.witHead = st.regs rIdx + 1 := by omega
      have hriLe : st.regs rIdx + 1 ≤ wLen := by omega
      refine ⟨hweq1.trans hweq.symm, hmem1.trans hmem.symm, hdh1.trans hdh.symm,
        by dsimp only; split_ifs <;> omega, ?_, fun r hrd hrc hrm => ?_⟩
      · simp only [Function.update_self, hwhEq, hriLe, hlt', true_and, Nat.add_sub_cancel]
      · simp [Function.update_of_ne hrd, (hpres1 r hrd hrc hrm).trans (hpres r hrd hrc hrm).symm]
    refine blockOk_mono (fun _ h => h)
      (fun s s' _ ⟨s1, hs1, hst⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun s => 4 + (s.regs tCnt + 1) * 4)
        (Bseq := fun _ => 10 + (wLen + 1) * 4)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _) hinitT)
        htailT
        (fun s s1 ⟨⟨hw1, hweq0, hmem0, hdh0, _, hri, hrw, hpres0⟩, hlt, _⟩ hs1 => by
          rw [hs1]
          refine ⟨hw1, hweq0, hmem0, hdh0, by simp, by simp [hri]; omega, by omega,
            fun r hrd hrc hrm => by simp [Function.update_of_ne hrc, hpres0 r hrd hrc hrm]⟩)
        (fun _ _ => by omega)
        (fun s s1 ⟨⟨_, _, _, _, _, hri, hrw, _⟩, hlt, _⟩ hs1 => by
          rw [hs1]; simp only [Function.update_self, hri]
          have : st.regs rIdx ≤ wLen := by omega
          have := Nat.mul_le_mul_right 4 (by omega : st.regs rIdx + 1 ≤ wLen + 1)
          omega))
    rcases hst with ⟨hw, hmem, hdh, hwh, hd, hpres⟩
    rw [hs1] at hw hmem hdh hpres
    refine ⟨hw, hmem, hdh, hwh, hd, fun r hrd hrc hrm => ?_⟩
    simpa [Function.update_of_ne hrc] using hpres r hrd hrc hrm
  have helse : BlockOk ([.zero dst 1] : List (WordInstr R))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ ¬ s.regs rIdx < s.regs rWLen ∧ s.regs tCmp = 0)
      PostIf (fun _ => 1) := by
    refine blockOk_mono (fun _ h => h.1.1) (fun s s' ⟨hpre', hnlt, _⟩ hs' => ?_)
      (fun _ _ => le_refl _) (blockOk_zero dst)
    rcases hpre' with ⟨_, _, _, _, hwh, hri, hrw, _⟩
    have hnlt' : ¬ st.regs rIdx < wLen := by omega
    rw [hs']
    refine ⟨rfl, rfl, rfl, hwh, by simp [hnlt'], fun r hrd _ _ => by
      simp [Function.update_of_ne hrd]⟩
  have hif := blockOk_ifLtRegExact (rCmp := tCmp) (r1 := rIdx) (r2 := rWLen)
    (Pre := PreIf) (Post := PostIf)
    (BThen := fun _ => 10 + (wLen + 1) * 4) (BElse := fun _ => 1)
    (BIf := fun _ => 16 + (wLen + 1) * 4)
    hrIM.symm hrWM.symm
    (fun _ h => h.1) (fun _ _ h hp => by rw [hp.1]; exact h.1)
    (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)
    (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (fun s v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨h1, h2, h3, h4, h5, by simpa [Function.update_of_ne hrIM] using h6,
        by simpa [Function.update_of_ne hrWM] using h7,
        fun r hrd hrc hrm => by simpa [Function.update_of_ne hrm] using h8 r hrd hrc hrm⟩)
    (fun _ _ _ _ ⟨hw, hmem, hdh, hwh, hd, hpres⟩ =>
      ⟨hw, hmem, hdh, hwh, hd, fun r hrd hrc hrm => by
        simpa [Function.update_of_ne hrm] using hpres r hrd hrc hrm⟩)
    hthen helse
    (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  exact hif prog off st b remFuel hrel hlen hpc hinv
    ⟨hpre.1, rfl, rfl, rfl, hpre.2.1, rfl, hpre.2.2, fun _ _ _ _ => rfl⟩ hcont

private structure DivPhase1Inv {R : ℕ} (rQ rR tDiv tBit tHalf tCmp : Fin R)
    (st0 : WordState R) (A0 B0 : ℕ) (s : WordState R) : Prop where
  w1 : 1 ≤ s.width
  weq : s.width = st0.width
  mem : s.mem = st0.mem
  dh : s.dataHead = st0.dataHead
  wh : s.witHead = st0.witHead
  q0 : s.regs rQ = 0
  rA0 : s.regs rR = A0
  half : s.regs tHalf = A0 / 2
  bit1 : 1 ≤ s.regs tBit
  bitLe : s.regs tBit ≤ s.regs tDiv
  divLe : s.regs tDiv ≤ A0
  divEq : s.regs tDiv = B0 * s.regs tBit
  bitPow : ∃ k : ℕ, s.regs tBit = 2 ^ k
  pres : ∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
    s.regs r = st0.regs r

private structure DivPhase2Inv {R : ℕ} (rQ rR tDiv tBit tHalf tCmp : Fin R)
    (st0 : WordState R) (A0 B0 : ℕ) (s : WordState R) : Prop where
  w1 : 1 ≤ s.width
  weq : s.width = st0.width
  mem : s.mem = st0.mem
  dh : s.dataHead = st0.dataHead
  wh : s.witHead = st0.witHead
  sumEq : s.regs rQ * B0 + s.regs rR = A0
  disj : (s.regs tBit = 0 ∧ s.regs rR < B0) ∨
    (∃ k : ℕ, s.regs tBit = 2 ^ k ∧ s.regs tDiv = B0 * s.regs tBit ∧ s.regs rR < 2 * s.regs tDiv)
  pres : ∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
    s.regs r = st0.regs r

def divModPhase1Prog {R : ℕ} (rQ rR rA rB tDiv tBit tHalf tCmp : Fin R) :
    List (WordInstr R) :=
  seqProg
    (seqProg (seqProg [.zero rQ 1] [.copy rR rA 1])
      (seqProg [.copy tDiv rB 1] (seqProg (loadConstProg tBit 1) [.shr1 tHalf rA 1])))
    (whileRegNzProg
      (seqProg (cmpLtToRegProg tCmp tHalf tDiv) (notBoolProg tCmp tCmp))
      tCmp (seqProg [.shl1 tDiv tDiv 1] [.shl1 tBit tBit 1]))

def divModPhase2Prog {R : ℕ} (rQ rR tDiv tBit tCmp : Fin R) : List (WordInstr R) :=
  whileRegNzProg [] tBit
    (seqProg
      (ifLtRegProg tCmp rR tDiv []
        (seqProg [.sub rR rR tDiv 1 1] [.add rQ rQ tBit 1]))
      (seqProg [.shr1 tDiv tDiv 1] [.shr1 tBit tBit 1]))

private theorem blockOk_divModPhase1 {R : ℕ} (rQ rR rA rB tDiv tBit tHalf tCmp : Fin R)
    (hNodup : ([rQ, rR, rA, rB, tDiv, tBit, tHalf, tCmp] : List (Fin R)).Nodup)
    (st0 : WordState R) (A0 B0 : ℕ) (hB0 : 0 < B0) (hB0Le : B0 ≤ A0)
    (hA0Lt : A0 < 2 ^ st0.width) (hw1_0 : 1 ≤ st0.width)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (divModPhase1Prog rQ rR rA rB tDiv tBit tHalf tCmp) dataBits M witBits wLen maxW
      maxMem
      (fun s => 1 ≤ s.width ∧ s.width = st0.width ∧ s.mem = st0.mem ∧
        s.dataHead = st0.dataHead ∧ s.witHead = st0.witHead ∧
        s.regs rA = A0 ∧ s.regs rB = B0 ∧
        ∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
          s.regs r = st0.regs r)
      (fun _ s' => DivPhase1Inv rQ rR tDiv tBit tHalf tCmp st0 A0 B0 s' ∧
        s'.regs tHalf < s'.regs tDiv)
      (fun _ => 10 + (st0.width + 1) * 10) := by
  rcases List.nodup_cons.mp hNodup with ⟨hrQ_mem, hN1⟩
  rcases List.nodup_cons.mp hN1 with ⟨hrR_mem, hN2⟩
  rcases List.nodup_cons.mp hN2 with ⟨hrA_mem, hN3⟩
  rcases List.nodup_cons.mp hN3 with ⟨hrB_mem, hN4⟩
  rcases List.nodup_cons.mp hN4 with ⟨htDiv_mem, hN5⟩
  rcases List.nodup_cons.mp hN5 with ⟨htBit_mem, hN6⟩
  rcases List.nodup_cons.mp hN6 with ⟨htHalf_mem, _⟩
  have hrQ_rR : rQ ≠ rR := fun h => hrQ_mem (by simp [h])
  have hrQ_rA : rQ ≠ rA := fun h => hrQ_mem (by simp [h])
  have hrQ_rB : rQ ≠ rB := fun h => hrQ_mem (by simp [h])
  have hrQ_tDiv : rQ ≠ tDiv := fun h => hrQ_mem (by simp [h])
  have hrQ_tBit : rQ ≠ tBit := fun h => hrQ_mem (by simp [h])
  have hrQ_tHalf : rQ ≠ tHalf := fun h => hrQ_mem (by simp [h])
  have hrQ_tCmp : rQ ≠ tCmp := fun h => hrQ_mem (by simp [h])
  have hrR_rA : rR ≠ rA := fun h => hrR_mem (by simp [h])
  have hrR_rB : rR ≠ rB := fun h => hrR_mem (by simp [h])
  have hrR_tDiv : rR ≠ tDiv := fun h => hrR_mem (by simp [h])
  have hrR_tBit : rR ≠ tBit := fun h => hrR_mem (by simp [h])
  have hrR_tHalf : rR ≠ tHalf := fun h => hrR_mem (by simp [h])
  have hrR_tCmp : rR ≠ tCmp := fun h => hrR_mem (by simp [h])
  have hrA_tDiv : rA ≠ tDiv := fun h => hrA_mem (by simp [h])
  have hrA_tBit : rA ≠ tBit := fun h => hrA_mem (by simp [h])
  have hrA_tHalf : rA ≠ tHalf := fun h => hrA_mem (by simp [h])
  have hrB_tDiv : rB ≠ tDiv := fun h => hrB_mem (by simp [h])
  have htDiv_tBit : tDiv ≠ tBit := fun h => htDiv_mem (by simp [h])
  have htDiv_tHalf : tDiv ≠ tHalf := fun h => htDiv_mem (by simp [h])
  have htDiv_tCmp : tDiv ≠ tCmp := fun h => htDiv_mem (by simp [h])
  have htBit_tHalf : tBit ≠ tHalf := fun h => htBit_mem (by simp [h])
  have htBit_tCmp : tBit ≠ tCmp := fun h => htBit_mem (by simp [h])
  have htHalf_tCmp : tHalf ≠ tCmp := fun h => htHalf_mem (by simp [h])
  have h1lt : 1 < 2 ^ st0.width := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw1_0; omega
  let Pre1 : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st0.width ∧ s.mem = st0.mem ∧
    s.dataHead = st0.dataHead ∧ s.witHead = st0.witHead ∧
    s.regs rA = A0 ∧ s.regs rB = B0 ∧
    ∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
      s.regs r = st0.regs r
  let Inv1 := DivPhase1Inv rQ rR tDiv tBit tHalf tCmp st0 A0 B0
  have hinit1a : BlockOk (seqProg ([.zero rQ 1] : List (WordInstr R)) [.copy rR rA 1])
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width)
      (fun s s' => ∃ s1 : WordState R,
        s1 = { s with pc := s1.pc, regs := Function.update s.regs rQ 0 } ∧
        s' = { s1 with pc := s'.pc, regs := Function.update s1.regs rR (s1.regs rA) })
      (fun _ => 2) :=
    blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
      (blockOk_zero rQ) (blockOk_copy rR rA)
      (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hinit1b : BlockOk (seqProg [.copy tDiv rB 1]
      (seqProg (loadConstProg tBit 1) [.shr1 tHalf rA 1]))
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width ∧ 1 < 2 ^ s.width)
      (fun s s' => ∃ s1 : WordState R,
        s1 = { s with pc := s1.pc, regs := Function.update s.regs tDiv (s.regs rB) } ∧
        ∃ s2 : WordState R,
          s2 = { s1 with pc := s2.pc, regs := Function.update s1.regs tBit 1 } ∧
          s' = { s2 with pc := s'.pc, regs := Function.update s2.regs tHalf (s2.regs rA / 2) })
      (fun _ => 6) :=
    blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 5) (Bseq := fun _ => 6)
      (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
        (blockOk_copy tDiv rB))
      (blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 1) (Bseq := fun _ => 5)
        (blockOk_mono (fun _ (h : 1 ≤ _ ∧ 1 < _) => h) (fun _ _ _ h => h)
          (fun _ _ => by decide) (blockOk_loadConst tBit 1))
        (blockOk_shr1 tHalf rA)
        (fun _ s1 (hp : 1 ≤ _ ∧ 1 < _) h1 => by rw [h1]; exact hp.1)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
      (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hinit1 : BlockOk (seqProg
      (seqProg ([.zero rQ 1] : List (WordInstr R)) [.copy rR rA 1])
      (seqProg [.copy tDiv rB 1] (seqProg (loadConstProg tBit 1) [.shr1 tHalf rA 1])))
      dataBits M witBits wLen maxW maxMem Pre1 (fun _ s' => Inv1 s') (fun _ => 8) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hw1, hweq, hmem, hdh, hwh, hrA, hrB, hpres⟩
        ⟨s1, ⟨s0, hs0, hs1⟩, s2, hs2, s3, hs3, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2) (B2 := fun _ => 6) (Bseq := fun _ => 8)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _) hinit1a)
        hinit1b
        (fun s s1 ⟨hw1, hweq', _⟩ ⟨s0, hs0, hs1⟩ => by
          rw [hs1, hs0]; exact ⟨hw1, by rw [hweq']; exact h1lt⟩)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rw [hs', hs3, hs2, hs1, hs0]
    refine ⟨by dsimp only; omega, hweq, hmem, hdh, hwh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
    · simp only [Function.update_of_ne hrQ_tHalf, Function.update_of_ne hrQ_tBit,
        Function.update_of_ne hrQ_tDiv, Function.update_of_ne hrQ_rR, Function.update_self]
    · simp only [Function.update_of_ne hrR_tHalf, Function.update_of_ne hrR_tBit,
        Function.update_of_ne hrR_tDiv, Function.update_self, Function.update_of_ne hrQ_rA.symm,
        hrA]
    · simp only [Function.update_self, Function.update_of_ne hrA_tBit,
        Function.update_of_ne hrA_tDiv, Function.update_of_ne hrR_rA.symm,
        Function.update_of_ne hrQ_rA.symm, hrA]
    · simp only [Function.update_of_ne htBit_tHalf, Function.update_self]; omega
    · simp only [Function.update_of_ne htBit_tHalf, Function.update_of_ne htDiv_tHalf,
        Function.update_of_ne htDiv_tBit, Function.update_self,
        Function.update_of_ne hrR_rB.symm, Function.update_of_ne hrQ_rB.symm, hrB]
      exact hB0
    · simp only [Function.update_of_ne htDiv_tHalf, Function.update_of_ne htDiv_tBit,
        Function.update_self, Function.update_of_ne hrR_rB.symm,
        Function.update_of_ne hrQ_rB.symm, hrB]
      exact hB0Le
    · simp only [Function.update_of_ne htDiv_tHalf, Function.update_of_ne htBit_tHalf,
        Function.update_of_ne htDiv_tBit, Function.update_self,
        Function.update_of_ne hrR_rB.symm, Function.update_of_ne hrQ_rB.symm, hrB, Nat.mul_one]
    · simp only [Function.update_of_ne htBit_tHalf, Function.update_self, pow_zero]
    · intro r h1 h2 h3 h4 h5 h6
      simp only [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
        Function.update_of_ne h2, Function.update_of_ne h1]
      exact hpres r h1 h2 h3 h4 h5 h6
  let cond1 := seqProg (cmpLtToRegProg tCmp tHalf tDiv) (notBoolProg tCmp tCmp)
  have hcond1 : BlockOk cond1 dataBits M witBits wLen maxW maxMem Inv1
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs tCmp (if s.regs tDiv ≤ s.regs tHalf then 1 else 0) })
      (fun _ => 6) := by
    refine blockOk_mono (fun _ h => h.w1) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3) (B2 := fun _ => 3) (Bseq := fun _ => 6)
        (blockOk_cmpLtToReg tCmp tHalf tDiv) (blockOk_notBool tCmp tCmp)
        (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rw [hs', hs1]
    simp only [Function.update_self, Function.update_idem]
    by_cases hlt : s.regs tHalf < s.regs tDiv
    · simp [hlt, Nat.not_le_of_gt hlt]
    · simp [hlt, Nat.le_of_not_lt hlt]
  let body1 := seqProg ([.shl1 tDiv tDiv 1] : List (WordInstr R)) [.shl1 tBit tBit 1]
  have hbody1 : BlockOk body1 dataBits M witBits wLen maxW maxMem
      (fun s => Inv1 s ∧ s.regs tDiv ≤ s.regs tHalf)
      (fun sc s' => Inv1 s' ∧
        st0.width - Nat.clog 2 (s'.regs tBit) < st0.width - Nat.clog 2 (sc.regs tBit))
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hinv1, hle⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun s ⟨hi, _⟩ => by
          have : 2 * s.regs tDiv ≤ A0 := by have := hi.half; omega
          exact ⟨hi.w1, by rw [hi.weq]; exact lt_of_le_of_lt this hA0Lt⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_shl1 tDiv tDiv))
        (blockOk_shl1 tBit tBit)
        (fun s s1 ⟨hinv1, _⟩ hs1 => by
          rw [hs1]; refine ⟨hinv1.w1, ?_⟩
          have : 2 * s.regs tBit ≤ 2 * s.regs tDiv := Nat.mul_le_mul_left 2 hinv1.bitLe
          have : 2 * s.regs tDiv ≤ A0 := by have := hinv1.half; omega
          simp only [Function.update_of_ne htDiv_tBit.symm]
          rw [hinv1.weq]; exact lt_of_le_of_lt (by omega) hA0Lt)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hinv1 with ⟨hw1, hweq, hmem, hdh, hwh, hrQ0, hrRA, hhalf, h1b, hbDiv, _, hmul,
      ⟨k, hk⟩, hpres⟩
    rw [hs', hs1]
    have h2div_le : 2 * s.regs tDiv ≤ A0 := by omega
    have h2bit_le : 2 * s.regs tBit ≤ A0 := by omega
    have hclog2 : Nat.clog 2 (2 * s.regs tBit) = Nat.clog 2 (s.regs tBit) + 1 := by
      rw [Nat.clog_of_one_lt (by decide) (by omega)]; congr 1; congr 1; omega
    have hclog_le : Nat.clog 2 (2 * s.regs tBit) ≤ st0.width :=
      Nat.clog_le_of_le_pow (le_of_lt (lt_of_le_of_lt h2bit_le hA0Lt))
    refine ⟨⟨hw1, hweq, hmem, hdh, hwh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨k + 1, ?_⟩, ?_⟩, ?_⟩
    · simp only [Function.update_of_ne hrQ_tBit, Function.update_of_ne hrQ_tDiv, hrQ0]
    · simp only [Function.update_of_ne hrR_tBit, Function.update_of_ne hrR_tDiv, hrRA]
    · simp only [Function.update_of_ne htBit_tHalf.symm,
        Function.update_of_ne htDiv_tHalf.symm, hhalf]
    · simp only [Function.update_self, Function.update_of_ne htDiv_tBit.symm]; omega
    · simp only [Function.update_self, Function.update_of_ne htDiv_tBit,
        Function.update_of_ne htDiv_tBit.symm]; omega
    · simp only [Function.update_of_ne htDiv_tBit, Function.update_self]; exact h2div_le
    · simp only [Function.update_self, Function.update_of_ne htDiv_tBit,
        Function.update_of_ne htDiv_tBit.symm, hmul]; ring
    · simp only [Function.update_self, Function.update_of_ne htDiv_tBit.symm, hk, pow_succ']
    · intro r h1 h2 h3 h4 h5 h6
      simp only [Function.update_of_ne h4, Function.update_of_ne h3]
      exact hpres r h1 h2 h3 h4 h5 h6
    · simp only [Function.update_self, Function.update_of_ne htDiv_tBit.symm]; omega
  have hwhile1 := blockOk_whileRegNz (condBlk := cond1) (bodyBlk := body1) (rCond := tCmp)
    (Inv := Inv1) (BodyPre := fun s => Inv1 s ∧ s.regs tDiv ≤ s.regs tHalf)
    (CondPost := fun s s' => s' = { s with
      pc := s'.pc
      regs := Function.update s.regs tCmp (if s.regs tDiv ≤ s.regs tHalf then 1 else 0) })
    (Post := fun s => Inv1 s ∧ s.regs tHalf < s.regs tDiv)
    (Var := fun s => st0.width - Nat.clog 2 (s.regs tBit)) 6 2
    (fun _ h => h.w1) (fun _ _ h hc => by rw [hc]; exact h.w1)
    (fun _ _ h => ⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.q0, h.rA0, h.half, h.bit1, h.bitLe,
      h.divLe, h.divEq, h.bitPow, h.pres⟩)
    (fun _ _ ⟨h, hle⟩ => ⟨⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.q0, h.rA0, h.half, h.bit1, h.bitLe,
      h.divLe, h.divEq, h.bitPow, h.pres⟩, hle⟩)
    (fun _ _ ⟨h, hlt⟩ => ⟨⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.q0, h.rA0, h.half, h.bit1, h.bitLe,
      h.divLe, h.divEq, h.bitPow, h.pres⟩, hlt⟩)
    (fun _ _ => by simp)
    (fun _ _ => le_refl _)
    hcond1 hbody1
    (fun s s1 hi hc hz => by
      rw [hc] at hz ⊢
      simp only [Function.update_self, Function.update_of_ne htDiv_tCmp,
        Function.update_of_ne htHalf_tCmp] at hz ⊢
      have hnot : ¬ s.regs tDiv ≤ s.regs tHalf := by
        intro hle; simp [hle] at hz
      refine ⟨⟨hi.w1, hi.weq, hi.mem, hi.dh, hi.wh,
        by simp [Function.update_of_ne hrQ_tCmp, hi.q0],
        by simp [Function.update_of_ne hrR_tCmp, hi.rA0],
        by simp [Function.update_of_ne htHalf_tCmp, hi.half],
        by simp [Function.update_of_ne htBit_tCmp, hi.bit1],
        by simp [Function.update_of_ne htBit_tCmp, Function.update_of_ne htDiv_tCmp, hi.bitLe],
        by simp [Function.update_of_ne htDiv_tCmp, hi.divLe],
        by simp [Function.update_of_ne htDiv_tCmp, Function.update_of_ne htBit_tCmp, hi.divEq],
        by simp [Function.update_of_ne htBit_tCmp, hi.bitPow],
        fun r h1 h2 h3 h4 h5 h6 => by simp [Function.update_of_ne h6, hi.pres r h1 h2 h3 h4 h5 h6]⟩,
        Nat.lt_of_not_le hnot⟩)
    (fun s s1 hi hc hnz => by
      rw [hc] at hnz ⊢
      simp only [Function.update_self, Function.update_of_ne htDiv_tCmp,
        Function.update_of_ne htHalf_tCmp] at hnz ⊢
      have hle : s.regs tDiv ≤ s.regs tHalf := by
        by_contra hnot; simp [hnot] at hnz
      refine ⟨⟨⟨hi.w1, hi.weq, hi.mem, hi.dh, hi.wh,
        by simp [Function.update_of_ne hrQ_tCmp, hi.q0],
        by simp [Function.update_of_ne hrR_tCmp, hi.rA0],
        by simp [Function.update_of_ne htHalf_tCmp, hi.half],
        by simp [Function.update_of_ne htBit_tCmp, hi.bit1],
        by simp [Function.update_of_ne htBit_tCmp, Function.update_of_ne htDiv_tCmp, hi.bitLe],
        by simp [Function.update_of_ne htDiv_tCmp, hi.divLe],
        by simp [Function.update_of_ne htDiv_tCmp, Function.update_of_ne htBit_tCmp, hi.divEq],
        by simp [Function.update_of_ne htBit_tCmp, hi.bitPow],
        fun r h1 h2 h3 h4 h5 h6 => by simp [Function.update_of_ne h6, hi.pres r h1 h2 h3 h4 h5 h6]⟩,
        hle⟩, by simp [Function.update_of_ne htBit_tCmp]⟩)
    (fun s ⟨hi, _⟩ => by
      have hlt2 : s.regs tBit < 2 ^ st0.width :=
        lt_of_le_of_lt (le_trans hi.bitLe hi.divLe) hA0Lt
      have hclog_lt : Nat.clog 2 (s.regs tBit) < st0.width := by
        by_cases hb1 : s.regs tBit ≤ 1
        · have : Nat.clog 2 (s.regs tBit) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h0 | h1
            · simp [h0]
            · simp [h1]
          omega
        · rcases hi.bitPow with ⟨k, hk⟩
          have hkp : 1 ≤ k := by
            rcases k with _ | k'
            · simp at hk; omega
            · omega
          rw [hk, Nat.clog_pow _ _ (by decide)]
          have hk_lt : 2 ^ k < 2 ^ st0.width := hk ▸ hlt2
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk_lt
      omega)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  exact blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 8)
      (B2 := fun s => (st0.width - Nat.clog 2 (s.regs tBit) + 1) * (6 + 2 + 2))
      (Bseq := fun _ => 10 + (st0.width + 1) * 10)
      hinit1 hwhile1 (fun _ _ _ h => h) (fun _ _ => by omega)
      (fun _ s1 _ _ => by
        have := Nat.mul_le_mul_right 10 (by omega :
          st0.width - Nat.clog 2 (s1.regs tBit) + 1 ≤ st0.width + 1)
        omega))

private theorem blockOk_divModPhase2 {R : ℕ} (rQ rR tDiv tBit tHalf tCmp : Fin R)
    (hrQ_rR : rQ ≠ rR) (hrQ_tDiv : rQ ≠ tDiv) (hrQ_tBit : rQ ≠ tBit) (hrQ_tCmp : rQ ≠ tCmp)
    (hrR_tDiv : rR ≠ tDiv) (hrR_tBit : rR ≠ tBit) (hrR_tCmp : rR ≠ tCmp)
    (htDiv_tBit : tDiv ≠ tBit) (htDiv_tCmp : tDiv ≠ tCmp) (htBit_tCmp : tBit ≠ tCmp)
    (st0 : WordState R) (A0 B0 : ℕ) (hB0 : 0 < B0) (hA0Lt : A0 < 2 ^ st0.width)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (divModPhase2Prog rQ rR tDiv tBit tCmp) dataBits M witBits wLen maxW maxMem
      (DivPhase2Inv rQ rR tDiv tBit tHalf tCmp st0 A0 B0)
      (fun _ s' => DivPhase2Inv rQ rR tDiv tBit tHalf tCmp st0 A0 B0 s' ∧ s'.regs tBit = 0)
      (fun s => (Nat.clog 2 (s.regs tBit + 1) + 1) * (0 + 10 + 2)) := by
  let Inv2 := DivPhase2Inv rQ rR tDiv tBit tHalf tCmp st0 A0 B0
  let stepIf := ifLtRegProg tCmp rR tDiv []
    (seqProg ([.sub rR rR tDiv 1 1] : List (WordInstr R)) [.add rQ rQ tBit 1])
  let PreIf2 : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st0.width ∧ s.mem = st0.mem ∧
    s.dataHead = st0.dataHead ∧ s.witHead = st0.witHead ∧
    s.regs rQ * B0 + s.regs rR = A0 ∧
    (∃ k : ℕ, s.regs tBit = 2 ^ k ∧ s.regs tDiv = B0 * s.regs tBit ∧
      s.regs rR < 2 * s.regs tDiv) ∧
    (∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
      s.regs r = st0.regs r)
  let PostStepIf : WordState R → WordState R → Prop := fun s s' =>
    s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
    s'.regs rQ * B0 + s'.regs rR = A0 ∧ s'.regs tBit = s.regs tBit ∧
    s'.regs tDiv = s.regs tDiv ∧ s'.regs rR < s.regs tDiv ∧
    (∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
      s'.regs r = s.regs r)
  have hthen2 : BlockOk ([] : List (WordInstr R)) dataBits M witBits wLen maxW maxMem
      (fun s => PreIf2 s ∧ s.regs rR < s.regs tDiv ∧ s.regs tCmp ≠ 0) PostStepIf (fun _ => 0) :=
    blockOk_mono (fun _ _ => trivial) (fun s s' ⟨hp, hlt, _⟩ hs' => by
      rw [hs']
      exact ⟨rfl, rfl, rfl, rfl, hp.2.2.2.2.2.1, rfl, rfl, hlt, fun _ _ _ _ _ _ _ => rfl⟩)
      (fun _ _ => le_refl _) blockOk_nop
  have helse2 : BlockOk (seqProg ([.sub rR rR tDiv 1 1] : List (WordInstr R))
      [.add rQ rQ tBit 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf2 s ∧ ¬ s.regs rR < s.regs tDiv ∧ s.regs tCmp = 0)
      PostStepIf (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hp, hnlt, _⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ ⟨hp, hnlt, _⟩ => ⟨hp.1, Nat.le_of_not_lt hnlt⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_sub rR rR tDiv))
        (blockOk_add rQ rQ tBit)
        (fun s s1 ⟨hp, hnlt, _⟩ hs1 => by
          rcases hp with ⟨hw1, hweq, _, _, _, hsum, ⟨k, _, hdiv, _⟩, _⟩
          rw [hs1]; refine ⟨hw1, ?_⟩
          simp only [Function.update_of_ne hrR_tBit.symm, Function.update_of_ne hrQ_rR]
          have hqLt : (s.regs rQ + s.regs tBit) * B0 ≤ A0 := by
            rw [Nat.add_mul, Nat.mul_comm (s.regs tBit) B0, ← hdiv]; omega
          have hqLeA : s.regs rQ + s.regs tBit ≤ A0 :=
            le_trans (Nat.le_mul_of_pos_right _ hB0) hqLt
          rw [hweq]; exact lt_of_le_of_lt hqLeA hA0Lt)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rcases hp with ⟨_, _, _, _, _, hsum, ⟨k, _, hdiv, _⟩, _⟩
    rw [hs', hs1]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r h1 h2 _ _ _ _ => ?_⟩
    · simp only [Function.update_self, Function.update_of_ne hrQ_rR,
        Function.update_of_ne hrQ_rR.symm, Function.update_of_ne hrR_tBit.symm]
      rw [Nat.add_mul, Nat.mul_comm (s.regs tBit) B0, ← hdiv]; omega
    · simp only [Function.update_of_ne hrQ_tBit.symm, Function.update_of_ne hrR_tBit.symm]
    · simp only [Function.update_of_ne hrQ_tDiv.symm, Function.update_of_ne hrR_tDiv.symm]
    · simp only [Function.update_of_ne hrQ_rR.symm, Function.update_self]; omega
    · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
  have hstepIf : BlockOk stepIf dataBits M witBits wLen maxW maxMem PreIf2 PostStepIf
      (fun _ => 8) :=
    blockOk_ifLtRegExact (rCmp := tCmp) (r1 := rR) (r2 := tDiv)
      (Pre := PreIf2) (Post := PostStepIf)
      (BThen := fun _ => 0) (BElse := fun _ => 2) (BIf := fun _ => 8)
      hrR_tCmp.symm htDiv_tCmp.symm
      (fun _ h => h.1) (fun _ _ h hp => by rw [hp.1]; exact h.1)
      (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun s v ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ =>
        ⟨c1, c2, c3, c4, c5,
          by simpa [Function.update_of_ne hrQ_tCmp, Function.update_of_ne hrR_tCmp] using c6,
          by simpa [Function.update_of_ne htBit_tCmp, Function.update_of_ne htDiv_tCmp,
            Function.update_of_ne hrR_tCmp] using c7,
          fun r h1 h2 h3 h4 h5 h6 => by
            simpa [Function.update_of_ne h6] using c8 r h1 h2 h3 h4 h5 h6⟩)
      (fun _ _ _ _ ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ =>
        ⟨d1, d2, d3, d4, d5, by simpa [Function.update_of_ne htBit_tCmp] using d6,
          by simpa [Function.update_of_ne htDiv_tCmp] using d7,
          by simpa [Function.update_of_ne htDiv_tCmp] using d8,
          fun r h1 h2 h3 h4 h5 h6 => by
            simpa [Function.update_of_ne h6] using d9 r h1 h2 h3 h4 h5 h6⟩)
      hthen2 helse2 (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  let body2 := seqProg stepIf (seqProg ([.shr1 tDiv tDiv 1] : List (WordInstr R))
    [.shr1 tBit tBit 1])
  have hbody2 : BlockOk body2 dataBits M witBits wLen maxW maxMem
      (fun s => Inv2 s ∧ s.regs tBit ≠ 0)
      (fun sc s' => Inv2 s' ∧ Nat.clog 2 (s'.regs tBit + 1) < Nat.clog 2 (sc.regs tBit + 1))
      (fun _ => 10) := by
    have hshr2 : BlockOk (seqProg ([.shr1 tDiv tDiv 1] : List (WordInstr R))
        [.shr1 tBit tBit 1]) dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width)
        (fun s s' => ∃ s1 : WordState R,
          s1 = { s with pc := s1.pc, regs := Function.update s.regs tDiv (s.regs tDiv / 2) } ∧
          s' = { s1 with pc := s'.pc, regs := Function.update s1.regs tBit (s1.regs tBit / 2) })
        (fun _ => 2) :=
      blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_shr1 tDiv tDiv) (blockOk_shr1 tBit tBit)
        (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    refine blockOk_mono (fun s ⟨hi, hnz⟩ => by
      rcases hi.disj with ⟨h0, _⟩ | hk
      · exact absurd h0 hnz
      · exact ⟨hi.w1, hi.weq, hi.mem, hi.dh, hi.wh, hi.sumEq, hk, hi.pres⟩)
      (fun s s' ⟨hi, hnz⟩ ⟨s1, hs1if, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 8) (B2 := fun _ => 2) (Bseq := fun _ => 10)
        hstepIf hshr2
        (fun _ s1 hp hs1 => by rw [hs1.1]; exact hp.1)
        (fun _ _ => by simp) (fun _ _ _ _ => by omega))
    rcases hi with ⟨hw1, hweq, hmem, hdh, hwh, _, hdisj, hpres⟩
    rcases hdisj with ⟨h0, _⟩ | ⟨k, hk, hdiv, _⟩
    · exact absurd h0 hnz
    · rcases hs1if with ⟨w1, m1, dh1, wh1, sum1, hb1, hd1, hrlt1, hpres1⟩
      rw [hs', hs2]
      have hclog1 : Nat.clog 2 (s.regs tBit + 1) = Nat.clog 2 (s.regs tBit / 2 + 1) + 1 := by
        rw [Nat.clog_of_one_lt (by decide) (by omega)]; congr 1; congr 1; omega
      have hdisj' :
          (Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
            (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) tBit = 0 ∧
           Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
            (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) rR < B0) ∨
          (∃ k', Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
            (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) tBit = 2 ^ k' ∧
           Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
            (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) tDiv =
            B0 * Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
              (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) tBit ∧
           Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
            (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) rR <
            2 * Function.update (Function.update s1.regs tDiv (s1.regs tDiv / 2)) tBit
              (Function.update s1.regs tDiv (s1.regs tDiv / 2) tBit / 2) tDiv) := by
        simp only [Function.update_self, Function.update_of_ne htDiv_tBit,
          Function.update_of_ne htDiv_tBit.symm, Function.update_of_ne hrR_tDiv,
          Function.update_of_ne hrR_tBit]
        rw [hb1, hd1, hk, hdiv, hk]
        rcases k with _ | k'
        · left; refine ⟨by decide, by simpa [hk, hdiv] using hrlt1⟩
        · right; refine ⟨k', ?_, ?_, ?_⟩
          · rw [pow_succ', Nat.mul_div_cancel_left _ (by decide)]
          · rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm B0 2, Nat.mul_assoc,
              Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
          · have : s1.regs rR < B0 * 2 ^ (k' + 1) := by simpa [hdiv, hk] using hrlt1
            rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm B0 2, Nat.mul_assoc,
              Nat.mul_div_cancel_left _ (by decide)]
            have heq : B0 * 2 ^ (k' + 1) = 2 * (B0 * 2 ^ k') := by rw [pow_succ']; ring
            simpa [heq] using this
      refine ⟨⟨by simp [w1, hw1], w1.trans hweq, m1.trans hmem, dh1.trans hdh, wh1.trans hwh,
        by simpa [hrQ_tBit, hrQ_tDiv, hrR_tBit, hrR_tDiv] using sum1, hdisj', ?_⟩, ?_⟩
      · intro r h1 h2 h3 h4 h5 h6
        simp only [Function.update_of_ne h4, Function.update_of_ne h3]
        exact (hpres1 r h1 h2 h3 h4 h5 h6).trans (hpres r h1 h2 h3 h4 h5 h6)
      · simp only [Function.update_self, Function.update_of_ne htDiv_tBit.symm, hb1]; omega
  exact blockOk_whileRegNz (condBlk := []) (bodyBlk := body2) (rCond := tBit)
    (Inv := Inv2) (BodyPre := fun s => Inv2 s ∧ s.regs tBit ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv2 s ∧ s.regs tBit = 0)
    (Var := fun s => Nat.clog 2 (s.regs tBit + 1)) 0 10
    (fun _ h => h.w1) (fun _ _ h hc => by rw [hc]; exact h.w1)
    (fun _ _ h => ⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.sumEq, h.disj, h.pres⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.sumEq, h.disj, h.pres⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.w1, h.weq, h.mem, h.dh, h.wh, h.sumEq, h.disj, h.pres⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_nop)
    hbody2
    (fun _ _ hi hc hz => by
      rw [hc] at hz ⊢
      exact ⟨⟨hi.w1, hi.weq, hi.mem, hi.dh, hi.wh, hi.sumEq, hi.disj, hi.pres⟩, hz⟩)
    (fun _ _ hi hc hnz => by
      rw [hc] at hnz ⊢
      exact ⟨⟨⟨hi.w1, hi.weq, hi.mem, hi.dh, hi.wh, hi.sumEq, hi.disj, hi.pres⟩, hnz⟩,
        le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.clog_pos (by decide) (by omega))
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)

/-- Unsigned division and remainder `(rQ, rR) := (regs rA / regs rB, regs rA % regs rB)`
in `O(W)` steps when `0 < regs rB`. Requires all 8 registers pairwise distinct. -/
def divModProg {R : ℕ} (rQ rR rA rB tDiv tBit tHalf tCmp : Fin R) : List (WordInstr R) :=
  ifLtRegProg tCmp rA rB
    (seqProg [.zero rQ 1] [.copy rR rA 1])
    (seqProg (divModPhase1Prog rQ rR rA rB tDiv tBit tHalf tCmp)
      (divModPhase2Prog rQ rR tDiv tBit tCmp))

theorem blockOk_divMod {R : ℕ} (rQ rR rA rB tDiv tBit tHalf tCmp : Fin R)
    (hNodup : ([rQ, rR, rA, rB, tDiv, tBit, tHalf, tCmp] : List (Fin R)).Nodup)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (divModProg rQ rR rA rB tDiv tBit tHalf tCmp) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 0 < st.regs rB)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs rQ = st.regs rA / st.regs rB ∧ st'.regs rR = st.regs rA % st.regs rB ∧
        (∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
          st'.regs r = st.regs r))
      (fun st => 40 + (st.width + 1) * 24) := by
  rcases List.nodup_cons.mp hNodup with ⟨hrQ_mem, hN1⟩
  rcases List.nodup_cons.mp hN1 with ⟨hrR_mem, hN2⟩
  rcases List.nodup_cons.mp hN2 with ⟨hrA_mem, hN3⟩
  rcases List.nodup_cons.mp hN3 with ⟨hrB_mem, hN4⟩
  rcases List.nodup_cons.mp hN4 with ⟨htDiv_mem, hN5⟩
  rcases List.nodup_cons.mp hN5 with ⟨htBit_mem, _⟩
  have hrQ_rR : rQ ≠ rR := fun h => hrQ_mem (by simp [h])
  have hrQ_rA : rQ ≠ rA := fun h => hrQ_mem (by simp [h])
  have hrQ_tDiv : rQ ≠ tDiv := fun h => hrQ_mem (by simp [h])
  have hrQ_tBit : rQ ≠ tBit := fun h => hrQ_mem (by simp [h])
  have hrQ_tCmp : rQ ≠ tCmp := fun h => hrQ_mem (by simp [h])
  have hrR_tDiv : rR ≠ tDiv := fun h => hrR_mem (by simp [h])
  have hrR_tBit : rR ≠ tBit := fun h => hrR_mem (by simp [h])
  have hrR_tCmp : rR ≠ tCmp := fun h => hrR_mem (by simp [h])
  have hrA_tCmp : rA ≠ tCmp := fun h => hrA_mem (by simp [h])
  have hrB_tCmp : rB ≠ tCmp := fun h => hrB_mem (by simp [h])
  have htDiv_tBit : tDiv ≠ tBit := fun h => htDiv_mem (by simp [h])
  have htDiv_tCmp : tDiv ≠ tCmp := fun h => htDiv_mem (by simp [h])
  have htBit_tCmp : tBit ≠ tCmp := fun h => htBit_mem (by simp [h])
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let A0 := st.regs rA
  let B0 := st.regs rB
  have hA0Lt : A0 < 2 ^ st.width := hinv.2.2.1 rA
  have hB0Pos : 0 < B0 := hpre.2
  let PreIf : WordState R → Prop := fun s =>
    1 ≤ s.width ∧ s.width = st.width ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧
    s.witHead = st.witHead ∧ s.regs rA = A0 ∧ s.regs rB = B0 ∧
    (∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
      s.regs r = st.regs r)
  let PostIf : WordState R → WordState R → Prop := fun s s' =>
    s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
    s'.regs rQ = A0 / B0 ∧ s'.regs rR = A0 % B0 ∧
    (∀ r, r ≠ rQ → r ≠ rR → r ≠ tDiv → r ≠ tBit → r ≠ tHalf → r ≠ tCmp →
      s'.regs r = s.regs r)
  have hthen : BlockOk (seqProg ([.zero rQ 1] : List (WordInstr R)) [.copy rR rA 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ s.regs rA < s.regs rB ∧ s.regs tCmp ≠ 0) PostIf (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h.1.1)
      (fun s s' ⟨⟨_, _, _, _, _, hrA, hrB, _⟩, hlt, _⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_zero rQ) (blockOk_copy rR rA)
        (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    rw [hs', hs1]
    have hlt0 : A0 < B0 := by omega
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r h1 h2 _ _ _ _ => ?_⟩
    · simp only [Function.update_of_ne hrQ_rR, Function.update_self, Nat.div_eq_of_lt hlt0]
    · simp only [Function.update_self, Function.update_of_ne hrQ_rA.symm, hrA,
        Nat.mod_eq_of_lt hlt0]
    · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
  have helse : BlockOk (seqProg (divModPhase1Prog rQ rR rA rB tDiv tBit tHalf tCmp)
      (divModPhase2Prog rQ rR tDiv tBit tCmp))
      dataBits M witBits wLen maxW maxMem
      (fun s => PreIf s ∧ ¬ s.regs rA < s.regs rB ∧ s.regs tCmp = 0)
      PostIf (fun _ => 12 + (st.width + 1) * 22) := by
    intro p' o' s' b' rF' hr' hl' hp' hi' ⟨hpre', hnlt, _⟩ hc'
    have hB0Le : B0 ≤ A0 := by rcases hpre' with ⟨_, _, _, _, _, hrA, hrB, _⟩; omega
    have hph1 := blockOk_divModPhase1 rQ rR rA rB tDiv tBit tHalf tCmp hNodup st A0 B0
      hB0Pos hB0Le hA0Lt hpre.1 (dataBits := dataBits) (M := M) (witBits := witBits)
      (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
    have hph2 := blockOk_divModPhase2 rQ rR tDiv tBit tHalf tCmp hrQ_rR hrQ_tDiv hrQ_tBit
      hrQ_tCmp hrR_tDiv hrR_tBit hrR_tCmp htDiv_tBit htDiv_tCmp htBit_tCmp st A0 B0
      hB0Pos hA0Lt (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
      (maxW := maxW) (maxMem := maxMem)
    have hseq := blockOk_seq (B1 := fun _ => 10 + (st.width + 1) * 10)
      (B2 := fun s => (Nat.clog 2 (s.regs tBit + 1) + 1) * (0 + 10 + 2))
      (Bseq := fun _ => 12 + (st.width + 1) * 22)
      hph1 hph2
      (fun _ s1 _ ⟨hi1, hhalfLt⟩ => by
        have hA0Lt2 : A0 < 2 * s1.regs tDiv := by have := hi1.half; omega
        exact ⟨hi1.w1, hi1.weq, hi1.mem, hi1.dh, hi1.wh, by simp [hi1.q0, hi1.rA0],
          Or.inr ⟨hi1.bitPow.choose, hi1.bitPow.choose_spec, hi1.divEq,
            by simpa [hi1.rA0] using hA0Lt2⟩, hi1.pres⟩)
      (fun _ _ => by omega)
      (fun _ s1 _ ⟨hi1, _⟩ => by
        have hclog : Nat.clog 2 (s1.regs tBit + 1) ≤ st.width := by
          have := hi1.bitLe; have := hi1.divLe
          exact Nat.clog_le_of_le_pow (by omega)
        have := Nat.mul_le_mul_right 12 (by omega : Nat.clog 2 (s1.regs tBit + 1) + 1 ≤
          st.width + 1)
        omega)
    refine hseq p' o' s' b' rF' hr' hl' hp' hi' hpre' (fun st' hpc' hinv' ⟨_, _, hi2, ht0⟩ => ?_)
    rcases hi2 with ⟨_, hweq', hmem', hdh', hwh', hsum, hdisj, hpres'⟩
    rcases hdisj with ⟨_, hrLt⟩ | ⟨k, hk, _, _⟩
    · have hdiv : A0 / B0 = st'.regs rQ := by
        rw [← hsum, Nat.mul_comm, Nat.mul_add_div hB0Pos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
      have hmod : A0 % B0 = st'.regs rR := by
        rw [← hsum, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
      rcases hpre' with ⟨_, hweq, hmem, hdh, hwh, _, _, hpres⟩
      exact hc' st' hpc' hinv' ⟨hweq'.trans hweq.symm, hmem'.trans hmem.symm,
        hdh'.trans hdh.symm, hwh'.trans hwh.symm, hdiv.symm, hmod.symm,
        fun r h1 h2 h3 h4 h5 h6 =>
          (hpres' r h1 h2 h3 h4 h5 h6).trans (hpres r h1 h2 h3 h4 h5 h6).symm⟩
    · exact absurd hk (by rw [ht0]; exact (Nat.two_pow_pos k).ne)
  have hif := blockOk_ifLtRegExact (rCmp := tCmp) (r1 := rA) (r2 := rB)
    (Pre := PreIf) (Post := PostIf)
    (BThen := fun _ => 2) (BElse := fun _ => 12 + (st.width + 1) * 22)
    (BIf := fun _ => 40 + (st.width + 1) * 24)
    hrA_tCmp.symm hrB_tCmp.symm
    (fun _ h => h.1) (fun _ _ h hp => by rw [hp.1]; exact h.1)
    (fun _ _ ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ => ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩)
    (fun _ _ _ _ h => h) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
    (fun s v ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ =>
      ⟨c1, c2, c3, c4, c5, by simpa [Function.update_of_ne hrA_tCmp] using c6,
        by simpa [Function.update_of_ne hrB_tCmp] using c7,
        fun r h1 h2 h3 h4 h5 h6 => by
          simpa [Function.update_of_ne h6] using c8 r h1 h2 h3 h4 h5 h6⟩)
    (fun _ _ _ _ ⟨d1, d2, d3, d4, d5, d6, hpres'⟩ =>
      ⟨d1, d2, d3, d4, d5, d6, fun r h1 h2 h3 h4 h5 h6 => by
        simpa [Function.update_of_ne h6] using hpres' r h1 h2 h3 h4 h5 h6⟩)
    hthen helse (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  unfold divModProg at hrel hlen
  exact hif prog off st b remFuel hrel hlen hpc hinv
    ⟨hpre.1, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩ hcont

end ArithmeticAndBitMacros

section StartupPhase0

/-- Target word width `1300 * (Nat.clog 2 (M + 2) + 2)` ensuring `(M + 2)^1300 ≤ 2^(targetW M)`. -/
def targetW (M : ℕ) : ℕ :=
  1300 * (Nat.clog 2 (M + 2) + 2)

/-- Witness length bound `(1 + (M + 2)^100) * (M + 2)^300` (equals `transferWitBound M`). -/
def witBound (M : ℕ) : ℕ :=
  (1 + (M + 2) ^ 100) * (M + 2) ^ 300

theorem targetW_ge_3900 (M : ℕ) : 3900 ≤ targetW M := by
  have hpos : 1 ≤ Nat.clog 2 (M + 2) := Nat.clog_pos (by decide) (by omega)
  unfold targetW; omega

theorem pow_targetW_ge (M : ℕ) : (M + 2) ^ 1300 ≤ 2 ^ targetW M := by
  have h1 : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.le_pow_clog (by decide) (M + 2)
  have h2 : (M + 2) ^ 1300 ≤ (2 ^ Nat.clog 2 (M + 2)) ^ 1300 :=
    pow_le_pow_left₀ (Nat.zero_le _) h1 1300
  have h3 : (2 ^ Nat.clog 2 (M + 2)) ^ 1300 = 2 ^ (1300 * Nat.clog 2 (M + 2)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h4 : 2 ^ (1300 * Nat.clog 2 (M + 2)) ≤ 2 ^ targetW M := by
    apply pow_le_pow_right₀ (by decide)
    unfold targetW; omega
  exact le_trans h2 (le_trans (le_of_eq h3) h4)

private theorem pow_lt_pow_nat {a m n : ℕ} (ha : 1 < a) (hmn : m < n) : a ^ m < a ^ n := by
  have hle : a ^ (m + 1) ≤ a ^ n := pow_le_pow_right₀ (by omega) hmn
  have hpos : 0 < a ^ m := Nat.pow_pos (by omega)
  have hlt1 : a ^ m < a ^ m * a := by
    calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
      _ < a ^ m * a := Nat.mul_lt_mul_of_pos_left ha hpos
  calc a ^ m < a ^ m * a := hlt1
    _ = a ^ (m + 1) := (pow_succ a m).symm
    _ ≤ a ^ n := hle

theorem witBound_add2_lt_pow_targetW (M : ℕ) : witBound M + 2 < 2 ^ targetW M := by
  have hM2 : 2 ≤ M + 2 := by omega
  have h1le : 1 ≤ (M + 2) ^ 100 := Nat.pow_pos (by omega)
  have hadd : 1 + (M + 2) ^ 100 ≤ 2 * (M + 2) ^ 100 := by omega
  have hmul : witBound M ≤ 2 * (M + 2) ^ 100 * (M + 2) ^ 300 :=
    Nat.mul_le_mul_right _ hadd
  have hpow : 2 * (M + 2) ^ 100 * (M + 2) ^ 300 = 2 * (M + 2) ^ 400 := by
    rw [mul_assoc, ← pow_add]
  have h401 : 2 * (M + 2) ^ 400 ≤ (M + 2) ^ 401 := by
    calc 2 * (M + 2) ^ 400 ≤ (M + 2) * (M + 2) ^ 400 := Nat.mul_le_mul_right _ hM2
      _ = (M + 2) ^ 401 := by rw [← pow_succ']
  have hwit_le : witBound M ≤ (M + 2) ^ 401 := le_trans hmul (le_trans (le_of_eq hpow) h401)
  have h401_pos : 2 ≤ (M + 2) ^ 401 := by
    calc 2 ≤ (M + 2) ^ 1 := by simp [hM2]
      _ ≤ (M + 2) ^ 401 := pow_le_pow_right₀ (by omega) (by decide)
  have h402 : witBound M + 2 ≤ (M + 2) ^ 402 := by
    calc witBound M + 2 ≤ (M + 2) ^ 401 + 2 := Nat.add_le_add_right hwit_le 2
      _ ≤ 2 * (M + 2) ^ 401 := by omega
      _ ≤ (M + 2) * (M + 2) ^ 401 := Nat.mul_le_mul_right _ hM2
      _ = (M + 2) ^ 402 := by rw [← pow_succ']
  have hlt : (M + 2) ^ 402 < (M + 2) ^ 1300 := pow_lt_pow_nat (by omega) (by decide)
  exact lt_of_le_of_lt h402 (lt_of_lt_of_le hlt (pow_targetW_ge M))

theorem targetW_lt_pow_add20 (M wScan : ℕ) (hw : 1 ≤ wScan) (hM : M < 2 ^ wScan) :
    targetW M < 2 ^ (wScan + 20) := by
  have h1le : 1 ≤ 2 ^ wScan := Nat.two_pow_pos wScan
  have hM2 : M + 2 ≤ 2 ^ (wScan + 1) := by
    rw [pow_succ']; omega
  have hclog : Nat.clog 2 (M + 2) ≤ wScan + 1 := Nat.clog_le_of_le_pow hM2
  have htw : targetW M ≤ 1300 * (wScan + 3) := by unfold targetW; omega
  have aux : ∀ k : ℕ, 1300 * (k + 4) < 2 ^ (k + 21) := by
    intro k
    induction k with
    | zero => decide
    | succ k' ih =>
      rw [pow_succ']; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h1 : k + 1 + 3 = k + 4 := by omega
  have h2 : k + 1 + 20 = k + 21 := by omega
  rw [h2]; have := aux k; omega

theorem add20_le_targetW (M wScan : ℕ) (hpow : 1 < wScan → 2 ^ (wScan - 1) ≤ M) :
    wScan + 20 ≤ targetW M := by
  by_cases h1 : wScan ≤ 1
  · have := targetW_ge_3900 M; omega
  · have h1lt : 1 < wScan := Nat.lt_of_not_le h1
    have hpowM : 2 ^ (wScan - 1) < M + 2 := lt_of_le_of_lt (hpow h1lt) (by omega)
    have hlt2 : 2 ^ (wScan - 1) < 2 ^ Nat.clog 2 (M + 2) :=
      lt_of_lt_of_le hpowM (Nat.le_pow_clog (by decide) (M + 2))
    have hltW : wScan - 1 < Nat.clog 2 (M + 2) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    unfold targetW; omega

def sRegM : Fin 16 := 0
def sRegWLen : Fin 16 := 1
def sRegW : Fin 16 := 2
def sRegFlag : Fin 16 := 3
def sRegPow : Fin 16 := 4
def sRegTmp : Fin 16 := 5
def sRegT1 : Fin 16 := 6
def sRegT2 : Fin 16 := 7
def sRegT3 : Fin 16 := 8
def sRegT4 : Fin 16 := 9
def sRegT5 : Fin 16 := 10
def sRegBound : Fin 16 := 11
def sRegOk : Fin 16 := 12

def scanDataStepProg : List (WordInstr 16) :=
  [ .dataStep 1 1 6
  , .inc sRegM 2 7
  , .growWidth 3
  , .inc sRegW 4 4
  , .shl1 sRegPow sRegPow 5
  , .copy sRegM sRegPow 7
  , .zero sRegFlag 7
  ]

@[simp]
theorem scanDataStepProg_length : scanDataStepProg.length = 7 := rfl

private structure ScanDataInv (M : ℕ) (s : WordState 16) : Prop where
  w1 : 1 ≤ s.width
  memEmpty : s.mem = []
  wh0 : s.witHead = 0
  wEq : s.regs sRegW = s.width
  powEq : s.regs sRegPow = 2 ^ (s.width - 1)
  dh1 : 1 ≤ s.dataHead
  dhLe : s.dataHead ≤ M + 1
  mEq : s.regs sRegM = s.dataHead - 1
  mLt : s.regs sRegM < 2 ^ s.width
  powM : 1 < s.width → 2 ^ (s.width - 1) ≤ M
  flagZero : s.regs sRegFlag = 0 → s.dataHead = M + 1

private theorem blockOk_scanDataStep {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxW : targetW M ≤ maxW) :
    BlockOk scanDataStepProg dataBits M witBits wLen maxW maxMem
      (fun s => ScanDataInv M s ∧ s.regs sRegFlag ≠ 0)
      (fun sc s' => ScanDataInv M s' ∧
        (M + 1 - s'.dataHead + (if s'.regs sRegFlag = 0 then 0 else 1) <
         M + 1 - sc.dataHead + (if sc.regs sRegFlag = 0 then 0 else 1)))
      (fun _ => 6) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hst, hfnz⟩ hcont
  simp only [scanDataStepProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .dataStep 1 1 6) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .inc sRegM 2 7) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .growWidth 3) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .inc sRegW 4 4) hrel (i := 3) (by simp) rfl
  have hi4 := relocatesTo_at (ins := .shl1 sRegPow sRegPow 5) hrel (i := 4) (by simp) rfl
  have hi5 := relocatesTo_at (ins := .copy sRegM sRegPow 7) hrel (i := 5) (by simp) rfl
  have hi6 := relocatesTo_at (ins := .zero sRegFlag 7) hrel (i := 6) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3 hi4 hi5 hi6
  rw [Nat.add_zero] at hi0
  by_cases hdhLe : st.dataHead ≤ M
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1, dataHead := st.dataHead + 1 } := by
      simp only [stepWordInstr, hpc, hi0, hst.w1, ↓reduceIte,
        Nat.ne_of_gt hst.dh1, hdhLe]
      split_ifs <;> rfl
    have hinv1 : WordStateInv M wLen maxW maxMem
        { st with pc := off + 1, dataHead := st.dataHead + 1 } :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by dsimp only; omega, hinv.2.2.2.2.2.1,
        fun h => by dsimp only at h; have := hst.w1; omega⟩
    have hsafe0 : WordStepSafe prog.length maxW maxMem st
        (.dataStep (off + 1) (off + 1) (off + 6)) :=
      ⟨hst.w1, hst.dh1, by omega, by omega, by omega⟩
    let st1 : WordState 16 := { st with pc := off + 1, dataHead := st.dataHead + 1 }
    by_cases hov : st.regs sRegM + 1 = 2 ^ st.width
    · have hpowLeM : 2 ^ st.width ≤ M := by
        have := hst.mEq; have := hst.dh1; omega
      have hwLtClog : st.width < Nat.clog 2 (M + 2) := by
        have hlt2 : 2 ^ st.width < 2 ^ Nat.clog 2 (M + 2) :=
          lt_of_le_of_lt hpowLeM (lt_of_lt_of_le (by omega : M < M + 2)
            (Nat.le_pow_clog (by decide) (M + 2)))
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
      have hwgMax : st.width + 1 ≤ maxW := by
        have : Nat.clog 2 (M + 2) ≤ targetW M := by unfold targetW; omega
        omega
      have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
          Sum.inr { st1 with pc := off + 2, regs := Function.update st1.regs sRegM 0 } := by
        simp [stepWordInstr, st1, hi1, hst.w1, hov, wordMask]
      let st2 : WordState 16 :=
        { st1 with pc := off + 2, regs := Function.update st1.regs sRegM 0 }
      have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
        refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
          hinv1.2.2.2.2.2.1, fun h => by dsimp only [st2, st1] at h; have := hst.w1; omega⟩
        by_cases hj : j = sRegM
        · subst hj; simp [st2, st1]
        · simp [st2, st1, Function.update_of_ne hj, hinv.2.2.1 j]
      have hstep2 : stepWordInstr prog dataBits M witBits wLen st2 =
          Sum.inr { st2 with pc := off + 3, width := st.width + 1 } := by
        simp [stepWordInstr, st2, st1, hi2, hst.w1, hst.memEmpty]
      let st3 : WordState 16 := { st2 with pc := off + 3, width := st.width + 1 }
      have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
        refine ⟨hwgMax, hinv2.2.1, fun j => ?_, fun x hx => by
            rw [show st3.mem = [] from hst.memEmpty] at hx; simp at hx,
          hinv2.2.2.2.2.1, hinv2.2.2.2.2.2.1, fun h => by
            have hw3 : st3.width = st.width + 1 := rfl
            rw [hw3] at h; omega⟩
        exact lt_of_lt_of_le (hinv2.2.2.1 j) (Nat.pow_le_pow_right (by decide) (by
          have hw2 : st2.width = st.width := rfl
          have hw3 : st3.width = st.width + 1 := rfl
          omega))
      have hw1Lt : st.regs sRegW + 1 < 2 ^ (st.width + 1) := by
        have hltp : st.width < 2 ^ st.width := Nat.lt_pow_self (by decide : 1 < 2)
        have := hst.wEq; rw [pow_succ']; omega
      have hw1Mod : wordMask (st.width + 1) (st.regs sRegW + 1) = st.width + 1 := by
        rw [wordMask, hst.wEq, Nat.mod_eq_of_lt (by have := hst.wEq; omega)]
      have hw1Ne : st.regs sRegW + 1 ≠ 2 ^ (st.width + 1) := by omega
      have hstep3 : stepWordInstr prog dataBits M witBits wLen st3 =
          Sum.inr { st3 with
            pc := off + 4
            regs := Function.update st3.regs sRegW (st.width + 1) } := by
        have hneMW : sRegW ≠ sRegM := by decide
        simp [stepWordInstr, st3, st2, st1, hi3, Function.update_of_ne hneMW, hw1Ne, hw1Mod]
      let st4 : WordState 16 :=
        { st3 with pc := off + 4, regs := Function.update st3.regs sRegW (st.width + 1) }
      have hinv4 : WordStateInv M wLen maxW maxMem st4 := by
        refine ⟨hinv3.1, hinv3.2.1, fun j => ?_, hinv3.2.2.2.1, hinv3.2.2.2.2.1,
          hinv3.2.2.2.2.2.1, fun h => by dsimp only [st4, st3] at h; omega⟩
        by_cases hj : j = sRegW
        · subst hj
          have hw4 : st4.regs sRegW = st.regs sRegW + 1 := by
            dsimp only [st4]; simp [hst.wEq]
          have hwd4 : st4.width = st.width + 1 := rfl
          rw [hw4, hwd4]; exact hw1Lt
        · simp [st4, Function.update_of_ne hj, hinv3.2.2.1 j]
      have hpow2 : st.regs sRegPow * 2 = 2 ^ st.width := by
        rw [hst.powEq, ← pow_succ, Nat.sub_add_cancel hst.w1]
      have hpow2Lt : st.regs sRegPow * 2 < 2 ^ (st.width + 1) := by
        rw [hpow2]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      have hpowMod : wordMask (st.width + 1) (st.regs sRegPow * 2) = 2 ^ st.width := by
        rw [wordMask, hpow2, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      have hstep4 : stepWordInstr prog dataBits M witBits wLen st4 =
          Sum.inr { st4 with
            pc := off + 5
            regs := Function.update st4.regs sRegPow (2 ^ st.width) } := by
        have hp1 : sRegPow ≠ sRegW := by decide
        have hp2 : sRegPow ≠ sRegM := by decide
        simp [stepWordInstr, st4, st3, st2, st1, hi4, Function.update_of_ne hp1,
          Function.update_of_ne hp2, hpowMod]
      let st5 : WordState 16 :=
        { st4 with pc := off + 5, regs := Function.update st4.regs sRegPow (2 ^ st.width) }
      have hinv5 : WordStateInv M wLen maxW maxMem st5 := by
        refine ⟨hinv4.1, hinv4.2.1, fun j => ?_, hinv4.2.2.2.1, hinv4.2.2.2.2.1,
          hinv4.2.2.2.2.2.1, fun h => by dsimp only [st5, st4, st3] at h; omega⟩
        by_cases hj : j = sRegPow
        · subst hj
          simpa [st5] using Nat.pow_lt_pow_right (by decide) (by omega : st.width < st.width + 1)
        · simp [st5, Function.update_of_ne hj, hinv4.2.2.1 j]
      have hstep5 : stepWordInstr prog dataBits M witBits wLen st5 =
          Sum.inr { st5 with
            pc := off + 7
            regs := Function.update st5.regs sRegM (2 ^ st.width) } := by
        have hmP : sRegM ≠ sRegPow := by decide
        simp [stepWordInstr, st5, st4, st3, st2, st1, hi5]
      let st6 : WordState 16 :=
        { st5 with pc := off + 7, regs := Function.update st5.regs sRegM (2 ^ st.width) }
      have hinv6 : WordStateInv M wLen maxW maxMem st6 := by
        refine ⟨hinv5.1, hinv5.2.1, fun j => ?_, hinv5.2.2.2.1, hinv5.2.2.2.2.1,
          hinv5.2.2.2.2.2.1, fun h => by dsimp only [st6, st5, st4, st3] at h; omega⟩
        by_cases hj : j = sRegM
        · subst hj
          simpa [st6] using Nat.pow_lt_pow_right (by decide) (by omega : st.width < st.width + 1)
        · simp [st6, Function.update_of_ne hj, hinv5.2.2.1 j]
      have hpost6 : ScanDataInv M st6 ∧
          (M + 1 - st6.dataHead + (if st6.regs sRegFlag = 0 then 0 else 1) <
           M + 1 - st.dataHead + (if st.regs sRegFlag = 0 then 0 else 1)) := by
        have hm1 : sRegM ≠ sRegPow := by decide
        have hm2 : sRegM ≠ sRegW := by decide
        have hf1 : sRegFlag ≠ sRegM := by decide
        have hf2 : sRegFlag ≠ sRegPow := by decide
        have hf3 : sRegFlag ≠ sRegW := by decide
        have hw1 : sRegW ≠ sRegM := by decide
        have hw2 : sRegW ≠ sRegPow := by decide
        have hp1 : sRegPow ≠ sRegM := by decide
        refine ⟨⟨by dsimp [st6, st5, st4, st3]; omega, hst.memEmpty, hst.wh0, ?_, ?_,
          by dsimp [st6, st5, st4, st3, st2, st1]; omega,
          by dsimp [st6, st5, st4, st3, st2, st1]; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [st6, st5, st4, st3, Function.update_of_ne hw1, Function.update_of_ne hw2]
        · simp [st6, st5, st4, st3, Function.update_of_ne hp1]
        · simp [st6, st5, st4, st3, st2, st1]; have := hst.mEq; have := hst.dh1; omega
        · simpa [st6, st5, st4, st3] using
            Nat.pow_lt_pow_right (by decide) (by omega : st.width < st.width + 1)
        · intro _; simpa [st6, st5, st4, st3] using hpowLeM
        · simp only [st6, st5, st4, st3, st2, st1, Function.update_of_ne hf1,
            Function.update_of_ne hf2, Function.update_of_ne hf3]
          exact fun h => absurd h hfnz
        · simp only [st6, st5, st4, st3, st2, st1, Function.update_of_ne hf1,
            Function.update_of_ne hf2, Function.update_of_ne hf3, hfnz, ↓reduceIte]
          omega
      have hct := hcont st6 rfl hinv6 hpost6
      have c5 := haltsWith_step (st := st5) (ins := .copy sRegM sRegPow (off + 7)) hi5
        ⟨by dsimp [st5, st4, st3]; omega, by omega⟩ hstep5 ⟨hinv6.1, hinv6.2.1⟩ hct
      have c4 := haltsWith_step (st := st4) (ins := .shl1 sRegPow sRegPow (off + 5)) hi4
        ⟨by dsimp [st4, st3]; omega, by omega⟩ hstep4 ⟨hinv5.1, hinv5.2.1⟩ c5
      have c3 := haltsWith_step (st := st3) (ins := .inc sRegW (off + 4) (off + 4)) hi3
        ⟨by dsimp [st3]; omega, by omega, by omega⟩ hstep3 ⟨hinv4.1, hinv4.2.1⟩ c4
      have c2 := haltsWith_step (st := st2) (ins := .growWidth (off + 3)) hi2
        ⟨by dsimp [st2, st1]; exact hst.w1, hst.memEmpty, hwgMax, by omega⟩ hstep2
        ⟨hinv3.1, hinv3.2.1⟩ c3
      have c1 := haltsWith_step (st := st1) (ins := .inc sRegM (off + 2) (off + 7)) hi1
        ⟨hst.w1, by omega, by omega⟩ hstep1 ⟨hinv2.1, hinv2.2.1⟩ c2
      have c0 := haltsWith_step (ins := .dataStep (off + 1) (off + 1) (off + 6)) (hpc ▸ hi0)
        hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
    · have hmLt : st.regs sRegM + 1 < 2 ^ st.width := by
        have := hinv.2.2.1 sRegM; omega
      have hmod : wordMask st.width (st.regs sRegM + 1) = st.regs sRegM + 1 := by
        rw [wordMask, Nat.mod_eq_of_lt hmLt]
      have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
          Sum.inr { st1 with
            pc := off + 7
            regs := Function.update st1.regs sRegM (st.regs sRegM + 1) } := by
        simp [stepWordInstr, st1, hi1, hst.w1, hov, hmod]
      let st2 : WordState 16 :=
        { st1 with pc := off + 7, regs := Function.update st1.regs sRegM (st.regs sRegM + 1) }
      have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
        refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
          hinv1.2.2.2.2.2.1, fun h => by dsimp only [st2, st1] at h; have := hst.w1; omega⟩
        by_cases hj : j = sRegM
        · subst hj; simpa [st2] using hmLt
        · simp [st2, st1, Function.update_of_ne hj, hinv.2.2.1 j]
      have hpost2 : ScanDataInv M st2 ∧
          (M + 1 - st2.dataHead + (if st2.regs sRegFlag = 0 then 0 else 1) <
           M + 1 - st.dataHead + (if st.regs sRegFlag = 0 then 0 else 1)) := by
        have hfM : sRegFlag ≠ sRegM := by decide
        have hwM : sRegW ≠ sRegM := by decide
        have hpM : sRegPow ≠ sRegM := by decide
        refine ⟨⟨hst.w1, hst.memEmpty, hst.wh0,
          by simp [st2, st1, Function.update_of_ne hwM, hst.wEq],
          by simp [st2, st1, Function.update_of_ne hpM, hst.powEq],
          by dsimp [st2, st1]; omega, by dsimp [st2, st1]; omega,
          by simp [st2, st1, hst.mEq]; have := hst.dh1; omega,
          by simpa [st2, st1] using hmLt, hst.powM, ?_⟩, ?_⟩
        · simp only [st2, st1, Function.update_of_ne hfM]
          exact fun h => absurd h hfnz
        · simp only [st2, st1, Function.update_of_ne hfM, hfnz, ↓reduceIte]; omega
      have hct := hcont st2 rfl hinv2 hpost2
      have c1 := haltsWith_step (st := st1) (ins := .inc sRegM (off + 2) (off + 7)) hi1
        ⟨hst.w1, by omega, by omega⟩ hstep1 ⟨hinv2.1, hinv2.2.1⟩ hct
      have c0 := haltsWith_step (ins := .dataStep (off + 1) (off + 1) (off + 6)) (hpc ▸ hi0)
        hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
  · have hdhEq : st.dataHead = M + 1 := by have := hst.dhLe; omega
    have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 6 } := by
      simp [stepWordInstr, hpc, hi0, hst.w1, Nat.ne_of_gt hst.dh1, hdhLe]
    let st6 : WordState 16 := { st with pc := off + 6 }
    have hstep6 : stepWordInstr prog dataBits M witBits wLen st6 =
        Sum.inr { st6 with pc := off + 7, regs := Function.update st.regs sRegFlag 0 } := by
      simp [stepWordInstr, st6, hi6, hst.w1]
    let st7 : WordState 16 :=
      { st6 with pc := off + 7, regs := Function.update st.regs sRegFlag 0 }
    have hinv7 : WordStateInv M wLen maxW maxMem st7 := by
      refine ⟨hinv.1, hinv.2.1, fun j => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, fun h => by dsimp only [st7, st6] at h; have := hst.w1; omega⟩
      by_cases hj : j = sRegFlag
      · subst hj; simp [st7]
      · simp [st7, st6, Function.update_of_ne hj, hinv.2.2.1 j]
    have hpost7 : ScanDataInv M st7 ∧
        (M + 1 - st7.dataHead + (if st7.regs sRegFlag = 0 then 0 else 1) <
         M + 1 - st.dataHead + (if st.regs sRegFlag = 0 then 0 else 1)) := by
      have hwF : sRegW ≠ sRegFlag := by decide
      have hpF : sRegPow ≠ sRegFlag := by decide
      have hmF : sRegM ≠ sRegFlag := by decide
      refine ⟨⟨hst.w1, hst.memEmpty, hst.wh0,
        by simp [st7, st6, Function.update_of_ne hwF, hst.wEq],
        by simp [st7, st6, Function.update_of_ne hpF, hst.powEq],
        hst.dh1, hst.dhLe, by simp [st7, st6, Function.update_of_ne hmF, hst.mEq],
        by simpa [st7, st6, Function.update_of_ne hmF] using hst.mLt,
        hst.powM, by simp [st7, st6, hdhEq]⟩, ?_⟩
      simp [st7, st6, hdhEq, hfnz]
    have hct := hcont st7 rfl hinv7 hpost7
    have c6 := haltsWith_step (st := st6) (ins := .zero sRegFlag (off + 7)) hi6
      ⟨hst.w1, by omega⟩ hstep6 ⟨hinv7.1, hinv7.2.1⟩ hct
    have c0 := haltsWith_step (ins := .dataStep (off + 1) (off + 1) (off + 6)) (hpc ▸ hi0)
      ⟨hst.w1, hst.dh1, by omega, by omega, by omega⟩ hstep0 ⟨hinv.1, hinv.2.1⟩ c6
    exact haltsWith_mono (by dsimp only; omega) c0

def scanDataLenProg : List (WordInstr 16) :=
  seqProg
    (seqProg [.initTape 1]
      (seqProg [.dataReset 1]
        (seqProg [.inc sRegW 1 1] (seqProg [.inc sRegPow 1 1] [.inc sRegFlag 1 1]))))
    (whileRegNzProg [] sRegFlag scanDataStepProg)

theorem blockOk_scanDataLen {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxW : targetW M ≤ maxW) :
    BlockOk scanDataLenProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = 0 ∧ st.mem = [] ∧ st.witHead = 0)
      (fun _ st' => 1 ≤ st'.width ∧ st'.mem = [] ∧ st'.witHead = 0 ∧
        st'.regs sRegW = st'.width ∧ st'.regs sRegM = M ∧ M < 2 ^ st'.width ∧
        (1 < st'.width → 2 ^ (st'.width - 1) ≤ M))
      (fun _ => 5 + (M + 2) * 8) := by
  have h1leMax : 1 ≤ maxW := le_trans (le_trans (by decide) (targetW_ge_3900 M)) hmaxW
  have hinit0 : BlockOk (seqProg [.initTape 1] (seqProg [.dataReset 1]
      (seqProg [.inc sRegW 1 1] (seqProg [.inc sRegPow 1 1] [.inc sRegFlag 1 1]))))
      dataBits M witBits wLen maxW maxMem
      (fun st => st.width = 0 ∧ st.mem = [] ∧ st.witHead = 0)
      (fun _ s' => ScanDataInv M s') (fun _ => 5) := by
    have hrest : BlockOk (seqProg [.dataReset 1]
        (seqProg [.inc sRegW 1 1] (seqProg [.inc sRegPow 1 1] [.inc sRegFlag 1 1])))
        dataBits M witBits wLen maxW maxMem
        (fun s => s.width = 1 ∧ s.mem = [] ∧ s.witHead = 0 ∧ s.regs = fun _ => 0)
        (fun _ s' => ScanDataInv M s') (fun _ => 4) := by
      have hincW : BlockOk ([.inc sRegW 1 1] : List (WordInstr 16)) dataBits M witBits wLen
          maxW maxMem
          (fun s => 1 ≤ s.width ∧ s.regs sRegW = 0 ∧ s.regs sRegPow = 0 ∧ s.regs sRegFlag = 0)
          (fun s s' => s' = { s with pc := s'.pc, regs := Function.update s.regs sRegW 1 })
          (fun _ => 1) :=
        blockOk_mono
          (fun s (h : 1 ≤ s.width ∧ s.regs sRegW = 0 ∧ s.regs sRegPow = 0 ∧
            s.regs sRegFlag = 0) => ⟨h.1, by
              have h2p : 1 < 2 ^ s.width :=
                lt_of_le_of_lt h.1 (Nat.lt_pow_self (by decide : 1 < 2))
              omega⟩)
          (fun s s' h hs' => by rw [hs', h.2.1]) (fun _ _ => le_refl _) (blockOk_inc sRegW)
      have hincPow : BlockOk ([.inc sRegPow 1 1] : List (WordInstr 16)) dataBits M witBits wLen
          maxW maxMem (fun s => 1 ≤ s.width ∧ s.regs sRegPow = 0 ∧ s.regs sRegFlag = 0)
          (fun s s' => s' = { s with pc := s'.pc, regs := Function.update s.regs sRegPow 1 })
          (fun _ => 1) :=
        blockOk_mono
          (fun s (h : 1 ≤ s.width ∧ s.regs sRegPow = 0 ∧ s.regs sRegFlag = 0) => ⟨h.1, by
            have h2p : 1 < 2 ^ s.width :=
              lt_of_le_of_lt h.1 (Nat.lt_pow_self (by decide : 1 < 2))
            omega⟩)
          (fun s s' h hs' => by rw [hs', h.2.1]) (fun _ _ => le_refl _) (blockOk_inc sRegPow)
      have hincFlag : BlockOk ([.inc sRegFlag 1 1] : List (WordInstr 16)) dataBits M witBits wLen
          maxW maxMem (fun s => 1 ≤ s.width ∧ s.regs sRegFlag = 0)
          (fun s s' => s' = { s with pc := s'.pc, regs := Function.update s.regs sRegFlag 1 })
          (fun _ => 1) :=
        blockOk_mono
          (fun s (h : 1 ≤ s.width ∧ s.regs sRegFlag = 0) => ⟨h.1, by
            have h2p : 1 < 2 ^ s.width :=
              lt_of_le_of_lt h.1 (Nat.lt_pow_self (by decide : 1 < 2))
            omega⟩)
          (fun s s' h hs' => by rw [hs', h.2]) (fun _ _ => le_refl _) (blockOk_inc sRegFlag)
      have hincs2 : BlockOk (seqProg [.inc sRegPow 1 1] [.inc sRegFlag 1 1])
          dataBits M witBits wLen maxW maxMem
          (fun s => 1 ≤ s.width ∧ s.regs sRegPow = 0 ∧ s.regs sRegFlag = 0)
          (fun s s' => s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧
            s'.regs = Function.update (Function.update s.regs sRegPow 1) sRegFlag 1)
          (fun _ => 2) := by
        refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
          (fun _ _ => le_refl _)
          (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
            hincPow hincFlag
            (fun s s1 hp hs1 => by
              rw [hs1]
              have hne : sRegFlag ≠ sRegPow := by decide
              exact ⟨hp.1, by simp [Function.update_of_ne hne, hp.2.2]⟩)
            (fun _ _ => by decide) (fun _ _ _ _ => by decide))
        rw [hs', hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hincs : BlockOk (seqProg [.inc sRegW 1 1]
          (seqProg [.inc sRegPow 1 1] [.inc sRegFlag 1 1]))
          dataBits M witBits wLen maxW maxMem
          (fun s => 1 ≤ s.width ∧ s.regs sRegW = 0 ∧ s.regs sRegPow = 0 ∧
            s.regs sRegFlag = 0)
          (fun s s' => s'.width = s.width ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧
            s'.witHead = s.witHead ∧
            s'.regs = Function.update (Function.update (Function.update s.regs sRegW 1)
              sRegPow 1) sRegFlag 1)
          (fun _ => 3) := by
        refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
          (fun _ _ => le_refl _)
          (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 2) (Bseq := fun _ => 3)
            hincW hincs2
            (fun s s1 hp hs1 => by
              rw [hs1]
              have hne1 : sRegPow ≠ sRegW := by decide
              have hne2 : sRegFlag ≠ sRegW := by decide
              exact ⟨hp.1, by simp [Function.update_of_ne hne1, hp.2.2.1],
                by simp [Function.update_of_ne hne2, hp.2.2.2]⟩)
            (fun _ _ => by decide) (fun _ _ _ _ => by decide))
        rcases hs' with ⟨w2, m2, dh2, wh2, r2⟩
        rw [hs1] at w2 m2 dh2 wh2 r2
        exact ⟨w2, m2, dh2, wh2, r2⟩
      refine blockOk_mono (fun _ h => h)
        (fun s s' ⟨hw1, hmem, hwh, hregs⟩ ⟨s1, hs1, hw2, hmem2, hdh2, hwh2, hregs2⟩ => ?_)
        (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3) (Bseq := fun _ => 4)
          (blockOk_mono (fun _ h => by omega) (fun _ _ _ h => h) (fun _ _ => le_refl _)
            (blockOk_dataReset))
          hincs
          (fun _ s1 ⟨hw1, _, _, hregs⟩ hs1 => by rw [hs1]; simp [hw1, hregs])
          (fun _ _ => by decide) (fun _ _ _ _ => by decide))
      rw [hs1] at hw2 hmem2 hdh2 hwh2 hregs2
      dsimp only at hw2 hmem2 hdh2 hwh2 hregs2
      have hw1' : sRegW ≠ sRegFlag := by decide
      have hw2' : sRegW ≠ sRegPow := by decide
      have hp1' : sRegPow ≠ sRegFlag := by decide
      have hm1 : sRegM ≠ sRegFlag := by decide
      have hm2 : sRegM ≠ sRegPow := by decide
      have hm3 : sRegM ≠ sRegW := by decide
      refine ⟨by omega, by rw [hmem2, hmem], by rw [hwh2, hwh], ?_, ?_, by omega, by omega,
        ?_, ?_, by intro h; omega, ?_⟩
      · simp [hregs2, Function.update_of_ne hw1', Function.update_of_ne hw2', hregs, hw2, hw1]
      · simp [hregs2, Function.update_of_ne hp1', hw2, hw1, hregs]
      · simp [hregs2, Function.update_of_ne hm1, Function.update_of_ne hm2,
          Function.update_of_ne hm3, hregs, hdh2]
      · simp [hregs2, Function.update_of_ne hm1, Function.update_of_ne hm2,
          Function.update_of_ne hm3, hregs, hw2, hw1]
      · simp [hregs2, hdh2]
    exact blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 4) (Bseq := fun _ => 5)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_initTape h1leMax))
        hrest
        (fun s s1 ⟨_, hmem, hwh⟩ hs1 => by rw [hs1]; exact ⟨rfl, hmem, hwh, rfl⟩)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := scanDataStepProg)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := sRegFlag) (Inv := ScanDataInv M)
    (BodyPre := fun s => ScanDataInv M s ∧ s.regs sRegFlag ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => ScanDataInv M s ∧ s.regs sRegFlag = 0)
    (Var := fun s => M + 1 - s.dataHead + (if s.regs sRegFlag = 0 then 0 else 1)) 0 6
    (fun _ h => h.w1) (fun _ _ h hc => by rw [hc]; exact h.w1)
    (fun _ _ h => ⟨h.w1, h.memEmpty, h.wh0, h.wEq, h.powEq, h.dh1, h.dhLe, h.mEq,
      h.mLt, h.powM, h.flagZero⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.w1, h.memEmpty, h.wh0, h.wEq, h.powEq, h.dh1, h.dhLe, h.mEq,
      h.mLt, h.powM, h.flagZero⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.w1, h.memEmpty, h.wh0, h.wEq, h.powEq, h.dh1, h.dhLe, h.mEq,
      h.mLt, h.powM, h.flagZero⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_nop (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
        (maxW := maxW) (maxMem := maxMem)))
    (blockOk_scanDataStep hmaxW)
    (fun _ _ hi hc hz => by
      rw [hc] at hz ⊢
      exact ⟨⟨hi.w1, hi.memEmpty, hi.wh0, hi.wEq, hi.powEq, hi.dh1, hi.dhLe, hi.mEq,
        hi.mLt, hi.powM, hi.flagZero⟩, hz⟩)
    (fun _ _ hi hc hnz => by
      rw [hc] at hnz ⊢
      exact ⟨⟨⟨hi.w1, hi.memEmpty, hi.wh0, hi.wEq, hi.powEq, hi.dh1, hi.dhLe, hi.mEq,
        hi.mLt, hi.powM, hi.flagZero⟩, hnz⟩, le_refl _⟩)
    (fun s ⟨_, hnz⟩ => by simp [hnz])
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, _, hiEnd, hf0⟩ => ?_)
    (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5)
      (B2 := fun s => (M + 1 - s.dataHead + (if s.regs sRegFlag = 0 then 0 else 1) + 1) *
        (0 + 6 + 2))
      (Bseq := fun _ => 5 + (M + 2) * 8)
      hinit0 hwhile (fun _ _ _ h => h) (fun _ _ => by omega)
      (fun _ s1 _ hinv1 => by
        have h1 : M + 1 - s1.dataHead + (if s1.regs sRegFlag = 0 then 0 else 1) + 1 ≤ M + 2 := by
          have := hinv1.dh1
          split_ifs <;> omega
        have := Nat.mul_le_mul_right 8 h1
        omega))
  have hdhM1 : s'.dataHead = M + 1 := hiEnd.flagZero hf0
  have hmM : s'.regs sRegM = M := by have := hiEnd.mEq; omega
  have hMlt : M < 2 ^ s'.width := by rw [← hmM]; exact hiEnd.mLt
  exact ⟨hiEnd.w1, hiEnd.memEmpty, hiEnd.wh0, hiEnd.wEq, hmM, hMlt, hiEnd.powM⟩

def growConstProg : ℕ → List (WordInstr 16)
  | 0 => []
  | n + 1 => seqProg (growConstProg n) (seqProg ([.growWidth 1] : List (WordInstr 16))
      [.inc sRegW 1 1])

theorem blockOk_growConst (n : ℕ) {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk (growConstProg n) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ st.mem = [] ∧ st.regs sRegW = st.width ∧
        st.width + n ≤ maxW)
      (fun st st' => st'.width = st.width + n ∧ st'.mem = [] ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs sRegW = st.width + n ∧
        (∀ r, r ≠ sRegW → st'.regs r = st.regs r))
      (fun _ => 2 * n) := by
  induction n with
  | zero =>
    refine blockOk_mono (fun _ _ => trivial) (fun s s' hpre hs' => ?_) (fun _ _ => by simp)
      blockOk_nop
    rw [hs']; exact ⟨rfl, hpre.2.1, rfl, rfl, hpre.2.2.1, fun _ _ => rfl⟩
  | succ n' ih =>
    have hstep : BlockOk (seqProg ([.growWidth 1] : List (WordInstr 16)) [.inc sRegW 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.mem = [] ∧ s.regs sRegW = s.width ∧ s.width + 1 ≤ maxW)
        (fun s s' => s'.width = s.width + 1 ∧ s'.mem = [] ∧
          s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
          s'.regs sRegW = s.width + 1 ∧
          (∀ r, r ≠ sRegW → s'.regs r = s.regs r))
        (fun _ => 2) := by
      refine blockOk_mono (fun s h => h)
        (fun s s' ⟨_, hmem, hwEq, _⟩ ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
        (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
          (blockOk_mono (fun s h => ⟨h.1, h.2.1, h.2.2.2⟩) (fun _ _ _ h => h)
            (fun _ _ => le_refl _) blockOk_growWidth)
          (blockOk_inc sRegW)
          (fun s s1 ⟨hw1, _, hwEq, _⟩ hs1 => by
            rw [hs1]; dsimp only; refine ⟨by omega, ?_⟩
            have hlt : s.width < 2 ^ s.width := Nat.lt_pow_self (by decide : 1 < 2)
            have hpos : 1 ≤ 2 ^ s.width := Nat.two_pow_pos s.width
            rw [pow_succ', hwEq]; omega)
          (fun _ _ => by simp) (fun _ _ _ _ => by simp))
      rw [hs', hs1]; dsimp only; rw [Function.update_self, hwEq]
      exact ⟨rfl, hmem, rfl, rfl, rfl, fun r hr => Function.update_of_ne hr _ _⟩
    let ih' : BlockOk (growConstProg n') dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.mem = [] ∧ s.regs sRegW = s.width ∧
          s.width + (n' + 1) ≤ maxW)
        (fun s s1 => s1.width = s.width + n' ∧ s1.mem = [] ∧
          s1.dataHead = s.dataHead ∧ s1.witHead = s.witHead ∧
          s1.regs sRegW = s.width + n' ∧
          (∀ r, r ≠ sRegW → s1.regs r = s.regs r) ∧ s1.width + 1 ≤ maxW)
        (fun _ => 2 * n') :=
      blockOk_mono (fun s h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩)
        (fun s s1 hp hs1 => ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1,
          hs1.2.2.2.2.2, by have := hs1.1; have := hp.2.2.2; omega⟩)
        (fun _ _ => le_refl _) ih
    refine blockOk_mono (fun s h => h)
      (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2 * n') (B2 := fun _ => 2) (Bseq := fun _ => 2 * n' + 2)
        ih' hstep
        (fun s s1 _ hs1 => ⟨by have := hs1.1; omega, hs1.2.1,
          by rw [hs1.2.2.2.2.1, hs1.1], hs1.2.2.2.2.2.2⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => le_refl _))
    rcases hs1 with ⟨hw1, _, hdh1, hwh1, hrW1, hpres1, _⟩
    rcases hs' with ⟨hw2, hmem2, hdh2, hwh2, hrW2, hpres2⟩
    refine ⟨by omega, hmem2, hdh2.trans hdh1, hwh2.trans hwh1, by omega,
      fun r hr => (hpres2 r hr).trans (hpres1 r hr)⟩

def checkMGe4Prog : List (WordInstr 16) :=
  seqProg (loadConstProg sRegT1 4)
    (seqProg (cmpLtToRegProg sRegT2 sRegM sRegT1) (notBoolProg sRegOk sRegT2))

theorem blockOk_checkMGe4 {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk checkMGe4Prog dataBits M witBits wLen maxW maxMem
      (fun st => 3 ≤ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs sRegOk = (if 4 ≤ st.regs sRegM then 1 else 0) ∧
        (∀ r, r ≠ sRegT1 → r ≠ sRegT2 → r ≠ sRegOk → st'.regs r = st.regs r))
      (fun _ => 20) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  have h4lt : 4 < 2 ^ st.width := by
    have : 2 ^ 3 ≤ 2 ^ st.width := Nat.pow_le_pow_right (by decide) hpre; omega
  have h1 := blockOk_mono (fun s (h : 3 ≤ s.width ∧ 4 < 2 ^ s.width) =>
      ⟨le_trans (by decide : 1 ≤ 3) h.1, h.2⟩)
    (fun _ _ _ h => h) (fun _ _ => le_refl _)
    (blockOk_loadConst sRegT1 4 (dataBits := dataBits) (M := M) (witBits := witBits)
      (wLen := wLen) (maxW := maxW) (maxMem := maxMem))
  have h23 : BlockOk (seqProg (cmpLtToRegProg sRegT2 sRegM sRegT1) (notBoolProg sRegOk sRegT2))
      dataBits M witBits wLen maxW maxMem (fun s => 1 ≤ s.width)
      (fun s s' => ∃ s1 : WordState 16,
        s1 = { s with
          pc := s1.pc
          regs := Function.update s.regs sRegT2 (if s.regs sRegM < s.regs sRegT1 then 1 else 0) } ∧
        s' = { s1 with
          pc := s'.pc
          regs := Function.update s1.regs sRegOk (if s1.regs sRegT2 = 0 then 1 else 0) })
      (fun _ => 6) :=
    blockOk_seq (B1 := fun _ => 3) (B2 := fun _ => 3) (Bseq := fun _ => 6)
      (blockOk_cmpLtToReg sRegT2 sRegM sRegT1) (blockOk_notBool sRegOk sRegT2)
      (fun _ s1 hp h1 => by rw [h1]; exact hp) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  have hseq := blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 5 + 1) (B2 := fun _ => 6)
    (Bseq := fun _ => 20) h1 h23 (fun _ s1 hp hs1 => by rw [hs1]; dsimp only; omega)
    (fun _ _ => by
      have hclog5 : Nat.clog 2 5 = 3 := by decide
      omega)
    (fun _ _ _ _ => by
      have hclog5 : Nat.clog 2 5 = 3 := by decide
      omega)
  refine hseq prog off st b remFuel hrel hlen hpc hinv ⟨hpre, h4lt⟩
    (fun st' hpc' hinv' ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
  have hm1 : sRegM ≠ sRegT1 := by decide
  refine hcont st' hpc' hinv' ⟨by rw [hs', hs2, hs1], by rw [hs', hs2, hs1],
    by rw [hs', hs2, hs1], by rw [hs', hs2, hs1], ?_, fun r h1 h2 h3 => ?_⟩
  · rw [hs', hs2, hs1]; dsimp only
    simp only [Function.update_self, Function.update_of_ne hm1]
    by_cases h4 : 4 ≤ st.regs sRegM <;> simp [h4]
  · rw [hs', hs2, hs1]; dsimp only
    simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

def computeTargetWProg : List (WordInstr 16) :=
  seqProg
    (seqProg
      (seqProg (loadConstProg sRegT1 2) [.add sRegT1 sRegM sRegT1 1])
      (seqProg (clog2Prog sRegT2 sRegT1 sRegT3)
        (seqProg (loadConstProg sRegT3 2) [.add sRegT2 sRegT2 sRegT3 1])))
    (seqProg (loadConstProg sRegT3 1300)
      (mulProg sRegT1 sRegT2 sRegT3 sRegT4 sRegT5 sRegBound sRegPow))

theorem blockOk_computeTargetW {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk computeTargetWProg dataBits M witBits wLen maxW maxMem
      (fun st => 21 ≤ st.width ∧ st.regs sRegM + 2 < 2 ^ st.width ∧
        targetW (st.regs sRegM) < 2 ^ st.width)
      (fun st st' => st'.width = st.width ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs sRegT1 = targetW (st.regs sRegM) ∧
        st'.regs sRegM = st.regs sRegM ∧ st'.regs sRegW = st.regs sRegW ∧
        st'.regs sRegOk = st.regs sRegOk)
      (fun st => 60 + (st.width + 1) * 16) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let M0 := st.regs sRegM
  have hW1 : 1 ≤ st.width := by omega
  have h21_pow : 1302 < 2 ^ st.width := by
    have : 2 ^ 21 ≤ 2 ^ st.width := Nat.pow_le_pow_right (by decide) hpre.1; omega
  have hclog_lt : Nat.clog 2 (M0 + 2) + 2 < 2 ^ st.width := by
    have : Nat.clog 2 (M0 + 2) ≤ st.width :=
      Nat.clog_le_of_le_pow (le_of_lt hpre.2.1)
    have : st.width < 2 ^ st.width := Nat.lt_pow_self (by decide : 1 < 2)
    have : st.width + 2 < 2 ^ st.width := by
      have : 2 ^ 21 ≤ 2 ^ st.width := Nat.pow_le_pow_right (by decide) hpre.1
      have hbig : st.width + 2 ≤ 2 * st.width := by omega
      have : 2 * st.width < 2 ^ st.width := by
        have aux : ∀ w, 21 ≤ w → 2 * w < 2 ^ w := by
          intro w hw
          induction w with
          | zero => omega
          | succ w' ih =>
            by_cases hw' : 21 ≤ w'
            · rw [pow_succ']; have := ih hw'; omega
            · have : w' = 20 := by omega
              subst this; decide
        exact aux st.width hpre.1
      omega
    omega
  let s1Pre : WordState 16 → Prop := fun s =>
    s.width = st.width ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs sRegT1 = M0 + 2 ∧ s.regs sRegM = M0 ∧ s.regs sRegW = st.regs sRegW ∧
    s.regs sRegOk = st.regs sRegOk
  have hp1 : BlockOk (seqProg (loadConstProg sRegT1 2) [.add sRegT1 sRegM sRegT1 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st) (fun _ s' => s1Pre s')
      (fun _ => 8) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 3 + 1) (B2 := fun _ => 1)
        (Bseq := fun _ => 8)
        (blockOk_mono (fun s hs => by subst hs; exact ⟨hW1, by omega⟩) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) (blockOk_loadConst sRegT1 2))
        (blockOk_add sRegT1 sRegM sRegT1)
        (fun s s1 hp hs1 => by
          subst hp; rw [hs1]
          have hne : sRegM ≠ sRegT1 := by decide
          refine ⟨hW1, by
            dsimp only; rw [Function.update_self, Function.update_of_ne hne]
            exact hpre.2.1⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs with rfl; rw [hs', hs1]
    have h1 : sRegM ≠ sRegT1 := by decide
    have h2 : sRegW ≠ sRegT1 := by decide
    have h3 : sRegOk ≠ sRegT1 := by decide
    refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [Function.update_of_ne h1, M0],
      by simp [Function.update_of_ne h2], by simp [Function.update_of_ne h3]⟩
    simp [Function.update_of_ne h1, M0]
  have hp2 : BlockOk (seqProg (clog2Prog sRegT2 sRegT1 sRegT3)
      (seqProg (loadConstProg sRegT3 2) [.add sRegT2 sRegT2 sRegT3 1]))
      dataBits M witBits wLen maxW maxMem s1Pre
      (fun _ s' => s'.width = st.width ∧ s'.mem = st.mem ∧ s'.dataHead = st.dataHead ∧
        s'.witHead = st.witHead ∧ s'.regs sRegT2 = Nat.clog 2 (M0 + 2) + 2 ∧
        s'.regs sRegM = M0 ∧ s'.regs sRegW = st.regs sRegW ∧ s'.regs sRegOk = st.regs sRegOk)
      (fun _ => 25 + (st.width + 1) * 4) := by
    have hclog := blockOk_clog2 sRegT2 sRegT1 sRegT3 (by decide) (by decide) (by decide)
      (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
      (maxW := maxW) (maxMem := maxMem)
    have hadd2 : BlockOk (seqProg (loadConstProg sRegT3 2) [.add sRegT2 sRegT2 sRegT3 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => s.width = st.width ∧ s.regs sRegT2 = Nat.clog 2 (M0 + 2))
        (fun s s' => ∃ s1 : WordState 16,
          s1 = { s with pc := s1.pc, regs := Function.update s.regs sRegT3 2 } ∧
          s' = { s1 with
            pc := s'.pc
            regs := Function.update s1.regs sRegT2 (s1.regs sRegT2 + s1.regs sRegT3) })
        (fun _ => 8) :=
      blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 3 + 1) (B2 := fun _ => 1)
        (Bseq := fun _ => 8)
        (blockOk_mono (fun s h => ⟨by rw [h.1]; exact hW1, by rw [h.1]; omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_loadConst sRegT3 2))
        (blockOk_add sRegT2 sRegT2 sRegT3)
        (fun s s1 h hs1 => by
          rw [hs1]
          have hne : sRegT2 ≠ sRegT3 := by decide
          refine ⟨by rw [h.1]; exact hW1, by
            simp only [Function.update_self, Function.update_of_ne hne]
            rw [h.1, h.2]; exact hclog_lt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine blockOk_mono (fun _ h => h)
      (fun s s' hp ⟨s1, hs1, s2, hs2, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun s => 16 + (s.width + 1) * 4) (B2 := fun _ => 8)
        (Bseq := fun _ => 25 + (st.width + 1) * 4)
        (blockOk_mono (fun _ h => by rw [h.1]; exact hW1) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) hclog)
        hadd2
        (fun s s1 hp hs1 => ⟨hs1.1.trans hp.1, hs1.2.2.2.2.1.trans (by rw [hp.2.2.2.2.1])⟩)
        (fun s hp => by rw [hp.1]; omega)
        (fun s s1 hp hs1 => by rw [hp.1]; omega))
    rcases hp with ⟨hweq, hmem, hdh, hwh, ht1, hm, hw, hok⟩
    rcases hs1 with ⟨w1, m1, dh1, wh1, t2eq, pres1⟩
    rw [hs', hs2]
    have hm2 : sRegM ≠ sRegT2 := by decide
    have hm3 : sRegM ≠ sRegT3 := by decide
    have hw2 : sRegW ≠ sRegT2 := by decide
    have hw3 : sRegW ≠ sRegT3 := by decide
    have hok2 : sRegOk ≠ sRegT2 := by decide
    have hok3 : sRegOk ≠ sRegT3 := by decide
    have ht23 : sRegT2 ≠ sRegT3 := by decide
    refine ⟨w1.trans hweq, m1.trans hmem, dh1.trans hdh, wh1.trans hwh, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne ht23, t2eq, ht1]
    · simp [Function.update_of_ne hm2, Function.update_of_ne hm3,
        pres1 sRegM (by decide) (by decide), hm]
    · simp [Function.update_of_ne hw2, Function.update_of_ne hw3,
        pres1 sRegW (by decide) (by decide), hw]
    · simp [Function.update_of_ne hok2, Function.update_of_ne hok3,
        pres1 sRegOk (by decide) (by decide), hok]
  have hp3 : BlockOk (seqProg (loadConstProg sRegT3 1300)
      (mulProg sRegT1 sRegT2 sRegT3 sRegT4 sRegT5 sRegBound sRegPow))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = st.width ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧
        s.witHead = st.witHead ∧ s.regs sRegT2 = Nat.clog 2 (M0 + 2) + 2 ∧
        s.regs sRegM = M0 ∧ s.regs sRegW = st.regs sRegW ∧ s.regs sRegOk = st.regs sRegOk)
      (fun _ s' => s'.width = st.width ∧ s'.mem = st.mem ∧ s'.dataHead = st.dataHead ∧
        s'.witHead = st.witHead ∧ s'.regs sRegT1 = targetW M0 ∧
        s'.regs sRegM = M0 ∧ s'.regs sRegW = st.regs sRegW ∧ s'.regs sRegOk = st.regs sRegOk)
      (fun _ => 45 + (st.width + 1) * 11) := by
    have hmul := blockOk_mul sRegT1 sRegT2 sRegT3 sRegT4 sRegT5 sRegBound sRegPow
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
      (maxW := maxW) (maxMem := maxMem)
    refine blockOk_mono (fun _ h => h)
      (fun s s' hp ⟨s1, hs1, w2, m2, dh2, wh2, d2, pres2⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 1301 + 1)
        (B2 := fun s => 6 + (s.width + 1) * 11) (Bseq := fun _ => 45 + (st.width + 1) * 11)
        (blockOk_mono (fun s h => ⟨by rw [h.1]; exact hW1, by rw [h.1]; omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_loadConst sRegT3 1300))
        hmul
        (fun _ s1 hp hs1 => by rw [hs1, hp.1]; exact hW1)
        (fun _ _ => by
          have : Nat.clog 2 1301 = 11 := by decide
          omega)
        (fun _ s1 hp hs1 => by
          have : Nat.clog 2 1301 = 11 := by decide
          rw [hs1, hp.1]; omega))
    rcases hp with ⟨hweq, hmem, hdh, hwh, ht2, hm, hw, hok⟩
    rw [hs1] at w2 m2 dh2 wh2 d2 pres2
    have hm3 : sRegM ≠ sRegT3 := by decide
    have hw3 : sRegW ≠ sRegT3 := by decide
    have hok3 : sRegOk ≠ sRegT3 := by decide
    have ht23 : sRegT2 ≠ sRegT3 := by decide
    refine ⟨w2.trans hweq, m2.trans hmem, dh2.trans hdh, wh2.trans hwh, ?_, ?_, ?_, ?_⟩
    · rw [d2]; dsimp only
      rw [Function.update_self, Function.update_of_ne ht23, ht2, hweq, Nat.mul_comm,
        wordMask]
      have hlt : 1300 * (Nat.clog 2 (M0 + 2) + 2) < 2 ^ st.width := by
        simpa [targetW, M0] using hpre.2.2
      rw [Nat.mod_eq_of_lt hlt]
      rfl
    · simp [Function.update_of_ne hm3, pres2 sRegM (by decide) (by decide) (by decide)
        (by decide) (by decide), hm]
    · simp [Function.update_of_ne hw3, pres2 sRegW (by decide) (by decide) (by decide)
        (by decide) (by decide), hw]
    · simp [Function.update_of_ne hok3, pres2 sRegOk (by decide) (by decide) (by decide)
        (by decide) (by decide), hok]
  have h12 := blockOk_seq (B1 := fun _ => 8) (B2 := fun _ => 25 + (st.width + 1) * 4)
    (Bseq := fun _ => 34 + (st.width + 1) * 4) hp1 hp2 (fun _ _ _ h => h)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  have h123 := blockOk_seq (B1 := fun _ => 34 + (st.width + 1) * 4)
    (B2 := fun _ => 45 + (st.width + 1) * 11) (Bseq := fun _ => 60 + (st.width + 1) * 16)
    h12 hp3 (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  unfold computeTargetWProg at hrel hlen
  exact h123 prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, h⟩ => hcont st' hpc' hinv' h)

def growToTargetWProg : List (WordInstr 16) :=
  seqProg computeTargetWProg
    (whileRegNzProg (cmpLtToRegProg sRegT2 sRegW sRegT1) sRegT2
      (seqProg [.growWidth 1] [.inc sRegW 1 1]))

private structure GrowTargetInv (M0 : ℕ) (dh0 wh0 ok0 : ℕ) (s : WordState 16) : Prop where
  w21 : 21 ≤ s.width
  wLe : s.width ≤ targetW M0
  memEmpty : s.mem = []
  dhEq : s.dataHead = dh0
  whEq : s.witHead = wh0
  mEq : s.regs sRegM = M0
  wEq : s.regs sRegW = s.width
  t1Eq : s.regs sRegT1 = targetW M0
  okEq : s.regs sRegOk = ok0

theorem blockOk_growToTargetW {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxW : targetW M ≤ maxW) :
    BlockOk growToTargetWProg dataBits M witBits wLen maxW maxMem
      (fun st => 21 ≤ st.width ∧ st.mem = [] ∧ st.regs sRegW = st.width ∧
        st.width ≤ targetW (st.regs sRegM) ∧ st.regs sRegM = M ∧
        st.regs sRegM + 2 < 2 ^ st.width ∧ targetW (st.regs sRegM) < 2 ^ st.width)
      (fun st st' => st'.width = targetW M ∧ st'.mem = [] ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs sRegW = targetW M ∧ st'.regs sRegM = M ∧
        st'.regs sRegOk = st.regs sRegOk)
      (fun st => 90 + (st.width + 1) * 16 + (targetW M + 1) * 7) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let Inv := GrowTargetInv M st.dataHead st.witHead (st.regs sRegOk)
  have hcond : BlockOk (cmpLtToRegProg sRegT2 sRegW sRegT1) dataBits M witBits wLen maxW maxMem
      Inv (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs sRegT2
          (if s.regs sRegW < s.regs sRegT1 then 1 else 0) }) (fun _ => 3) :=
    blockOk_mono (fun _ h => by have := h.w21; omega) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_cmpLtToReg sRegT2 sRegW sRegT1)
  have hbody : BlockOk (seqProg ([.growWidth 1] : List (WordInstr 16)) [.inc sRegW 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.width < targetW M)
      (fun sc s' => Inv s' ∧ targetW M - s'.width < targetW M - sc.width)
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hi, hlt⟩ ⟨s1, hs1, hs'⟩ => ?_) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun s ⟨hi, hlt⟩ =>
            ⟨by have := hi.w21; omega, hi.memEmpty, by have := hmaxW; omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_growWidth)
        (blockOk_inc sRegW)
        (fun s s1 ⟨hi, _⟩ hs1 => by
          rw [hs1]; refine ⟨by dsimp only; have := hi.w21; omega, ?_⟩
          have h1 : s.width < 2 ^ s.width := Nat.lt_pow_self (by decide : 1 < 2)
          have h2 : 1 ≤ 2 ^ s.width := Nat.two_pow_pos s.width
          rw [pow_succ', hi.wEq]; omega)
        (fun _ _ => by simp) (fun _ _ _ _ => by simp))
    have hw' : s'.width = s.width + 1 := by rw [hs', hs1]
    have hw21' : 21 ≤ s'.width := by rw [hw']; have := hi.w21; omega
    have hwLe' : s'.width ≤ targetW M := by rw [hw']; omega
    have hvar' : targetW M - s'.width < targetW M - s.width := by rw [hw']; omega
    have hmem' : s'.mem = [] := by rw [hs', hs1]; exact hi.memEmpty
    have hdh' : s'.dataHead = st.dataHead := by rw [hs', hs1]; exact hi.dhEq
    have hwh' : s'.witHead = st.witHead := by rw [hs', hs1]; exact hi.whEq
    rw [hs', hs1] at hvar' hw21' hwLe' hmem' hdh' hwh' ⊢
    have hmw : sRegM ≠ sRegW := by decide
    have ht1w : sRegT1 ≠ sRegW := by decide
    have hokw : sRegOk ≠ sRegW := by decide
    refine ⟨⟨hw21', hwLe', hmem', hdh', hwh',
      by simp [Function.update_of_ne hmw, hi.mEq], by simp [hi.wEq],
      by simp [Function.update_of_ne ht1w, hi.t1Eq],
      by simp [Function.update_of_ne hokw, hi.okEq]⟩, hvar'⟩
  have hwhile := blockOk_whileRegNz (condBlk := cmpLtToRegProg sRegT2 sRegW sRegT1)
    (bodyBlk := seqProg ([.growWidth 1] : List (WordInstr 16)) [.inc sRegW 1 1])
    (rCond := sRegT2) (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.width < targetW M)
    (CondPost := fun s s' => s' = { s with
      pc := s'.pc
      regs := Function.update s.regs sRegT2 (if s.regs sRegW < s.regs sRegT1 then 1 else 0) })
    (Post := fun s => Inv s ∧ s.width = targetW M)
    (Var := fun s => targetW M - s.width) 3 2
    (fun _ h => by have := h.w21; omega)
    (fun _ _ hi hc => by rw [hc]; dsimp only; have := hi.w21; omega)
    (fun _ _ h => ⟨h.w21, h.wLe, h.memEmpty, h.dhEq, h.whEq, h.mEq, h.wEq, h.t1Eq, h.okEq⟩)
    (fun _ _ ⟨h, hlt⟩ =>
      ⟨⟨h.w21, h.wLe, h.memEmpty, h.dhEq, h.whEq, h.mEq, h.wEq, h.t1Eq, h.okEq⟩, hlt⟩)
    (fun _ _ ⟨h, heq⟩ =>
      ⟨⟨h.w21, h.wLe, h.memEmpty, h.dhEq, h.whEq, h.mEq, h.wEq, h.t1Eq, h.okEq⟩, heq⟩)
    (fun _ _ => rfl)
    (fun _ _ => le_refl _)
    hcond hbody
    (fun s s1 hi hc hz => by
      rw [hc] at hz ⊢
      simp only [Function.update_self, hi.wEq, hi.t1Eq] at hz ⊢
      have hge : targetW M ≤ s.width := by
        by_contra hlt; simp [hlt] at hz
      have hmw : sRegM ≠ sRegT2 := by decide
      have hww : sRegW ≠ sRegT2 := by decide
      have ht1 : sRegT1 ≠ sRegT2 := by decide
      have hok : sRegOk ≠ sRegT2 := by decide
      refine ⟨⟨hi.w21, hi.wLe, hi.memEmpty, hi.dhEq, hi.whEq,
        by simp [Function.update_of_ne hmw, hi.mEq], by simp [Function.update_of_ne hww, hi.wEq],
        by simp [Function.update_of_ne ht1, hi.t1Eq],
        by simp [Function.update_of_ne hok, hi.okEq]⟩, by have := hi.wLe; omega⟩)
    (fun s s1 hi hc hnz => by
      rw [hc] at hnz ⊢
      simp only [Function.update_self, hi.wEq, hi.t1Eq] at hnz ⊢
      have hlt : s.width < targetW M := by
        by_contra hnlt; simp [hnlt] at hnz
      have hmw : sRegM ≠ sRegT2 := by decide
      have hww : sRegW ≠ sRegT2 := by decide
      have ht1 : sRegT1 ≠ sRegT2 := by decide
      have hok : sRegOk ≠ sRegT2 := by decide
      exact ⟨⟨⟨hi.w21, hi.wLe, hi.memEmpty, hi.dhEq, hi.whEq,
        by simp [Function.update_of_ne hmw, hi.mEq], by simp [Function.update_of_ne hww, hi.wEq],
        by simp [Function.update_of_ne ht1, hi.t1Eq],
        by simp [Function.update_of_ne hok, hi.okEq]⟩, hlt⟩, by omega⟩)
    (fun s ⟨hi, hlt⟩ => by omega)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hseq := blockOk_seq (B1 := fun st => 60 + (st.width + 1) * 16)
    (B2 := fun s => (targetW M - s.width + 1) * (3 + 2 + 2))
    (Bseq := fun st => 90 + (st.width + 1) * 16 + (targetW M + 1) * 7)
    (blockOk_mono (fun s (hs : s = st) => by
        subst hs; exact ⟨hpre.1, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2⟩)
      (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_computeTargetW)
    hwhile
    (fun s s1 hs ⟨w1, mem1, dh1, wh1, t1eq, meq, weq, okeq⟩ => by
      subst hs
      have hM : s.regs sRegM = M := hpre.2.2.2.2.1
      exact ⟨by rw [w1]; exact hpre.1, by rw [w1, ← hM]; exact hpre.2.2.2.1,
        by rw [mem1]; exact hpre.2.1, dh1, wh1, by rw [meq, hM],
        by rw [weq, w1, hpre.2.2.1], by rw [t1eq, hM], okeq⟩)
    (fun _ _ => by omega)
    (fun _ s1 _ _ => by
      have := Nat.mul_le_mul_right 7 (by omega : targetW M - s1.width + 1 ≤ targetW M + 1)
      omega)
  refine hseq prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hiEnd, hwEnd⟩ => ?_)
  exact hcont st' hpc' hinv' ⟨hwEnd, hiEnd.memEmpty, hiEnd.dhEq, hiEnd.whEq,
    by rw [hiEnd.wEq, hwEnd], hiEnd.mEq, hiEnd.okEq⟩

def sRegA : Fin 16 := 13
def sRegB : Fin 16 := 14

private theorem list_ofFn_snoc {α : Type*} (n : ℕ) (f : ℕ → α) :
    List.ofFn (fun j : Fin (n + 1) => f j.1) =
      List.ofFn (fun j : Fin n => f j.1) ++ [f n] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hlt
  · rfl
  · have : i = n := by simp at hi1; omega
    subst this; simp

private theorem list_set_append_singleton {α : Type*} (l : List α) (a b : α) :
    (l ++ [a]).set l.length b = l ++ [b] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.length_append, List.length_singleton] at hi1 hi2
  simp only [List.getElem_set, List.getElem_append]
  split_ifs with heq hlt1 hlt2 <;> simp_all <;> omega

def dataStepBitProg (dst : Fin 16) : List (WordInstr 16) :=
  [ .dataStep 1 2 1
  , .zero dst 4
  , .zero dst 3
  , .inc dst 4 4
  ]

@[simp]
theorem dataStepBitProg_length (dst : Fin 16) : (dataStepBitProg dst).length = 4 := rfl

private theorem blockOk_dataStepBit (dst : Fin 16) {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (dataStepBitProg dst) dataBits M witBits wLen maxW maxMem
      (fun st => 1 ≤ st.width ∧ 1 ≤ st.dataHead ∧ st.dataHead ≤ M)
      (fun st st' => st' = { st with
        pc := st'.pc
        dataHead := st.dataHead + 1
        regs := Function.update st.regs dst (if dataBits (st.dataHead - 1) then 1 else 0) })
      (fun _ => 3) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hw1, hdh1, hdhM⟩ hcont
  simp only [dataStepBitProg_length] at hlen
  have hi0 := relocatesTo_at (ins := .dataStep 1 2 1) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .zero dst 4) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .zero dst 3) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .inc dst 4 4) hrel (i := 3) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3
  rw [Nat.add_zero] at hi0
  have hsafe0 : WordStepSafe prog.length maxW maxMem st
      (.dataStep (off + 1) (off + 2) (off + 1)) :=
    ⟨hw1, hdh1, by omega, by omega, by omega⟩
  have h1lt2p : 1 < 2 ^ st.width :=
    lt_of_le_of_lt hw1 (Nat.lt_pow_self (by decide : 1 < 2))
  by_cases hbit : dataBits (st.dataHead - 1) = true
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 2, dataHead := st.dataHead + 1 } := by
      simp [stepWordInstr, hpc, hi0, hw1, Nat.ne_of_gt hdh1, hdhM, hbit]
    let st1 : WordState 16 := { st with pc := off + 2, dataHead := st.dataHead + 1 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by dsimp only [st1]; omega,
        hinv.2.2.2.2.2.1, fun h => by dsimp only [st1] at h; omega⟩
    have hstep2 : stepWordInstr prog dataBits M witBits wLen st1 =
        Sum.inr { st1 with pc := off + 3, regs := Function.update st1.regs dst 0 } := by
      simp [stepWordInstr, st1, hi2, hw1]
    let st2 : WordState 16 :=
      { st1 with pc := off + 3, regs := Function.update st1.regs dst 0 }
    have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
      refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
        hinv1.2.2.2.2.2.1, fun h => by dsimp only [st2, st1] at h; omega⟩
      by_cases hj : j = dst
      · subst hj; simp [st2]
      · simp [st2, st1, Function.update_of_ne hj, hinv.2.2.1 j]
    have h1ne : (1 : ℕ) ≠ 2 ^ st.width := by omega
    have hstep3 : stepWordInstr prog dataBits M witBits wLen st2 =
        Sum.inr { st2 with pc := off + 4, regs := Function.update st2.regs dst 1 } := by
      simp [stepWordInstr, st2, st1, hi3, hw1, h1ne, wordMask, Nat.mod_eq_of_lt h1lt2p]
    let st3 : WordState 16 :=
      { st2 with pc := off + 4, regs := Function.update st2.regs dst 1 }
    have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
      refine ⟨hinv2.1, hinv2.2.1, fun j => ?_, hinv2.2.2.2.1, hinv2.2.2.2.2.1,
        hinv2.2.2.2.2.2.1, fun h => by dsimp only [st3, st2, st1] at h; omega⟩
      by_cases hj : j = dst
      · subst hj; simpa [st3, st2, st1] using h1lt2p
      · simp [st3, Function.update_of_ne hj, hinv2.2.2.1 j]
    have hpost : st3 = { st with
        pc := st3.pc
        dataHead := st.dataHead + 1
        regs := Function.update st.regs dst (if dataBits (st.dataHead - 1) then 1 else 0) } := by
      simp [st3, st2, st1, hbit, Function.update_idem]
    have hct := hcont st3 rfl hinv3 hpost
    have hw2 : st2.width = st.width := rfl
    have c2 := haltsWith_step (st := st2) (ins := .inc dst (off + 4) (off + 4)) hi3
      ⟨by rw [hw2]; exact hw1, by omega, by omega⟩ hstep3
      ⟨hinv3.1, hinv3.2.1⟩ hct
    have c1 := haltsWith_step (st := st1) (ins := .zero dst (off + 3)) hi2
      ⟨hw1, by omega⟩ hstep2 ⟨hinv2.1, hinv2.2.1⟩ c2
    have c0 := haltsWith_step (ins := .dataStep (off + 1) (off + 2) (off + 1)) (hpc ▸ hi0)
      hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
    exact haltsWith_mono (by dsimp only; omega) c0
  · have hbf : dataBits (st.dataHead - 1) = false := Bool.eq_false_iff.mpr hbit
    have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1, dataHead := st.dataHead + 1 } := by
      simp [stepWordInstr, hpc, hi0, hw1, Nat.ne_of_gt hdh1, hdhM, hbf]
    let st1 : WordState 16 := { st with pc := off + 1, dataHead := st.dataHead + 1 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by dsimp only [st1]; omega,
        hinv.2.2.2.2.2.1, fun h => by dsimp only [st1] at h; omega⟩
    have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
        Sum.inr { st1 with pc := off + 4, regs := Function.update st1.regs dst 0 } := by
      simp [stepWordInstr, st1, hi1, hw1]
    let st2 : WordState 16 :=
      { st1 with pc := off + 4, regs := Function.update st1.regs dst 0 }
    have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
      refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
        hinv1.2.2.2.2.2.1, fun h => by dsimp only [st2, st1] at h; omega⟩
      by_cases hj : j = dst
      · subst hj; simp [st2]
      · simp [st2, st1, Function.update_of_ne hj, hinv.2.2.1 j]
    have hpost : st2 = { st with
        pc := st2.pc
        dataHead := st.dataHead + 1
        regs := Function.update st.regs dst (if dataBits (st.dataHead - 1) then 1 else 0) } := by
      simp [st2, st1, hbf]
    have hct := hcont st2 rfl hinv2 hpost
    have c1 := haltsWith_step (st := st1) (ins := .zero dst (off + 4)) hi1
      ⟨hw1, by omega⟩ hstep1 ⟨hinv2.1, hinv2.2.1⟩ hct
    have c0 := haltsWith_step (ins := .dataStep (off + 1) (off + 2) (off + 1)) (hpc ▸ hi0)
      hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
    exact haltsWith_mono (by dsimp only; omega) c0

def copyDataStepProg : List (WordInstr 16) :=
  seqProg
    (seqProg [.allocWord 1] (dataStepBitProg sRegT4))
    (seqProg
      (ifRegNzProg sRegT4
        (seqProg [.copy sRegT5 sRegT1 1] [.memStore sRegT5 sRegT2 1])
        [])
      [.inc sRegT1 1 1])

def copyDataMemProg : List (WordInstr 16) :=
  seqProg
    (seqProg [.dataReset 1]
      (seqProg [.zero sRegT1 1] (loadConstProg sRegT2 1)))
    (whileRegNzProg (cmpLtToRegProg sRegT3 sRegT1 sRegM) sRegT3 copyDataStepProg)

private structure CopyDataInv (dataBits : ℕ → Bool) (M w0 ok0 maxMem : ℕ)
    (s : WordState 16) : Prop where
  wEq : s.width = w0
  wh0 : s.witHead = 0
  mEq : s.regs sRegM = M
  rWEq : s.regs sRegW = w0
  okEq : s.regs sRegOk = ok0
  t2Eq : s.regs sRegT2 = 1
  iLe : s.regs sRegT1 ≤ M
  dhEq : s.dataHead = s.regs sRegT1 + 1
  memEq : s.mem = List.ofFn (fun j : Fin (s.regs sRegT1) => if dataBits j.1 then 1 else 0)

private theorem blockOk_copyDataStep {dataBits : ℕ → Bool} {M w0 ok0 : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    (hw1 : 2 ≤ w0) (hMlt : M < 2 ^ w0) (hMem : M ≤ maxMem) :
    BlockOk copyDataStepProg dataBits M witBits wLen maxW maxMem
      (fun s => CopyDataInv dataBits M w0 ok0 maxMem s ∧ s.regs sRegT1 < M)
      (fun sc s' => CopyDataInv dataBits M w0 ok0 maxMem s' ∧
        M - s'.regs sRegT1 < M - sc.regs sRegT1)
      (fun _ => 12) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hi, hiLt⟩ hcont
  let i := st.regs sRegT1
  have h1leW : 1 ≤ w0 := by omega
  have hmemLen : st.mem.length = i := by rw [hi.memEq, List.length_ofFn]
  have halloc : BlockOk ([.allocWord 1] : List (WordInstr 16)) dataBits M witBits wLen
      maxW maxMem (fun s => 1 ≤ s.width ∧ s.mem.length + 1 ≤ maxMem)
      (fun s s' => s' = { s with pc := s'.pc, mem := s.mem ++ [0] }) (fun _ => 1) :=
    blockOk_allocWord
  have hbit := blockOk_dataStepBit sRegT4 (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
  have hifBody : BlockOk (seqProg [.copy sRegT5 sRegT1 1] [.memStore sRegT5 sRegT2 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.regs sRegT1 < s.mem.length)
      (fun s s' => ∃ hlt : s.regs sRegT1 < s.mem.length,
        s' = { s with
          pc := s'.pc
          regs := Function.update (Function.update s.regs sRegT5 (s.regs sRegT1)) sRegT5 0
          mem := s.mem.set (s.regs sRegT1) (s.regs sRegT2) })
      (fun _ => 2) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨_, hlt⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy sRegT5 sRegT1))
        (blockOk_memStore sRegT5 sRegT2 (by decide))
        (fun s s1 hp hs1 => by
          rw [hs1]
          exact ⟨hp.1, by simp [Function.update_self, hp.2]⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs1]
    have hne : sRegT2 ≠ sRegT5 := by decide
    exact ⟨hlt, by simp [Function.update_self, Function.update_of_ne hne]⟩
  let ifP : WordState 16 → Prop := fun s =>
    1 ≤ s.width ∧ s.regs sRegT1 < s.mem.length ∧
    s.mem = List.ofFn (fun j : Fin (s.regs sRegT1) => if dataBits j.1 then 1 else 0) ++ [0] ∧
    s.regs sRegT4 = (if dataBits (s.regs sRegT1) then 1 else 0) ∧
    s.regs sRegT2 = 1
  let ifQ : WordState 16 → WordState 16 → Prop := fun s s' =>
    s'.width = s.width ∧ s'.dataHead = s.dataHead ∧ s'.witHead = s.witHead ∧
    s'.mem = List.ofFn (fun j : Fin (s.regs sRegT1 + 1) =>
      if dataBits j.1 then 1 else 0) ∧
    (∀ r, r ≠ sRegT5 → s'.regs r = s.regs r)
  have hif : BlockOk (ifRegNzProg sRegT4
      (seqProg [.copy sRegT5 sRegT1 1] [.memStore sRegT5 sRegT2 1]) [])
      dataBits M witBits wLen maxW maxMem ifP ifQ (fun _ => 4) := by
    refine blockOk_ifRegNz (fun _ h => h.1) (fun _ _ h hq => by rw [hq.1]; exact h.1)
      (fun _ _ h => h) (fun s _ _ s' hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (blockOk_mono (fun _ h => ⟨h.1.1, h.1.2.1⟩)
        (fun s s' ⟨h, hnz⟩ ⟨hlt, hs'⟩ => by
          rw [hs']
          have hbitT : dataBits (s.regs sRegT1) = true := by
            have := h.2.2.2.1
            by_contra hf
            rw [Bool.eq_false_iff.mpr hf] at this
            exact hnz this
          refine ⟨rfl, rfl, rfl, ?_, fun r hr => ?_⟩
          · rw [h.2.2.1, list_ofFn_snoc (s.regs sRegT1) (fun j => if dataBits j then 1 else 0),
              hbitT, if_pos rfl, h.2.2.2.2]
            have hset := list_set_append_singleton
              (List.ofFn (fun j : Fin (s.regs sRegT1) => if dataBits j.1 then 1 else 0)) 0 1
            rw [List.length_ofFn] at hset
            exact hset
          · simp [Function.update_of_ne hr])
        (fun _ _ => le_refl _) hifBody)
      (blockOk_mono (fun _ _ => trivial)
        (fun s s' ⟨h, hz⟩ hs' => by
          rw [hs']
          have hbitF : dataBits (s.regs sRegT1) = false := by
            have := h.2.2.2.1
            by_cases hbt : dataBits (s.regs sRegT1) = true
            · rw [hbt] at this; exact absurd this (by rw [hz]; decide)
            · exact Bool.eq_false_iff.mpr hbt
          refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
          rw [h.2.2.1, list_ofFn_snoc (s.regs sRegT1) (fun j => if dataBits j then 1 else 0),
            hbitF]
          simp)
        (fun _ _ => le_refl _)
        (blockOk_nop (dataBits := dataBits) (M := M) (witBits := witBits)
          (wLen := wLen) (maxW := maxW) (maxMem := maxMem)))
      (fun _ _ _ => by decide) (fun _ _ _ => by decide)
  have h12 : BlockOk (seqProg [.allocWord 1] (dataStepBitProg sRegT4))
      dataBits M witBits wLen maxW maxMem
      (fun s => s = st)
      (fun _ s' => s'.width = w0 ∧ s'.witHead = 0 ∧ s'.dataHead = i + 2 ∧
        s'.mem = List.ofFn (fun j : Fin i => if dataBits j.1 then 1 else 0) ++ [0] ∧
        s'.regs sRegT1 = i ∧ s'.regs sRegT2 = 1 ∧ s'.regs sRegM = M ∧
        s'.regs sRegW = w0 ∧ s'.regs sRegOk = ok0 ∧
        s'.regs sRegT4 = (if dataBits i then 1 else 0))
      (fun _ => 4) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3) (Bseq := fun _ => 4)
        (blockOk_mono (fun s hs => by subst hs; exact ⟨by rw [hi.wEq]; exact h1leW, by omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) halloc)
        hbit
        (fun s s1 hs hs1 => by
          subst hs; rw [hs1]; dsimp only
          exact ⟨by rw [hi.wEq]; exact h1leW, by rw [hi.dhEq]; omega, by rw [hi.dhEq]; omega⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hs with rfl; rw [hs', hs1]; dsimp only
    have hdh1 : s.dataHead - 1 = i := by rw [hi.dhEq]; omega
    have hm4 : sRegM ≠ sRegT4 := by decide
    have hw4 : sRegW ≠ sRegT4 := by decide
    have ho4 : sRegOk ≠ sRegT4 := by decide
    have h14 : sRegT1 ≠ sRegT4 := by decide
    have h24 : sRegT2 ≠ sRegT4 := by decide
    refine ⟨hi.wEq, hi.wh0, by rw [hi.dhEq], by rw [hi.memEq], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne h14, i]
    · simp [Function.update_of_ne h24, hi.t2Eq]
    · simp [Function.update_of_ne hm4, hi.mEq]
    · simp [Function.update_of_ne hw4, hi.rWEq]
    · simp [Function.update_of_ne ho4, hi.okEq]
    · simp [Function.update_self, hdh1]
  have h34 : BlockOk (seqProg
      (ifRegNzProg sRegT4 (seqProg [.copy sRegT5 sRegT1 1] [.memStore sRegT5 sRegT2 1]) [])
      [.inc sRegT1 1 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = w0 ∧ s.witHead = 0 ∧ s.dataHead = i + 2 ∧
        s.mem = List.ofFn (fun j : Fin i => if dataBits j.1 then 1 else 0) ++ [0] ∧
        s.regs sRegT1 = i ∧ s.regs sRegT2 = 1 ∧ s.regs sRegM = M ∧
        s.regs sRegW = w0 ∧ s.regs sRegOk = ok0 ∧
        s.regs sRegT4 = (if dataBits i then 1 else 0))
      (fun _ s' => CopyDataInv dataBits M w0 ok0 maxMem s' ∧
        M - s'.regs sRegT1 < M - st.regs sRegT1)
      (fun _ => 5) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hp ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 1) (Bseq := fun _ => 5)
        (blockOk_mono (fun s h => by
            have hmLen : s.mem.length = i + 1 := by
              rw [h.2.2.2.1, List.length_append, List.length_ofFn, List.length_singleton]
            exact ⟨by rw [h.1]; exact h1leW, by rw [h.2.2.2.2.1, hmLen]; omega,
              by rw [h.2.2.2.2.1]; exact h.2.2.2.1, by rw [h.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.2.2,
              h.2.2.2.2.2.1⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) hif)
        (blockOk_inc sRegT1)
        (fun s s1 hp hs1 => ⟨by rw [hs1.1, hp.1]; exact h1leW, by
          have hi1 : s1.regs sRegT1 = i := by
            rw [hs1.2.2.2.2 sRegT1 (by decide), hp.2.2.2.2.1]
          rw [hs1.1, hp.1, hi1]; exact lt_of_le_of_lt hiLt hMlt⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rcases hp with ⟨hw', hwh', hdh', hmem', ht1', ht2', hm', hrw', hok', _⟩
    rcases hs1 with ⟨w1, dh1, wh1, mem1, pres1⟩
    rw [hs']; dsimp only
    have h15 : sRegT1 ≠ sRegT5 := by decide
    have h21 : sRegT2 ≠ sRegT1 := by decide
    have hm1 : sRegM ≠ sRegT1 := by decide
    have hw1' : sRegW ≠ sRegT1 := by decide
    have ho1 : sRegOk ≠ sRegT1 := by decide
    have hr1 : s1.regs sRegT1 = i := by rw [pres1 sRegT1 h15, ht1']
    rw [ht1'] at mem1
    refine ⟨⟨w1.trans hw', wh1.trans hwh',
        by simp [Function.update_of_ne hm1, pres1 sRegM (by decide), hm'],
        by simp [Function.update_of_ne hw1', pres1 sRegW (by decide), hrw'],
        by simp [Function.update_of_ne ho1, pres1 sRegOk (by decide), hok'],
        by simp [Function.update_of_ne h21, pres1 sRegT2 (by decide), ht2'],
        by simp [Function.update_self, hr1]; omega,
        by simp [Function.update_self, hr1, dh1, hdh'],
        by simp [Function.update_self, hr1, mem1]⟩,
      by simp only [Function.update_self, hr1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self i)⟩
  have h1234 := blockOk_seq (B1 := fun _ => 4) (B2 := fun _ => 5) (Bseq := fun _ => 12)
    h12 h34 (fun _ _ _ h => h) (fun _ _ => by decide) (fun _ _ _ _ => by decide)
  exact h1234 prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, h⟩ => hcont st' hpc' hinv' h)

theorem blockOk_copyDataMem {dataBits : ℕ → Bool} {M w0 ok0 : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    (hw2 : 2 ≤ w0) (hMlt : M < 2 ^ w0) (hMem : M ≤ maxMem) :
    BlockOk copyDataMemProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = w0 ∧ st.mem = [] ∧ st.witHead = 0 ∧
        st.regs sRegM = M ∧ st.regs sRegW = w0 ∧ st.regs sRegOk = ok0)
      (fun _ st' => st'.width = w0 ∧ st'.witHead = 0 ∧
        st'.regs sRegM = M ∧ st'.regs sRegW = w0 ∧ st'.regs sRegOk = ok0 ∧
        st'.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0))
      (fun _ => 25 + (M + 1) * 17) := by
  have h1lt2p : 1 < 2 ^ w0 := lt_of_le_of_lt (by omega : 1 ≤ w0) (Nat.lt_pow_self (by decide))
  have hinit : BlockOk (seqProg [.dataReset 1] (seqProg [.zero sRegT1 1] (loadConstProg sRegT2 1)))
      dataBits M witBits wLen maxW maxMem
      (fun st => st.width = w0 ∧ st.mem = [] ∧ st.witHead = 0 ∧
        st.regs sRegM = M ∧ st.regs sRegW = w0 ∧ st.regs sRegOk = ok0)
      (fun _ s' => CopyDataInv dataBits M w0 ok0 maxMem s') (fun _ => 8) := by
    have h23 : BlockOk (seqProg [.zero sRegT1 1] (loadConstProg sRegT2 1))
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ 1 < 2 ^ s.width)
        (fun s s' => ∃ s1 : WordState 16,
          s1 = { s with pc := s1.pc, regs := Function.update s.regs sRegT1 0 } ∧
          s' = { s1 with pc := s'.pc, regs := Function.update s1.regs sRegT2 1 })
        (fun _ => 5) :=
      blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3 * Nat.clog 2 2 + 1) (Bseq := fun _ => 5)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero sRegT1))
        (blockOk_loadConst sRegT2 1)
        (fun _ s1 hp hs1 => by rw [hs1]; exact ⟨hp.1, hp.2⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by rw [show Nat.clog 2 2 = 1 from rfl])
    refine blockOk_mono (fun _ h => h)
      (fun s s' ⟨hw, hmem, hwh, hm, hrw, hok⟩ ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 5) (Bseq := fun _ => 8)
        (blockOk_mono (fun _ h => by omega) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          blockOk_dataReset)
        h23
        (fun _ s1 hp hs1 => by rw [hs1, hp.1]; exact ⟨by omega, h1lt2p⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    rw [hs', hs2, hs1]; dsimp only
    have hm1 : sRegM ≠ sRegT1 := by decide
    have hm2 : sRegM ≠ sRegT2 := by decide
    have hw1' : sRegW ≠ sRegT1 := by decide
    have hw2' : sRegW ≠ sRegT2 := by decide
    have ho1 : sRegOk ≠ sRegT1 := by decide
    have ho2 : sRegOk ≠ sRegT2 := by decide
    have h12 : sRegT1 ≠ sRegT2 := by decide
    refine ⟨hw, hwh, by simp [Function.update_of_ne hm1, Function.update_of_ne hm2, hm],
      by simp [Function.update_of_ne hw1', Function.update_of_ne hw2', hrw],
      by simp [Function.update_of_ne ho1, Function.update_of_ne ho2, hok],
      by simp [Function.update_self],
      by simp [Function.update_of_ne h12],
      by simp [Function.update_of_ne h12],
      by simp [Function.update_of_ne h12, hmem]⟩
  have hcond : BlockOk (cmpLtToRegProg sRegT3 sRegT1 sRegM) dataBits M witBits wLen maxW maxMem
      (CopyDataInv dataBits M w0 ok0 maxMem)
      (fun s s' => s' = { s with
        pc := s'.pc
        regs := Function.update s.regs sRegT3 (if s.regs sRegT1 < s.regs sRegM then 1 else 0) })
      (fun _ => 3) :=
    blockOk_mono (fun _ h => by rw [h.wEq]; omega) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_cmpLtToReg sRegT3 sRegT1 sRegM)
  have hwhile := blockOk_whileRegNz (condBlk := cmpLtToRegProg sRegT3 sRegT1 sRegM)
    (bodyBlk := copyDataStepProg)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := sRegT3) (Inv := CopyDataInv dataBits M w0 ok0 maxMem)
    (BodyPre := fun s => CopyDataInv dataBits M w0 ok0 maxMem s ∧ s.regs sRegT1 < M)
    (CondPost := fun s s' => s' = { s with
      pc := s'.pc
      regs := Function.update s.regs sRegT3 (if s.regs sRegT1 < s.regs sRegM then 1 else 0) })
    (Post := fun s => CopyDataInv dataBits M w0 ok0 maxMem s ∧ s.regs sRegT1 = M)
    (Var := fun s => M - s.regs sRegT1) 3 12
    (fun _ h => by rw [h.wEq]; omega)
    (fun _ _ h hc => by rw [hc, h.wEq]; omega)
    (fun _ _ h => ⟨h.wEq, h.wh0, h.mEq, h.rWEq, h.okEq, h.t2Eq, h.iLe, h.dhEq, h.memEq⟩)
    (fun _ _ ⟨h, hlt⟩ => ⟨⟨h.wEq, h.wh0, h.mEq, h.rWEq, h.okEq, h.t2Eq, h.iLe, h.dhEq,
      h.memEq⟩, hlt⟩)
    (fun _ _ ⟨h, heq⟩ => ⟨⟨h.wEq, h.wh0, h.mEq, h.rWEq, h.okEq, h.t2Eq, h.iLe, h.dhEq,
      h.memEq⟩, heq⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    hcond (blockOk_copyDataStep hw2 hMlt hMem)
    (fun s _ hi hc hz => by
      rw [hc] at hz ⊢; dsimp only at hz ⊢
      have hge : M ≤ s.regs sRegT1 := by
        rw [Function.update_self, hi.mEq] at hz
        by_contra hlt; simp [hlt] at hz
      have h13 : sRegT1 ≠ sRegT3 := by decide
      have h23 : sRegT2 ≠ sRegT3 := by decide
      have hm3 : sRegM ≠ sRegT3 := by decide
      have hw3 : sRegW ≠ sRegT3 := by decide
      have ho3 : sRegOk ≠ sRegT3 := by decide
      refine ⟨⟨hi.wEq, hi.wh0, by simp [Function.update_of_ne hm3, hi.mEq],
          by simp [Function.update_of_ne hw3, hi.rWEq],
          by simp [Function.update_of_ne ho3, hi.okEq],
          by simp [Function.update_of_ne h23, hi.t2Eq],
          by simp [Function.update_of_ne h13, hi.iLe],
          by simp [Function.update_of_ne h13, hi.dhEq],
          by simp [Function.update_of_ne h13, hi.memEq]⟩,
        by simp [Function.update_of_ne h13]; have := hi.iLe; omega⟩)
    (fun s _ hi hc hnz => by
      rw [hc] at hnz ⊢; dsimp only at hnz ⊢
      have hlt : s.regs sRegT1 < M := by
        rw [Function.update_self, hi.mEq] at hnz
        by_contra hge; simp [hge] at hnz
      have h13 : sRegT1 ≠ sRegT3 := by decide
      have h23 : sRegT2 ≠ sRegT3 := by decide
      have hm3 : sRegM ≠ sRegT3 := by decide
      have hw3 : sRegW ≠ sRegT3 := by decide
      have ho3 : sRegOk ≠ sRegT3 := by decide
      refine ⟨⟨⟨hi.wEq, hi.wh0, by simp [Function.update_of_ne hm3, hi.mEq],
          by simp [Function.update_of_ne hw3, hi.rWEq],
          by simp [Function.update_of_ne ho3, hi.okEq],
          by simp [Function.update_of_ne h23, hi.t2Eq],
          by simp [Function.update_of_ne h13, hi.iLe],
          by simp [Function.update_of_ne h13, hi.dhEq],
          by simp [Function.update_of_ne h13, hi.memEq]⟩,
          by simp [Function.update_of_ne h13, hlt]⟩,
        by simp [Function.update_of_ne h13]⟩)
    (fun _ ⟨_, hlt⟩ => by omega) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  refine blockOk_mono (fun _ h => h) (fun _ s' _ ⟨_, _, hiEnd, heq⟩ => ?_)
    (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 8) (B2 := fun s => (M - s.regs sRegT1 + 1) * (3 + 12 + 2))
      (Bseq := fun _ => 25 + (M + 1) * 17) hinit hwhile (fun _ _ _ h => h)
      (fun _ _ => by omega)
      (fun _ s1 _ _ => by
        have := Nat.mul_le_mul_right 17 (by omega : M - s1.regs sRegT1 + 1 ≤ M + 1)
        omega))
  exact ⟨hiEnd.wEq, hiEnd.wh0, hiEnd.mEq, hiEnd.rWEq, hiEnd.okEq,
    by rw [← heq]; exact hiEnd.memEq⟩

def powRegStepProg (rAcc rBase rIdx r1 r2 r3 r4 : Fin 16) : List (WordInstr 16) :=
  seqProg (mulProg r1 rAcc rBase r2 r3 r4 sRegPow)
    (seqProg [.copy rAcc r1 1] [.dec rIdx 1 1])

def powRegProg (dst rBase : Fin 16) (exp : ℕ) (rIdx r1 r2 r3 r4 : Fin 16) :
    List (WordInstr 16) :=
  seqProg
    (seqProg (loadConstProg dst 1) (loadConstProg rIdx exp))
    (whileRegNzProg [] rIdx (powRegStepProg dst rBase rIdx r1 r2 r3 r4))

private theorem blockOk_powReg (dst rBase : Fin 16) (exp : ℕ) (rIdx r1 r2 r3 r4 : Fin 16)
    (hNd : [dst, rBase, rIdx, r1, r2, r3, r4, sRegPow].Nodup)
    {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ}
    {W0 B0 : ℕ} (hW1 : 1 ≤ W0) (hExp : exp < 2 ^ W0) (hPow : B0 ^ exp < 2 ^ W0) :
    BlockOk (powRegProg dst rBase exp rIdx r1 r2 r3 r4) dataBits M witBits wLen maxW maxMem
      (fun st => st.width = W0 ∧ st.regs rBase = B0)
      (fun st st' => st'.width = W0 ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs dst = B0 ^ exp ∧
        (∀ r, r ≠ dst → r ≠ rIdx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ sRegPow →
          st'.regs r = st.regs r))
      (fun _ => 20 + 3 * Nat.clog 2 (exp + 1) + (exp + 1) * (12 + (W0 + 1) * 11)) := by
  have hp0 := List.pairwise_cons.mp (List.nodup_iff_pairwise_ne.mp hNd)
  have hp1 := List.pairwise_cons.mp hp0.2
  have hp2 := List.pairwise_cons.mp hp1.2
  have hp3 := List.pairwise_cons.mp hp2.2
  have hp4 := List.pairwise_cons.mp hp3.2
  have hp5 := List.pairwise_cons.mp hp4.2
  have hp6 := List.pairwise_cons.mp hp5.2
  have hd_b : dst ≠ rBase := hp0.1 rBase (by simp)
  have hd_i : dst ≠ rIdx := hp0.1 rIdx (by simp)
  have hb_i : rBase ≠ rIdx := hp1.1 rIdx (by simp)
  have hm_r1_d : r1 ≠ dst := (hp0.1 r1 (by simp)).symm
  have hm_r1_b : r1 ≠ rBase := (hp1.1 r1 (by simp)).symm
  have hm_r1_i : r1 ≠ rIdx := (hp2.1 r1 (by simp)).symm
  have h1lt2p : 1 < 2 ^ W0 := lt_of_le_of_lt hW1 (Nat.lt_pow_self (by decide))
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hweq, hbeq⟩ hcont
  let Inv : WordState 16 → Prop := fun s =>
    s.width = W0 ∧ s.mem = st.mem ∧ s.dataHead = st.dataHead ∧ s.witHead = st.witHead ∧
    s.regs rBase = B0 ∧ s.regs rIdx ≤ exp ∧
    s.regs dst * B0 ^ (s.regs rIdx) = B0 ^ exp ∧
    (∀ r, r ≠ dst → r ≠ rIdx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ sRegPow →
      s.regs r = st.regs r)
  have hstep : BlockOk (powRegStepProg dst rBase rIdx r1 r2 r3 r4)
      dataBits M witBits wLen maxW maxMem
      (fun s => Inv s ∧ s.regs rIdx ≠ 0)
      (fun sc s' => Inv s' ∧ s'.regs rIdx < sc.regs rIdx)
      (fun _ => 10 + (W0 + 1) * 11) := by
    have hmul := blockOk_mul r1 dst rBase r2 r3 r4 sRegPow
      (hp3.1 r2 (by simp)) (hp3.1 r3 (by simp))
      (hp3.1 r4 (by simp)) (hp3.1 sRegPow (by simp))
      (hp4.1 r3 (by simp)) (hp4.1 r4 (by simp)) (hp4.1 sRegPow (by simp))
      (hp5.1 r4 (by simp)) (hp5.1 sRegPow (by simp))
      (hp6.1 sRegPow (by simp))
      (hp0.1 r1 (by simp)) (hp1.1 r1 (by simp)) (hp1.1 r2 (by simp))
      (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
      (maxW := maxW) (maxMem := maxMem)
    have hcpDec : BlockOk (seqProg [.copy dst r1 1] [.dec rIdx 1 1])
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ s.regs rIdx ≠ 0)
        (fun s s' => ∃ s1 : WordState 16,
          s1 = { s with pc := s1.pc, regs := Function.update s.regs dst (s.regs r1) } ∧
          s' = { s1 with
            pc := s'.pc
            regs := Function.update s1.regs rIdx (s1.regs rIdx - 1) })
        (fun _ => 2) :=
      blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 1) (Bseq := fun _ => 2)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_copy dst r1))
        (blockOk_dec rIdx)
        (fun _ s1 ⟨hw, hnz⟩ hs1 => by
          rw [hs1]
          exact ⟨hw, Nat.pos_of_ne_zero (by simp [Function.update_of_ne hd_i.symm, hnz])⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide)
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hi, hnz⟩ ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun s => 6 + (s.width + 1) * 11) (B2 := fun _ => 2)
        (Bseq := fun _ => 10 + (W0 + 1) * 11)
        (blockOk_mono (fun _ h => by rw [h.1.1]; exact hW1) (fun _ _ _ h => h)
          (fun _ _ => le_refl _) hmul)
        hcpDec
        (fun s s1 ⟨hi, hnz⟩ hs1 => by
          refine ⟨by rw [hs1.1, hi.1]; exact hW1, ?_⟩
          have hr1_i : rIdx ≠ r1 := hm_r1_i.symm
          rw [hs1.2.2.2.2.2 rIdx hr1_i (hp2.1 r2 (by simp)) (hp2.1 r3 (by simp))
            (hp2.1 r4 (by simp)) (hp2.1 sRegPow (by simp))]
          exact hnz)
        (fun s ⟨hi, _⟩ => by rw [hi.1]; omega)
        (fun s s1 ⟨hi, _⟩ _ => by rw [hi.1]; omega))
    rcases hs1 with ⟨w1, m1, dh1, wh1, r1eq, pres1⟩
    rw [hs', hs2]; dsimp only
    have hi_pos : 0 < s.regs rIdx := Nat.pos_of_ne_zero hnz
    have hk_le : s.regs rIdx ≤ exp := hi.2.2.2.2.2.1
    have hprod : s.regs dst * B0 ≤ B0 ^ exp := by
      by_cases hB0 : B0 = 0
      · simp [hB0]
      · have hp1 : 1 ≤ B0 ^ (s.regs rIdx - 1) :=
          Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hB0)
        calc s.regs dst * B0
            ≤ (s.regs dst * B0) * B0 ^ (s.regs rIdx - 1) := Nat.le_mul_of_pos_right _ hp1
          _ = s.regs dst * (B0 * B0 ^ (s.regs rIdx - 1)) := by rw [Nat.mul_assoc]
          _ = s.regs dst * B0 ^ s.regs rIdx := by
              rw [← pow_succ', Nat.sub_add_cancel hi_pos]
          _ = B0 ^ exp := hi.2.2.2.2.2.2.1
    have hlt2p : s.regs dst * B0 < 2 ^ W0 := lt_of_le_of_lt hprod hPow
    have hr1_eq : s1.regs r1 = s.regs dst * B0 := by
      rw [r1eq, hi.1, hi.2.2.2.2.1, wordMask, Nat.mod_eq_of_lt hlt2p]
    have hri_all : rIdx ≠ r1 ∧ rIdx ≠ r2 ∧ rIdx ≠ r3 ∧ rIdx ≠ r4 ∧ rIdx ≠ sRegPow :=
      ⟨hm_r1_i.symm, hp2.1 r2 (by simp), hp2.1 r3 (by simp), hp2.1 r4 (by simp),
        hp2.1 sRegPow (by simp)⟩
    have hrb_all : rBase ≠ r1 ∧ rBase ≠ r2 ∧ rBase ≠ r3 ∧ rBase ≠ r4 ∧ rBase ≠ sRegPow :=
      ⟨hm_r1_b.symm, hp1.1 r2 (by simp), hp1.1 r3 (by simp), hp1.1 r4 (by simp),
        hp1.1 sRegPow (by simp)⟩
    have hrIdx_eq : s1.regs rIdx = s.regs rIdx :=
      pres1 rIdx hri_all.1 hri_all.2.1 hri_all.2.2.1 hri_all.2.2.2.1 hri_all.2.2.2.2
    have hpowEq : (s.regs dst * B0) * B0 ^ (s.regs rIdx - 1) = B0 ^ exp := by
      calc (s.regs dst * B0) * B0 ^ (s.regs rIdx - 1)
          = s.regs dst * (B0 * B0 ^ (s.regs rIdx - 1)) := by rw [Nat.mul_assoc]
        _ = s.regs dst * B0 ^ s.regs rIdx := by rw [← pow_succ', Nat.sub_add_cancel hi_pos]
        _ = B0 ^ exp := hi.2.2.2.2.2.2.1
    refine ⟨⟨w1.trans hi.1, m1.trans hi.2.1, dh1.trans hi.2.2.1, wh1.trans hi.2.2.2.1, ?_, ?_, ?_,
        fun r ha hb hc hd he hf hg => ?_⟩, ?_⟩
    · simp [Function.update_of_ne hb_i, Function.update_of_ne hd_b.symm,
        pres1 rBase hrb_all.1 hrb_all.2.1 hrb_all.2.2.1 hrb_all.2.2.2.1 hrb_all.2.2.2.2,
        hi.2.2.2.2.1]
    · simp [Function.update_self, Function.update_of_ne hd_i.symm, hrIdx_eq]; omega
    · simp [Function.update_self, Function.update_of_ne hd_i, Function.update_of_ne hd_i.symm,
        hr1_eq, hrIdx_eq, hpowEq]
    · simp [Function.update_of_ne hb, Function.update_of_ne ha, pres1 r hc hd he hf hg,
        hi.2.2.2.2.2.2.2 r ha hb hc hd he hf hg]
    · rw [Function.update_self, Function.update_of_ne hd_i.symm, hrIdx_eq]
      exact Nat.sub_lt hi_pos Nat.zero_lt_one
  have hinit : BlockOk (seqProg (loadConstProg dst 1) (loadConstProg rIdx exp))
      dataBits M witBits wLen maxW maxMem (fun s => s = st) (fun _ s' => Inv s')
      (fun _ => 2 + 3 * Nat.clog 2 2 + 3 * Nat.clog 2 (exp + 1)) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 2 + 1)
        (B2 := fun _ => 3 * Nat.clog 2 (exp + 1) + 1)
        (Bseq := fun _ => 2 + 3 * Nat.clog 2 2 + 3 * Nat.clog 2 (exp + 1))
        (blockOk_mono (fun s hs => by
            subst hs; exact ⟨by rw [hweq]; exact hW1, by rw [hweq]; exact h1lt2p⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_loadConst dst 1))
        (blockOk_loadConst rIdx exp)
        (fun s s1 hs hs1 => by subst hs; rw [hs1, hweq]; exact ⟨hW1, hExp⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => by omega))
    subst hs; rw [hs', hs1]; dsimp only
    refine ⟨hweq, rfl, rfl, rfl,
      by simp [Function.update_of_ne hb_i, Function.update_of_ne hd_b.symm, hbeq],
      by simp [Function.update_self],
      by simp [Function.update_self, Function.update_of_ne hd_i],
      fun r ha hb _ _ _ _ _ => by simp [Function.update_of_ne hb, Function.update_of_ne ha]⟩
  have hwhile := blockOk_whileRegNz (condBlk := [])
    (bodyBlk := powRegStepProg dst rBase rIdx r1 r2 r3 r4)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := rIdx) (Inv := Inv) (BodyPre := fun s => Inv s ∧ s.regs rIdx ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => Inv s ∧ s.regs rIdx = 0)
    (Var := fun s => s.regs rIdx) 0 (10 + (W0 + 1) * 11)
    (fun _ h => by rw [h.1]; exact hW1)
    (fun _ _ h hc => by rw [hc, h.1]; exact hW1)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_nop (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
        (maxW := maxW) (maxMem := maxMem)))
    hstep
    (fun _ _ hi hc hz => by
      rw [hc] at hz ⊢
      exact ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩, hz⟩)
    (fun _ _ hi hc hnz => by
      rw [hc] at hnz ⊢
      exact ⟨⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩, hnz⟩, le_refl _⟩)
    (fun _ ⟨_, hnz⟩ => Nat.pos_of_ne_zero hnz) (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have hseq := blockOk_seq (B1 := fun _ => 2 + 3 * Nat.clog 2 2 + 3 * Nat.clog 2 (exp + 1))
    (B2 := fun s => (s.regs rIdx + 1) * (0 + (10 + (W0 + 1) * 11) + 2))
    (Bseq := fun _ => 20 + 3 * Nat.clog 2 (exp + 1) + (exp + 1) * (12 + (W0 + 1) * 11))
    hinit hwhile (fun _ _ _ h => h)
    (fun _ _ => by rw [show Nat.clog 2 2 = 1 from rfl]; omega)
    (fun _ s1 _ hs1 => by
      have h1 : s1.regs rIdx + 1 ≤ exp + 1 := by have := hs1.2.2.2.2.2.1; omega
      have h2 := Nat.mul_le_mul_right (12 + (W0 + 1) * 11) h1
      have h0 : 0 + (10 + (W0 + 1) * 11) + 2 = 12 + (W0 + 1) * 11 := by omega
      rw [h0]
      have h3 : Nat.clog 2 2 = 1 := by decide
      omega)
  refine hseq prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨_, _, hiEnd, h0⟩ => ?_)
  have hdst : st'.regs dst = B0 ^ exp := by
    have := hiEnd.2.2.2.2.2.2.1
    rw [h0, pow_zero, Nat.mul_one] at this
    exact this
  exact hcont st' hpc' hinv' ⟨hiEnd.1, hiEnd.2.1, hiEnd.2.2.1, hiEnd.2.2.2.1, hdst,
    hiEnd.2.2.2.2.2.2.2⟩

private theorem computeWitBound_arith1 (w : ℕ) :
    20 + 3 * Nat.clog 2 301 + 301 * (12 + (w + 1) * 11) ≤ 5000 + (w + 1) * 3500 := by
  have h : Nat.clog 2 301 = 9 := by decide
  rw [h]; omega

private theorem computeWitBound_arith2 (w : ℕ) :
    20 + 3 * Nat.clog 2 301 + 301 * (12 + (w + 1) * 11) + (20 + (w + 1) * 11) ≤
      5000 + (w + 1) * 3500 := by
  have h : Nat.clog 2 301 = 9 := by decide
  rw [h]; omega

private theorem computeWitBound_arith3 (w : ℕ) :
    20 + 3 * Nat.clog 2 101 + 101 * (12 + (w + 1) * 11) ≤ 9000 + (w + 1) * 4900 := by
  have h : Nat.clog 2 101 = 7 := by decide
  rw [h]; omega

private theorem computeWitBound_arith4 (w : ℕ) :
    20 + 3 * Nat.clog 2 101 + 101 * (12 + (w + 1) * 11) + (5000 + (w + 1) * 3500) ≤
      9000 + (w + 1) * 4900 := by
  have h : Nat.clog 2 101 = 7 := by decide
  rw [h]; omega

def computeWitBoundProg : List (WordInstr 16) :=
  seqProg (seqProg (loadConstProg sRegT1 2) [.add sRegT1 sRegM sRegT1 1])
    (seqProg (powRegProg sRegT2 sRegT1 100 sRegT3 sRegT4 sRegT5 sRegA sRegB)
      (seqProg (powRegProg sRegTmp sRegT1 300 sRegT3 sRegT4 sRegT5 sRegA sRegB)
        (seqProg (seqProg (loadConstProg sRegT3 1) [.add sRegT2 sRegT2 sRegT3 1])
          (mulProg sRegBound sRegT2 sRegTmp sRegT4 sRegT5 sRegA sRegB))))

theorem blockOk_computeWitBound {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} :
    BlockOk computeWitBoundProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = targetW M ∧ st.regs sRegM = M)
      (fun st st' => st'.width = targetW M ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = st.witHead ∧
        st'.regs sRegBound = witBound M ∧
        st'.regs sRegM = M ∧ st'.regs sRegW = st.regs sRegW ∧
        st'.regs sRegOk = st.regs sRegOk)
      (fun _ => 10000 + (targetW M + 1) * 5000) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hwEq, hmEq⟩ hcont
  let W0 := targetW M
  have hWge : 3900 ≤ W0 := targetW_ge_3900 M
  have hW1 : 1 ≤ W0 := by omega
  have hWlt : witBound M + 2 < 2 ^ W0 := witBound_add2_lt_pow_targetW M
  have hM2_le_p100 : M + 2 ≤ (M + 2) ^ 100 :=
    Nat.le_self_pow (by decide : 100 ≠ 0) (M + 2)
  have hp100_le : (M + 2) ^ 100 ≤ witBound M := by
    have h1le : (M + 2) ^ 0 ≤ (M + 2) ^ 300 := pow_le_pow_right₀ (by omega) (Nat.zero_le 300)
    rw [pow_zero] at h1le
    unfold witBound
    calc (M + 2) ^ 100 = (M + 2) ^ 100 * 1 := (Nat.mul_one _).symm
      _ ≤ (1 + (M + 2) ^ 100) * (M + 2) ^ 300 := Nat.mul_le_mul (Nat.le_add_left _ 1) h1le
  have hp300_le : (M + 2) ^ 300 ≤ witBound M := by
    unfold witBound
    exact Nat.le_mul_of_pos_left ((M + 2) ^ 300) (by omega : 0 < 1 + (M + 2) ^ 100)
  have hWlt' : witBound M < 2 ^ W0 := by omega
  have hM2lt : M + 2 < 2 ^ W0 := lt_of_le_of_lt (le_trans hM2_le_p100 hp100_le) hWlt'
  have h100lt : 100 < 2 ^ W0 := by
    have : 100 < 2 ^ 10 := by decide
    have : 2 ^ 10 ≤ 2 ^ W0 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h300lt : 300 < 2 ^ W0 := by
    have : 300 < 2 ^ 10 := by decide
    have : 2 ^ 10 ≤ 2 ^ W0 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp100lt : (M + 2) ^ 100 < 2 ^ W0 := lt_of_le_of_lt hp100_le hWlt'
  have hp300lt : (M + 2) ^ 300 < 2 ^ W0 := lt_of_le_of_lt hp300_le hWlt'
  have h2lt : 2 < 2 ^ W0 := by omega
  have hp1 : BlockOk (seqProg (loadConstProg sRegT1 2) [.add sRegT1 sRegM sRegT1 1])
      dataBits M witBits wLen maxW maxMem (fun s => s = st)
      (fun _ s' => s'.width = W0 ∧ s'.mem = st.mem ∧ s'.dataHead = st.dataHead ∧
        s'.witHead = st.witHead ∧ s'.regs sRegT1 = M + 2 ∧ s'.regs sRegM = M ∧
        s'.regs sRegW = st.regs sRegW ∧ s'.regs sRegOk = st.regs sRegOk)
      (fun _ => 10) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hs ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 3 + 1) (B2 := fun _ => 1)
        (Bseq := fun _ => 10)
        (blockOk_mono (fun s hs => by
            subst hs; exact ⟨by rw [hwEq]; exact hW1, by rw [hwEq]; exact h2lt⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_loadConst sRegT1 2))
        (blockOk_add sRegT1 sRegM sRegT1)
        (fun s s1 hs hs1 => by
          subst hs; rw [hs1]; dsimp only
          have hne : sRegM ≠ sRegT1 := by decide
          rw [Function.update_self, Function.update_of_ne hne, hwEq, hmEq]
          exact ⟨hW1, hM2lt⟩)
        (fun _ _ => by
          have hclog : Nat.clog 2 3 = 2 := by decide
          omega)
        (fun _ _ _ _ => by
          have hclog : Nat.clog 2 3 = 2 := by decide
          omega))
    subst hs; rw [hs', hs1]; dsimp only
    have hm1 : sRegM ≠ sRegT1 := by decide
    have hw1' : sRegW ≠ sRegT1 := by decide
    have ho1 : sRegOk ≠ sRegT1 := by decide
    exact ⟨hwEq, rfl, rfl, rfl, by simp [Function.update_of_ne hm1, hmEq],
      by simp [Function.update_of_ne hm1, hmEq],
      by simp [Function.update_of_ne hw1'],
      by simp [Function.update_of_ne ho1]⟩
  have hpow100 := blockOk_powReg sRegT2 sRegT1 100 sRegT3 sRegT4 sRegT5 sRegA sRegB
    (by decide) (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem) hW1 h100lt hp100lt
  have hpow300 := blockOk_powReg sRegTmp sRegT1 300 sRegT3 sRegT4 sRegT5 sRegA sRegB
    (by decide) (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem) hW1 h300lt hp300lt
  have hadd1 : BlockOk (seqProg (loadConstProg sRegT3 1) [.add sRegT2 sRegT2 sRegT3 1])
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = W0 ∧ s.regs sRegT2 = (M + 2) ^ 100)
      (fun s s' => s'.width = W0 ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧
        s'.witHead = s.witHead ∧ s'.regs sRegT2 = 1 + (M + 2) ^ 100 ∧
        s'.regs sRegTmp = s.regs sRegTmp ∧ s'.regs sRegM = s.regs sRegM ∧
        s'.regs sRegW = s.regs sRegW ∧ s'.regs sRegOk = s.regs sRegOk)
      (fun _ => 10) := by
    refine blockOk_mono (fun _ h => h) (fun s s' ⟨hw, ht2⟩ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 3 * Nat.clog 2 2 + 1) (B2 := fun _ => 1)
        (Bseq := fun _ => 10)
        (blockOk_mono (fun s h => ⟨by rw [h.1]; exact hW1, by rw [h.1]; omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_loadConst sRegT3 1))
        (blockOk_add sRegT2 sRegT2 sRegT3)
        (fun s s1 ⟨hw, ht2⟩ hs1 => by
          rw [hs1]; dsimp only
          have hne : sRegT2 ≠ sRegT3 := by decide
          rw [Function.update_self, Function.update_of_ne hne, hw, ht2]
          exact ⟨hW1, by omega⟩)
        (fun _ _ => by
          have hclog : Nat.clog 2 2 = 1 := by decide
          omega)
        (fun _ _ _ _ => by
          have hclog : Nat.clog 2 2 = 1 := by decide
          omega))
    rw [hs', hs1]; dsimp only
    have h23 : sRegT2 ≠ sRegT3 := by decide
    have htmp2 : sRegTmp ≠ sRegT2 := by decide
    have htmp3 : sRegTmp ≠ sRegT3 := by decide
    have hm2 : sRegM ≠ sRegT2 := by decide
    have hm3 : sRegM ≠ sRegT3 := by decide
    have hw2 : sRegW ≠ sRegT2 := by decide
    have hw3 : sRegW ≠ sRegT3 := by decide
    have ho2 : sRegOk ≠ sRegT2 := by decide
    have ho3 : sRegOk ≠ sRegT3 := by decide
    exact ⟨hw, rfl, rfl, rfl,
      by simp [Function.update_self, Function.update_of_ne h23, ht2, Nat.add_comm],
      by simp [Function.update_of_ne htmp2, Function.update_of_ne htmp3],
      by simp [Function.update_of_ne hm2, Function.update_of_ne hm3],
      by simp [Function.update_of_ne hw2, Function.update_of_ne hw3],
      by simp [Function.update_of_ne ho2, Function.update_of_ne ho3]⟩
  have hmul := blockOk_mul sRegBound sRegT2 sRegTmp sRegT4 sRegT5 sRegA sRegB
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  have htail := blockOk_seq (B1 := fun _ => 10) (B2 := fun s => 6 + (s.width + 1) * 11)
    (Bseq := fun _ => 20 + (W0 + 1) * 11) hadd1 hmul
    (fun _ s1 _ hs1 => by rw [hs1.1]; exact hW1)
    (fun _ _ => by omega) (fun _ s1 _ hs1 => by rw [hs1.1]; omega)
  have hmid3 : BlockOk (seqProg (powRegProg sRegTmp sRegT1 300 sRegT3 sRegT4 sRegT5 sRegA sRegB)
      (seqProg (seqProg (loadConstProg sRegT3 1) [.add sRegT2 sRegT2 sRegT3 1])
        (mulProg sRegBound sRegT2 sRegTmp sRegT4 sRegT5 sRegA sRegB)))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = W0 ∧ s.regs sRegT1 = M + 2 ∧ s.regs sRegT2 = (M + 2) ^ 100 ∧
        s.regs sRegM = M ∧ s.regs sRegW = st.regs sRegW ∧ s.regs sRegOk = st.regs sRegOk)
      (fun s s' => s'.width = W0 ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧
        s'.witHead = s.witHead ∧ s'.regs sRegBound = witBound M ∧
        s'.regs sRegM = M ∧ s'.regs sRegW = st.regs sRegW ∧ s'.regs sRegOk = st.regs sRegOk)
      (fun _ => 5000 + (W0 + 1) * 3500) := by
    refine blockOk_mono (fun _ h => h) (fun s s' hp ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq
        (B1 := fun _ => 20 + 3 * Nat.clog 2 301 + 301 * (12 + (W0 + 1) * 11))
        (B2 := fun _ => 20 + (W0 + 1) * 11)
        (Bseq := fun _ => 5000 + (W0 + 1) * 3500)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          hpow300)
        htail
        (fun _ s1 hp ⟨w1, _, _, _, tmp1, pres1⟩ => ⟨w1, by
          rw [pres1 sRegT2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hp.2.2.1]⟩)
        (fun _ _ => computeWitBound_arith1 W0)
        (fun _ _ _ _ => computeWitBound_arith2 W0))
    rcases hs1 with ⟨w1, m1, dh1, wh1, tmp1, pres1⟩
    rcases hs2 with ⟨w2, m2, dh2, wh2, t2_2, tmp2, m2eq, rw2eq, ok2eq⟩
    rcases hs' with ⟨w3, m3, dh3, wh3, bd3, pres3⟩
    refine ⟨w3.trans w2, m3.trans (m2.trans m1), dh3.trans (dh2.trans dh1),
      wh3.trans (wh2.trans wh1), ?_, ?_, ?_, ?_⟩
    · rw [bd3, w2, t2_2, tmp2, tmp1, wordMask]
      change witBound M % 2 ^ W0 = witBound M
      exact Nat.mod_eq_of_lt hWlt'
    · rw [pres3 sRegM (by decide) (by decide) (by decide) (by decide) (by decide), m2eq,
        pres1 sRegM (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hp.2.2.2.1]
    · rw [pres3 sRegW (by decide) (by decide) (by decide) (by decide) (by decide), rw2eq,
        pres1 sRegW (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hp.2.2.2.2.1]
    · rw [pres3 sRegOk (by decide) (by decide) (by decide) (by decide) (by decide), ok2eq,
        pres1 sRegOk (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hp.2.2.2.2.2]
  have hmid23 : BlockOk (seqProg (powRegProg sRegT2 sRegT1 100 sRegT3 sRegT4 sRegT5 sRegA sRegB)
      (seqProg (powRegProg sRegTmp sRegT1 300 sRegT3 sRegT4 sRegT5 sRegA sRegB)
        (seqProg (seqProg (loadConstProg sRegT3 1) [.add sRegT2 sRegT2 sRegT3 1])
          (mulProg sRegBound sRegT2 sRegTmp sRegT4 sRegT5 sRegA sRegB))))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = W0 ∧ s.regs sRegT1 = M + 2 ∧ s.regs sRegM = M ∧
        s.regs sRegW = st.regs sRegW ∧ s.regs sRegOk = st.regs sRegOk)
      (fun s s' => s'.width = W0 ∧ s'.mem = s.mem ∧ s'.dataHead = s.dataHead ∧
        s'.witHead = s.witHead ∧ s'.regs sRegBound = witBound M ∧
        s'.regs sRegM = M ∧ s'.regs sRegW = st.regs sRegW ∧ s'.regs sRegOk = st.regs sRegOk)
      (fun _ => 9000 + (W0 + 1) * 4900) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq
        (B1 := fun _ => 20 + 3 * Nat.clog 2 101 + 101 * (12 + (W0 + 1) * 11))
        (B2 := fun _ => 5000 + (W0 + 1) * 3500)
        (Bseq := fun _ => 9000 + (W0 + 1) * 4900)
        (blockOk_mono (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          hpow100)
        hmid3
        (fun _ s1 hp ⟨w1, _, _, _, t2_1, pres1⟩ => ⟨w1,
          by rw [pres1 sRegT1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hp.2.1], t2_1,
          by rw [pres1 sRegM (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hp.2.2.1],
          by rw [pres1 sRegW (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hp.2.2.2.1],
          by rw [pres1 sRegOk (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hp.2.2.2.2]⟩)
        (fun _ _ => computeWitBound_arith3 W0)
        (fun _ _ _ _ => computeWitBound_arith4 W0))
    rcases hs1 with ⟨_, m1, dh1, wh1, _, _⟩
    rcases hs' with ⟨w2, m2, dh2, wh2, bd2, m2eq, w2eq, ok2eq⟩
    exact ⟨w2, m2.trans m1, dh2.trans dh1, wh2.trans wh1, bd2, m2eq, w2eq, ok2eq⟩
  have hfull := blockOk_seq (B1 := fun _ => 10) (B2 := fun _ => 9000 + (W0 + 1) * 4900)
    (Bseq := fun _ => 10000 + (W0 + 1) * 5000) hp1 hmid23
    (fun _ s1 _ h => ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨s1, hs1, hs'⟩ => ?_)
  rcases hs1 with ⟨_, m1, dh1, wh1, _, _, _, _⟩
  rcases hs' with ⟨w2, m2, dh2, wh2, bd2, m2eq, w2eq, ok2eq⟩
  exact hcont st' hpc' hinv' ⟨w2, m2.trans m1, dh2.trans dh1, wh2.trans wh1, bd2, m2eq, w2eq, ok2eq⟩

def scanWitStepProg : List (WordInstr 16) :=
  [ .witStep 1 1 5
  , .cmpLt sRegWLen sRegBound 2 3
  , .inc sRegWLen 6 6
  , .zero sRegOk 4
  , .zero sRegFlag 6
  , .zero sRegFlag 6
  ]

@[simp]
theorem scanWitStepProg_length : scanWitStepProg.length = 6 := rfl

private structure ScanWitInv (M wLen ok0 : ℕ) (mem0 : List ℕ) (dh0 : ℕ)
    (s : WordState 16) : Prop where
  wEq : s.width = targetW M
  memEq : s.mem = mem0
  dhEq : s.dataHead = dh0
  mEq : s.regs sRegM = M
  rWEq : s.regs sRegW = targetW M
  bEq : s.regs sRegBound = witBound M
  wh1 : 1 ≤ s.witHead
  wlLe : s.regs sRegWLen ≤ witBound M
  flagNz : s.regs sRegFlag ≠ 0 →
    s.regs sRegOk = ok0 ∧ s.witHead = s.regs sRegWLen + 1 ∧ s.regs sRegWLen ≤ wLen
  flagZero : s.regs sRegFlag = 0 →
    s.regs sRegOk = (if wLen ≤ witBound M then ok0 else 0) ∧
    (wLen ≤ witBound M → s.regs sRegWLen = wLen)

private theorem blockOk_scanWitStep {dataBits : ℕ → Bool} {M ok0 : ℕ}
    {mem0 : List ℕ} {dh0 : ℕ} {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk scanWitStepProg dataBits M witBits wLen maxW maxMem
      (fun s => ScanWitInv M wLen ok0 mem0 dh0 s ∧ s.regs sRegFlag ≠ 0)
      (fun sc s' => ScanWitInv M wLen ok0 mem0 dh0 s' ∧
        (witBound M + 1 - s'.regs sRegWLen + (if s'.regs sRegFlag = 0 then 0 else 1) <
         witBound M + 1 - sc.regs sRegWLen + (if sc.regs sRegFlag = 0 then 0 else 1)))
      (fun _ => 5) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hst, hfnz⟩ hcont
  simp only [scanWitStepProg_length] at hlen
  have hW1 : 1 ≤ st.width := by rw [hst.wEq]; have := targetW_ge_3900 M; omega
  have hWlt : witBound M + 2 < 2 ^ st.width := by
    rw [hst.wEq]; exact witBound_add2_lt_pow_targetW M
  have hi0 := relocatesTo_at (ins := .witStep 1 1 5) hrel (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .cmpLt sRegWLen sRegBound 2 3) hrel (i := 1) (by simp) rfl
  have hi2 := relocatesTo_at (ins := .inc sRegWLen 6 6) hrel (i := 2) (by simp) rfl
  have hi3 := relocatesTo_at (ins := .zero sRegOk 4) hrel (i := 3) (by simp) rfl
  have hi4 := relocatesTo_at (ins := .zero sRegFlag 6) hrel (i := 4) (by simp) rfl
  have hi5 := relocatesTo_at (ins := .zero sRegFlag 6) hrel (i := 5) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1 hi2 hi3 hi4 hi5
  rw [Nat.add_zero] at hi0
  rcases hst.flagNz hfnz with ⟨hok0, hwhWl, hwlWlen⟩
  have hsafe0 : WordStepSafe prog.length maxW maxMem st
      (.witStep (off + 1) (off + 1) (off + 5)) :=
    ⟨hW1, hst.wh1, by omega, by omega, by omega⟩
  by_cases hwhLe : st.witHead ≤ wLen
  · have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 1, witHead := st.witHead + 1 } := by
      simp only [stepWordInstr, hpc, hi0, hW1, ↓reduceIte, Nat.ne_of_gt hst.wh1, hwhLe]
      split_ifs <;> rfl
    let st1 : WordState 16 := { st with pc := off + 1, witHead := st.witHead + 1 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, by dsimp only [st1]; omega,
        fun h => by dsimp only [st1] at h; omega⟩
    by_cases hltB : st.regs sRegWLen < witBound M
    · have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
          Sum.inr { st1 with pc := off + 2 } := by
        simp [stepWordInstr, st1, hi1, hW1, hst.bEq, hltB]
      let st2 : WordState 16 := { st1 with pc := off + 2 }
      have hinv2 : WordStateInv M wLen maxW maxMem st2 :=
        ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
          fun h => by dsimp only [st2, st1] at h; omega⟩
      have hwl1Lt : st2.regs sRegWLen + 1 < 2 ^ st2.width := by
        have hw2 : st2.width = st.width := rfl
        have hwl2 : st2.regs sRegWLen = st.regs sRegWLen := rfl
        rw [hw2, hwl2]
        omega
      have hwlMod : wordMask st2.width (st2.regs sRegWLen + 1) = st.regs sRegWLen + 1 := by
        have hw2 : st2.width = st.width := rfl
        have hwl2 : st2.regs sRegWLen = st.regs sRegWLen := rfl
        rw [wordMask, hw2, hwl2, Nat.mod_eq_of_lt (by omega)]
      have hstep2 : stepWordInstr prog dataBits M witBits wLen st2 =
          Sum.inr { st2 with
            pc := off + 6
            regs := Function.update st2.regs sRegWLen (st.regs sRegWLen + 1) } := by
        have hne : st2.regs sRegWLen + 1 ≠ 2 ^ st2.width := Nat.ne_of_lt hwl1Lt
        have hWne : st.width ≠ 0 := by omega
        simp [stepWordInstr, st2, st1, hi2, hne, hwlMod, hWne]
      let st3 : WordState 16 :=
        { st2 with pc := off + 6, regs := Function.update st2.regs sRegWLen (st.regs sRegWLen + 1) }
      have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
        refine ⟨hinv2.1, hinv2.2.1, fun j => ?_, hinv2.2.2.2.1, hinv2.2.2.2.2.1,
          hinv2.2.2.2.2.2.1, fun h => by dsimp only [st3, st2, st1] at h; omega⟩
        by_cases hj : j = sRegWLen
        · subst hj; simpa [st3, st2, st1] using hwl1Lt
        · simp [st3, Function.update_of_ne hj, hinv2.2.2.1 j]
      have hm1 : sRegM ≠ sRegWLen := by decide
      have hw1' : sRegW ≠ sRegWLen := by decide
      have hb1 : sRegBound ≠ sRegWLen := by decide
      have ho1 : sRegOk ≠ sRegWLen := by decide
      have hf1 : sRegFlag ≠ sRegWLen := by decide
      have hpost3 : ScanWitInv M wLen ok0 mem0 dh0 st3 ∧
          (witBound M + 1 - st3.regs sRegWLen + (if st3.regs sRegFlag = 0 then 0 else 1) <
           witBound M + 1 - st.regs sRegWLen + (if st.regs sRegFlag = 0 then 0 else 1)) := by
        refine ⟨⟨hst.wEq, hst.memEq, hst.dhEq,
            by simp [st3, st2, st1, Function.update_of_ne hm1, hst.mEq],
            by simp [st3, st2, st1, Function.update_of_ne hw1', hst.rWEq],
            by simp [st3, st2, st1, Function.update_of_ne hb1, hst.bEq],
            by dsimp [st3, st2, st1]; omega,
            by simp [st3, st2, st1]; omega,
            fun _ => ⟨by simp [st3, st2, st1, Function.update_of_ne ho1, hok0],
              by simp [st3, st2, st1]; omega, by simp [st3, st2, st1]; omega⟩,
            fun h => by
              simp only [st3, st2, st1, Function.update_of_ne hf1] at h
              exact absurd h hfnz⟩, ?_⟩
        simp only [st3, st2, st1, Function.update_self, Function.update_of_ne hf1, hfnz, ↓reduceIte]
        omega
      have hct := hcont st3 rfl hinv3 hpost3
      have c2 := haltsWith_step (st := st2) (ins := .inc sRegWLen (off + 6) (off + 6)) hi2
        ⟨hW1, by omega, by omega⟩ hstep2 ⟨hinv3.1, hinv3.2.1⟩ hct
      have c1 := haltsWith_step (st := st1) (ins := .cmpLt sRegWLen sRegBound (off + 2) (off + 3))
        hi1 ⟨hW1, by omega, by omega⟩ hstep1 ⟨hinv2.1, hinv2.2.1⟩ c2
      have c0 := haltsWith_step (ins := .witStep (off + 1) (off + 1) (off + 5)) (hpc ▸ hi0)
        hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
    · have hwlenEq : st.regs sRegWLen = witBound M := by have := hst.wlLe; omega
      have hBw : witBound M < wLen := by omega
      have hstep1 : stepWordInstr prog dataBits M witBits wLen st1 =
          Sum.inr { st1 with pc := off + 3 } := by
        simp [stepWordInstr, st1, hi1, hW1, hst.bEq, hltB]
      let st2 : WordState 16 := { st1 with pc := off + 3 }
      have hinv2 : WordStateInv M wLen maxW maxMem st2 :=
        ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
          fun h => by dsimp only [st2, st1] at h; omega⟩
      have hstep3 : stepWordInstr prog dataBits M witBits wLen st2 =
          Sum.inr { st2 with pc := off + 4, regs := Function.update st2.regs sRegOk 0 } := by
        have hWne : st.width ≠ 0 := by omega
        simp [stepWordInstr, st2, st1, hi3, hWne]
      let st3 : WordState 16 :=
        { st2 with pc := off + 4, regs := Function.update st2.regs sRegOk 0 }
      have hinv3 : WordStateInv M wLen maxW maxMem st3 := by
        refine ⟨hinv2.1, hinv2.2.1, fun j => ?_, hinv2.2.2.2.1, hinv2.2.2.2.2.1,
          hinv2.2.2.2.2.2.1, fun h => by dsimp only [st3, st2, st1] at h; omega⟩
        by_cases hj : j = sRegOk
        · subst hj; simp [st3]
        · simp [st3, Function.update_of_ne hj, hinv2.2.2.1 j]
      have hstep4 : stepWordInstr prog dataBits M witBits wLen st3 =
          Sum.inr { st3 with pc := off + 6, regs := Function.update st3.regs sRegFlag 0 } := by
        have hWne : st.width ≠ 0 := by omega
        simp [stepWordInstr, st3, st2, st1, hi4, hWne]
      let st4 : WordState 16 :=
        { st3 with pc := off + 6, regs := Function.update st3.regs sRegFlag 0 }
      have hinv4 : WordStateInv M wLen maxW maxMem st4 := by
        refine ⟨hinv3.1, hinv3.2.1, fun j => ?_, hinv3.2.2.2.1, hinv3.2.2.2.2.1,
          hinv3.2.2.2.2.2.1, fun h => by dsimp only [st4, st3, st2, st1] at h; omega⟩
        by_cases hj : j = sRegFlag
        · subst hj; simp [st4]
        · simp [st4, Function.update_of_ne hj, hinv3.2.2.1 j]
      have hmf : sRegM ≠ sRegFlag := by decide
      have hmo : sRegM ≠ sRegOk := by decide
      have hwf : sRegW ≠ sRegFlag := by decide
      have hwo : sRegW ≠ sRegOk := by decide
      have hbf : sRegBound ≠ sRegFlag := by decide
      have hbo : sRegBound ≠ sRegOk := by decide
      have hlf : sRegWLen ≠ sRegFlag := by decide
      have hlo : sRegWLen ≠ sRegOk := by decide
      have hof : sRegOk ≠ sRegFlag := by decide
      have hpost4 : ScanWitInv M wLen ok0 mem0 dh0 st4 ∧
          (witBound M + 1 - st4.regs sRegWLen + (if st4.regs sRegFlag = 0 then 0 else 1) <
           witBound M + 1 - st.regs sRegWLen + (if st.regs sRegFlag = 0 then 0 else 1)) := by
        refine ⟨⟨hst.wEq, hst.memEq, hst.dhEq,
            by simp [st4, st3, st2, st1, Function.update_of_ne hmf,
              Function.update_of_ne hmo, hst.mEq],
            by simp [st4, st3, st2, st1, Function.update_of_ne hwf, Function.update_of_ne hwo,
              hst.rWEq],
            by simp [st4, st3, st2, st1, Function.update_of_ne hbf, Function.update_of_ne hbo,
              hst.bEq],
            by dsimp [st4, st3, st2, st1]; omega,
            by simp [st4, st3, st2, st1, Function.update_of_ne hlf, Function.update_of_ne hlo,
              hst.wlLe],
            fun h => absurd (by simp [st4] : st4.regs sRegFlag = 0) h,
            fun _ => ⟨by
              simp only [st4, st3, st2, st1, Function.update_of_ne hof, Function.update_self]
              simp [Nat.not_le_of_gt hBw],
              fun h => absurd h (Nat.not_le_of_gt hBw)⟩⟩, ?_⟩
        simp only [st4, st3, st2, st1, Function.update_self, Function.update_of_ne hlf,
          Function.update_of_ne hlo, ↓reduceIte, hfnz]
        omega
      have hct := hcont st4 rfl hinv4 hpost4
      have c3 := haltsWith_step (st := st3) (ins := .zero sRegFlag (off + 6)) hi4
        ⟨hW1, by omega⟩ hstep4 ⟨hinv4.1, hinv4.2.1⟩ hct
      have c2 := haltsWith_step (st := st2) (ins := .zero sRegOk (off + 4)) hi3
        ⟨hW1, by omega⟩ hstep3 ⟨hinv3.1, hinv3.2.1⟩ c3
      have c1 := haltsWith_step (st := st1) (ins := .cmpLt sRegWLen sRegBound (off + 2) (off + 3))
        hi1 ⟨hW1, by omega, by omega⟩ hstep1
        ⟨hinv2.1, hinv2.2.1⟩ c2
      have c0 := haltsWith_step (ins := .witStep (off + 1) (off + 1) (off + 5)) (hpc ▸ hi0)
        hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
      exact haltsWith_mono (by dsimp only; omega) c0
  · have hwlenEq : st.regs sRegWLen = wLen := by omega
    have hwlenLeB : wLen ≤ witBound M := by rw [← hwlenEq]; exact hst.wlLe
    have hstep0 : stepWordInstr prog dataBits M witBits wLen st =
        Sum.inr { st with pc := off + 5 } := by
      simp [stepWordInstr, hpc, hi0, hW1, Nat.ne_of_gt hst.wh1, hwhLe]
    let st1 : WordState 16 := { st with pc := off + 5 }
    have hinv1 : WordStateInv M wLen maxW maxMem st1 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
        fun h => by dsimp only [st1] at h; omega⟩
    have hstep5 : stepWordInstr prog dataBits M witBits wLen st1 =
        Sum.inr { st1 with pc := off + 6, regs := Function.update st1.regs sRegFlag 0 } := by
      simp [stepWordInstr, st1, hi5, hW1]
    let st2 : WordState 16 :=
      { st1 with pc := off + 6, regs := Function.update st1.regs sRegFlag 0 }
    have hinv2 : WordStateInv M wLen maxW maxMem st2 := by
      refine ⟨hinv1.1, hinv1.2.1, fun j => ?_, hinv1.2.2.2.1, hinv1.2.2.2.2.1,
        hinv1.2.2.2.2.2.1, fun h => by dsimp only [st2, st1] at h; omega⟩
      by_cases hj : j = sRegFlag
      · subst hj; simp [st2]
      · simp [st2, Function.update_of_ne hj, hinv1.2.2.1 j]
    have hmf : sRegM ≠ sRegFlag := by decide
    have hwf : sRegW ≠ sRegFlag := by decide
    have hbf : sRegBound ≠ sRegFlag := by decide
    have hlf : sRegWLen ≠ sRegFlag := by decide
    have hof : sRegOk ≠ sRegFlag := by decide
    have hpost2 : ScanWitInv M wLen ok0 mem0 dh0 st2 ∧
        (witBound M + 1 - st2.regs sRegWLen + (if st2.regs sRegFlag = 0 then 0 else 1) <
         witBound M + 1 - st.regs sRegWLen + (if st.regs sRegFlag = 0 then 0 else 1)) := by
      refine ⟨⟨hst.wEq, hst.memEq, hst.dhEq,
          by simp [st2, st1, Function.update_of_ne hmf, hst.mEq],
          by simp [st2, st1, Function.update_of_ne hwf, hst.rWEq],
          by simp [st2, st1, Function.update_of_ne hbf, hst.bEq],
          hst.wh1, by simp [st2, st1, Function.update_of_ne hlf, hst.wlLe],
          fun h => absurd (by simp [st2] : st2.regs sRegFlag = 0) h,
          fun _ => ⟨by simp [st2, st1, Function.update_of_ne hof, hok0, hwlenLeB],
            fun _ => by simp [st2, st1, Function.update_of_ne hlf, hwlenEq]⟩⟩, ?_⟩
      simp only [st2, st1, Function.update_self, Function.update_of_ne hlf, ↓reduceIte, hfnz]
      omega
    have hct := hcont st2 rfl hinv2 hpost2
    have c1 := haltsWith_step (st := st1) (ins := .zero sRegFlag (off + 6)) hi5
      ⟨hW1, by omega⟩ hstep5 ⟨hinv2.1, hinv2.2.1⟩ hct
    have c0 := haltsWith_step (ins := .witStep (off + 1) (off + 1) (off + 5)) (hpc ▸ hi0)
      hsafe0 hstep0 ⟨hinv1.1, hinv1.2.1⟩ c1
    exact haltsWith_mono (by dsimp only; omega) c0

def scanWitBoundProg : List (WordInstr 16) :=
  seqProg
    (seqProg
      (seqProg [.witReset 1] (seqProg [.zero sRegWLen 1] (loadConstProg sRegFlag 1)))
      (whileRegNzProg [] sRegFlag scanWitStepProg))
    [.witReset 1]

theorem blockOk_scanWitBound {dataBits : ℕ → Bool} {M ok0 : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk scanWitBoundProg dataBits M witBits wLen maxW maxMem
      (fun st => st.width = targetW M ∧ st.regs sRegM = M ∧ st.regs sRegW = targetW M ∧
        st.regs sRegBound = witBound M ∧ st.regs sRegOk = ok0)
      (fun st st' => st'.width = targetW M ∧ st'.mem = st.mem ∧
        st'.dataHead = st.dataHead ∧ st'.witHead = 1 ∧
        st'.regs sRegM = M ∧ st'.regs sRegW = targetW M ∧
        st'.regs sRegOk = (if wLen ≤ witBound M then ok0 else 0) ∧
        (wLen ≤ witBound M → st'.regs sRegWLen = wLen))
      (fun _ => 35 + (witBound M + 2) * 7) := by
  intro prog off st b remFuel hrel hlen hpc hinv hpre hcont
  let mem0 := st.mem
  let dh0 := st.dataHead
  have hinit : BlockOk
      (seqProg [.witReset 1] (seqProg [.zero sRegWLen 1] (loadConstProg sRegFlag 1)))
      dataBits M witBits wLen maxW maxMem
      (fun s => s = st) (fun _ s' => ScanWitInv M wLen ok0 mem0 dh0 s') (fun _ => 8) := by
    have hWge := targetW_ge_3900 M
    have hW1 : 1 ≤ targetW M := by omega
    have h1lt2p : 1 < 2 ^ targetW M := lt_of_le_of_lt hW1 (Nat.lt_pow_self (by decide))
    have h23 : BlockOk (seqProg [.zero sRegWLen 1] (loadConstProg sRegFlag 1))
        dataBits M witBits wLen maxW maxMem
        (fun s => 1 ≤ s.width ∧ 1 < 2 ^ s.width)
        (fun s s' => ∃ s1 : WordState 16,
          s1 = { s with pc := s1.pc, regs := Function.update s.regs sRegWLen 0 } ∧
          s' = { s1 with pc := s'.pc, regs := Function.update s1.regs sRegFlag 1 })
        (fun _ => 5) :=
      blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 3 * Nat.clog 2 2 + 1) (Bseq := fun _ => 5)
        (blockOk_mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          (blockOk_zero sRegWLen))
        (blockOk_loadConst sRegFlag 1)
        (fun _ s1 hp hs1 => by rw [hs1]; exact ⟨hp.1, hp.2⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by rw [show Nat.clog 2 2 = 1 from rfl])
    refine blockOk_mono (fun _ h => h)
      (fun s s' hs ⟨s1, hs1, s2, hs2, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 1) (B2 := fun _ => 5) (Bseq := fun _ => 8)
        (blockOk_mono (fun s hs => by subst hs; exact by rw [hpre.1]; exact hW1)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) blockOk_witReset)
        h23
        (fun s s1 hs hs1 => by subst hs; rw [hs1, hpre.1]; exact ⟨hW1, h1lt2p⟩)
        (fun _ _ => by decide) (fun _ _ _ _ => by decide))
    subst hs; rw [hs', hs2, hs1]; dsimp only
    have hm1 : sRegM ≠ sRegWLen := by decide
    have hm2 : sRegM ≠ sRegFlag := by decide
    have hw1' : sRegW ≠ sRegWLen := by decide
    have hw2' : sRegW ≠ sRegFlag := by decide
    have hb1 : sRegBound ≠ sRegWLen := by decide
    have hb2 : sRegBound ≠ sRegFlag := by decide
    have ho1 : sRegOk ≠ sRegWLen := by decide
    have ho2 : sRegOk ≠ sRegFlag := by decide
    have hlf : sRegWLen ≠ sRegFlag := by decide
    refine ⟨hpre.1, rfl, rfl,
      by simp [Function.update_of_ne hm1, Function.update_of_ne hm2, hpre.2.1],
      by simp [Function.update_of_ne hw1', Function.update_of_ne hw2', hpre.2.2.1],
      by simp [Function.update_of_ne hb1, Function.update_of_ne hb2, hpre.2.2.2.1],
      by simp, by simp [Function.update_of_ne hlf],
      fun _ => ⟨by simp [Function.update_of_ne ho1, Function.update_of_ne ho2, hpre.2.2.2.2],
        by simp [Function.update_of_ne hlf], by simp [Function.update_of_ne hlf]⟩,
      fun h => by simp at h⟩
  have hwhile := blockOk_whileRegNz (condBlk := []) (bodyBlk := scanWitStepProg)
    (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
    (rCond := sRegFlag) (Inv := ScanWitInv M wLen ok0 mem0 dh0)
    (BodyPre := fun s => ScanWitInv M wLen ok0 mem0 dh0 s ∧ s.regs sRegFlag ≠ 0)
    (CondPost := fun s s' => s' = { s with pc := s'.pc })
    (Post := fun s => ScanWitInv M wLen ok0 mem0 dh0 s ∧ s.regs sRegFlag = 0)
    (Var := fun s => witBound M + 1 - s.regs sRegWLen + (if s.regs sRegFlag = 0 then 0 else 1))
    0 5
    (fun _ h => by rw [h.wEq]; have := targetW_ge_3900 M; omega)
    (fun _ _ h hc => by rw [hc, h.wEq]; have := targetW_ge_3900 M; omega)
    (fun _ _ h => ⟨h.wEq, h.memEq, h.dhEq, h.mEq, h.rWEq, h.bEq, h.wh1, h.wlLe, h.flagNz,
      h.flagZero⟩)
    (fun _ _ ⟨h, hnz⟩ => ⟨⟨h.wEq, h.memEq, h.dhEq, h.mEq, h.rWEq, h.bEq, h.wh1, h.wlLe, h.flagNz,
      h.flagZero⟩, hnz⟩)
    (fun _ _ ⟨h, hz⟩ => ⟨⟨h.wEq, h.memEq, h.dhEq, h.mEq, h.rWEq, h.bEq, h.wh1, h.wlLe, h.flagNz,
      h.flagZero⟩, hz⟩)
    (fun _ _ => rfl) (fun _ _ => le_refl _)
    (blockOk_mono (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_refl _)
      (blockOk_nop (dataBits := dataBits) (M := M) (witBits := witBits) (wLen := wLen)
        (maxW := maxW) (maxMem := maxMem)))
    blockOk_scanWitStep
    (fun _ _ hi hc hz => by
      rw [hc] at hz ⊢
      exact ⟨⟨hi.wEq, hi.memEq, hi.dhEq, hi.mEq, hi.rWEq, hi.bEq, hi.wh1, hi.wlLe, hi.flagNz,
        hi.flagZero⟩, hz⟩)
    (fun _ _ hi hc hnz => by
      rw [hc] at hnz ⊢
      exact ⟨⟨⟨hi.wEq, hi.memEq, hi.dhEq, hi.mEq, hi.rWEq, hi.bEq, hi.wh1, hi.wlLe, hi.flagNz,
        hi.flagZero⟩, hnz⟩, le_refl _⟩)
    (fun s ⟨_, hnz⟩ => by simp [hnz])
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  have h12 : BlockOk (seqProg
      (seqProg [.witReset 1] (seqProg [.zero sRegWLen 1] (loadConstProg sRegFlag 1)))
      (whileRegNzProg [] sRegFlag scanWitStepProg))
      dataBits M witBits wLen maxW maxMem
      (fun s => s = st)
      (fun _ s' => s'.width = targetW M ∧ s'.mem = mem0 ∧ s'.dataHead = dh0 ∧
        s'.regs sRegM = M ∧ s'.regs sRegW = targetW M ∧
        s'.regs sRegOk = (if wLen ≤ witBound M then ok0 else 0) ∧
        (wLen ≤ witBound M → s'.regs sRegWLen = wLen))
      (fun _ => 30 + (witBound M + 2) * 7) := by
    refine blockOk_mono (fun _ h => h) (fun s s' _ ⟨_, _, hiEnd, hf0⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 8)
        (B2 := fun s => (witBound M + 1 - s.regs sRegWLen +
          (if s.regs sRegFlag = 0 then 0 else 1) + 1) * (0 + 5 + 2))
        (Bseq := fun _ => 30 + (witBound M + 2) * 7)
        hinit hwhile (fun _ _ _ h => h) (fun _ _ => by omega)
        (fun _ s1 _ _ => by
          have h1 : witBound M + 1 - s1.regs sRegWLen +
              (if s1.regs sRegFlag = 0 then 0 else 1) + 1 ≤ witBound M + 3 := by
            split_ifs <;> omega
          have h2 : (witBound M + 1 - s1.regs sRegWLen +
              (if s1.regs sRegFlag = 0 then 0 else 1) + 1) * (0 + 5 + 2) ≤
              (witBound M + 3) * 7 :=
            Nat.mul_le_mul_right 7 h1
          omega))
    rcases hiEnd.flagZero hf0 with ⟨hok, hwl⟩
    exact ⟨hiEnd.wEq, hiEnd.memEq, hiEnd.dhEq, hiEnd.mEq, hiEnd.rWEq, hok, hwl⟩
  have hfull := blockOk_seq (B1 := fun _ => 30 + (witBound M + 2) * 7) (B2 := fun _ => 1)
    (Bseq := fun _ => 35 + (witBound M + 2) * 7) h12 blockOk_witReset
    (fun _ _ _ h => by rw [h.1]; have := targetW_ge_3900 M; omega)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega)
  unfold scanWitBoundProg at hrel hlen
  refine hfull prog off st b remFuel hrel hlen hpc hinv rfl
    (fun st' hpc' hinv' ⟨s1, hs1, hs'⟩ => ?_)
  exact hcont st' hpc' hinv' ⟨by rw [hs']; exact hs1.1, by rw [hs']; exact hs1.2.1,
    by rw [hs']; exact hs1.2.2.1, by rw [hs'], by rw [hs']; exact hs1.2.2.2.1,
    by rw [hs']; exact hs1.2.2.2.2.1, by rw [hs']; exact hs1.2.2.2.2.2.1,
    by rw [hs']; exact hs1.2.2.2.2.2.2⟩

def startupPhase0Prog : List (WordInstr 16) :=
  seqProg
    (seqProg scanDataLenProg
      (seqProg (growConstProg 20)
        (seqProg checkMGe4Prog growToTargetWProg)))
    (seqProg
      (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      [.jz sRegOk 1 2, .reject])

private theorem startupPhase0_part1_ok {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxW : targetW M ≤ maxW) :
    BlockOk (seqProg scanDataLenProg
      (seqProg (growConstProg 20) (seqProg checkMGe4Prog growToTargetWProg)))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = 0 ∧ s.mem = [] ∧ s.witHead = 0)
      (fun _ s' => s'.width = targetW M ∧ s'.mem = [] ∧ s'.witHead = 0 ∧
        s'.regs sRegW = targetW M ∧ s'.regs sRegM = M ∧
        s'.regs sRegOk = (if 4 ≤ M then 1 else 0))
      (fun _ => 200 + (M + 2) * 8 + (targetW M + 1) * 25) := by
  have ha : BlockOk (seqProg checkMGe4Prog growToTargetWProg)
      dataBits M witBits wLen maxW maxMem
      (fun s => 21 ≤ s.width ∧ s.mem = [] ∧ s.witHead = 0 ∧
        s.regs sRegW = s.width ∧ s.width ≤ targetW M ∧ s.regs sRegM = M ∧
        M + 2 < 2 ^ s.width ∧ targetW M < 2 ^ s.width)
      (fun _ s' => s'.width = targetW M ∧ s'.mem = [] ∧ s'.witHead = 0 ∧
        s'.regs sRegW = targetW M ∧ s'.regs sRegM = M ∧
        s'.regs sRegOk = (if 4 ≤ M then 1 else 0))
      (fun _ => 120 + (targetW M + 1) * 25) := by
    refine blockOk_mono (fun _ h => h) (fun _ s' hp ⟨s1, hs1, hs'⟩ => ?_)
      (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 20)
        (B2 := fun s => 90 + (s.width + 1) * 16 + (targetW M + 1) * 7)
        (Bseq := fun _ => 120 + (targetW M + 1) * 25)
        (blockOk_mono (fun _ h => by omega) (fun _ _ _ h => h) (fun _ _ => le_refl _)
          blockOk_checkMGe4)
        (blockOk_growToTargetW hmaxW)
        (fun s s1 ⟨hw21, hmem, hwh, hrw, hle, hm, hm2, htw⟩ ⟨w1, mem1, _, wh1, _, pres1⟩ =>
          ⟨by rw [w1]; exact hw21, by rw [mem1]; exact hmem,
            by rw [pres1 sRegW (by decide) (by decide) (by decide), hrw, w1],
            by rw [w1, pres1 sRegM (by decide) (by decide) (by decide), hm]; exact hle,
            by rw [pres1 sRegM (by decide) (by decide) (by decide), hm],
            by rw [w1, pres1 sRegM (by decide) (by decide) (by decide), hm]; exact hm2,
            by rw [w1, pres1 sRegM (by decide) (by decide) (by decide), hm]; exact htw⟩)
        (fun _ _ => by omega)
        (fun _ s1 ⟨_, _, _, _, hle, _, _, _⟩ ⟨w1, _⟩ => by
          have hle1 : s1.width + 1 ≤ targetW M + 1 := by rw [w1]; omega
          have := Nat.mul_le_mul_right 16 hle1
          omega))
    rcases hs1 with ⟨_, _, _, wh1, ok1, _⟩
    rcases hs' with ⟨w2, mem2, _, wh2, rw2, rm2, ok2⟩
    exact ⟨w2, mem2, wh2.trans (wh1.trans hp.2.2.1), rw2, rm2, by rw [ok2, ok1, hp.2.2.2.2.2.1]⟩
  have hbc : BlockOk (seqProg (growConstProg 20) (seqProg checkMGe4Prog growToTargetWProg))
      dataBits M witBits wLen maxW maxMem
      (fun s => 1 ≤ s.width ∧ s.mem = [] ∧ s.witHead = 0 ∧ s.regs sRegW = s.width ∧
        s.regs sRegM = M ∧ M < 2 ^ s.width ∧ (1 < s.width → 2 ^ (s.width - 1) ≤ M))
      (fun _ s' => s'.width = targetW M ∧ s'.mem = [] ∧ s'.witHead = 0 ∧
        s'.regs sRegW = targetW M ∧ s'.regs sRegM = M ∧
        s'.regs sRegOk = (if 4 ≤ M then 1 else 0))
      (fun _ => 170 + (targetW M + 1) * 25) :=
    blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
      (blockOk_seq (B1 := fun _ => 2 * 20) (B2 := fun _ => 120 + (targetW M + 1) * 25)
        (Bseq := fun _ => 170 + (targetW M + 1) * 25)
        (blockOk_mono (fun s h => ⟨h.1, h.2.1, h.2.2.2.1, by
            have := add20_le_targetW M s.width h.2.2.2.2.2.2
            omega⟩)
          (fun _ _ _ h => h) (fun _ _ => le_refl _) (blockOk_growConst 20))
        ha
        (fun s s1 ⟨hw1, _, hwh, _, hm, hMlt, hpow⟩ ⟨w1, mem1, _, wh1, rw1, pres1⟩ => by
          have hle : s.width + 20 ≤ targetW M := add20_le_targetW M s.width hpow
          have htw : targetW M < 2 ^ (s.width + 20) := targetW_lt_pow_add20 M s.width hw1 hMlt
          have hm2 : M + 2 < 2 ^ (s.width + 20) := by
            have h1le : 2 ^ 1 ≤ 2 ^ s.width := Nat.pow_le_pow_right (by decide) hw1
            have h20 : 2 ^ s.width * 2 ≤ 2 ^ (s.width + 20) := by
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
                (by omega : s.width + 1 ≤ s.width + 20)
              rw [pow_succ] at hp
              exact hp
            omega
          refine ⟨by omega, mem1, by rw [wh1, hwh], by rw [rw1, w1], by rw [w1]; exact hle,
            by rw [pres1 sRegM (by decide), hm], by rw [w1]; exact hm2,
            by rw [w1]; exact htw⟩)
        (fun _ _ => by omega) (fun _ _ _ _ => by omega))
  exact blockOk_mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_refl _)
    (blockOk_seq (B1 := fun _ => 5 + (M + 2) * 8) (B2 := fun _ => 170 + (targetW M + 1) * 25)
      (Bseq := fun _ => 200 + (M + 2) * 8 + (targetW M + 1) * 25)
      (blockOk_scanDataLen hmaxW) hbc (fun _ _ _ h => h)
      (fun _ _ => by omega) (fun _ _ _ _ => by omega))

private theorem startupPhase0_part2_tail_ok {dataBits : ℕ → Bool} {M : ℕ}
    {witBits : ℕ → Bool} {wLen maxW maxMem : ℕ} :
    BlockOk (seqProg computeWitBoundProg scanWitBoundProg)
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = targetW M ∧ s.regs sRegM = M ∧ s.regs sRegW = targetW M ∧
        s.regs sRegOk = (if 4 ≤ M then 1 else 0) ∧
        s.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0))
      (fun _ s' => s'.width = targetW M ∧
        s'.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ∧
        s'.witHead = 1 ∧ s'.regs sRegM = M ∧ s'.regs sRegW = targetW M ∧
        s'.regs sRegOk = (if wLen ≤ witBound M then (if 4 ≤ M then 1 else 0) else 0) ∧
        (wLen ≤ witBound M → s'.regs sRegWLen = wLen))
      (fun _ => 10050 + (targetW M + 1) * 5000 + (witBound M + 2) * 7) := by
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hw, hm, hrw, hok, hmem⟩ hcont
  have hrel1 : RelocatesTo computeWitBoundProg prog off := relocatesTo_seq_left hrel
  have hrel2 : RelocatesTo scanWitBoundProg prog (off + computeWitBoundProg.length) :=
    relocatesTo_seq_right hrel
  rw [seqProg_length] at hlen
  have hcw := blockOk_computeWitBound (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem)
  have hsw := blockOk_scanWitBound (dataBits := dataBits) (M := M)
    (ok0 := if 4 ≤ M then 1 else 0) (witBits := witBits) (wLen := wLen)
    (maxW := maxW) (maxMem := maxMem)
  exact haltsWith_mono (by dsimp only; omega)
    (hcw prog off st b (35 + (witBound M + 2) * 7 + remFuel) hrel1 (by omega) hpc hinv ⟨hw, hm⟩
      (fun s1 hpc1 hinv1 ⟨w1, m1, _, _, bd1, rm1, rw1, ok1⟩ =>
        haltsWith_mono (by dsimp only; omega)
          (hsw prog (off + computeWitBoundProg.length) s1 b remFuel hrel2 (by omega) hpc1 hinv1
            ⟨w1, rm1, by rw [rw1, hrw], bd1, by rw [ok1, hok]⟩
            (fun st' hpc' hinv' ⟨w2, m2, _, wh2, rm2, rw2, ok2, wl2⟩ =>
              hcont st' (by rw [seqProg_length]; omega) hinv'
                ⟨w2, by rw [m2, m1, hmem], wh2, rm2, rw2, ok2, wl2⟩))))

private theorem startupPhase0_part2_ok {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxMem : M ≤ maxMem) :
    BlockOk (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      dataBits M witBits wLen maxW maxMem
      (fun s => s.width = targetW M ∧ s.mem = [] ∧ s.witHead = 0 ∧
        s.regs sRegW = targetW M ∧ s.regs sRegM = M ∧
        s.regs sRegOk = (if 4 ≤ M then 1 else 0))
      (fun _ s' => s'.width = targetW M ∧
        s'.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ∧
        s'.witHead = 1 ∧ s'.regs sRegM = M ∧ s'.regs sRegW = targetW M ∧
        s'.regs sRegOk = (if wLen ≤ witBound M then (if 4 ≤ M then 1 else 0) else 0) ∧
        (wLen ≤ witBound M → s'.regs sRegWLen = wLen))
      (fun _ => 10100 + (M + 1) * 17 + (targetW M + 1) * 5000 + (witBound M + 2) * 7) := by
  have hWge := targetW_ge_3900 M
  have h2leW : 2 ≤ targetW M := by omega
  have hMlt : M < 2 ^ targetW M := by
    have h1 : M + 2 ≤ (M + 2) ^ 100 := Nat.le_self_pow (by decide : 100 ≠ 0) (M + 2)
    have h2 : (M + 2) ^ 100 ≤ witBound M := by
      have h1le : (M + 2) ^ 0 ≤ (M + 2) ^ 300 := pow_le_pow_right₀ (by omega) (Nat.zero_le 300)
      rw [pow_zero] at h1le
      unfold witBound
      calc (M + 2) ^ 100 = (M + 2) ^ 100 * 1 := (Nat.mul_one _).symm
        _ ≤ (1 + (M + 2) ^ 100) * (M + 2) ^ 300 := Nat.mul_le_mul (Nat.le_add_left _ 1) h1le
    have h3 := witBound_add2_lt_pow_targetW M
    omega
  intro prog off st b remFuel hrel hlen hpc hinv ⟨hw, hmem, hwh, hrw, hm, hok⟩ hcont
  have hrel1 : RelocatesTo copyDataMemProg prog off := relocatesTo_seq_left hrel
  have hrel2 : RelocatesTo (seqProg computeWitBoundProg scanWitBoundProg) prog
      (off + copyDataMemProg.length) :=
    relocatesTo_seq_right hrel
  rw [seqProg_length] at hlen
  have hcopy := blockOk_copyDataMem (dataBits := dataBits) (M := M) (w0 := targetW M)
    (ok0 := if 4 ≤ M then 1 else 0) (witBits := witBits) (wLen := wLen) (maxW := maxW)
    (maxMem := maxMem) h2leW hMlt hmaxMem
  exact haltsWith_mono (by dsimp only; omega)
    (hcopy prog off st b (10050 + (targetW M + 1) * 5000 + (witBound M + 2) * 7 + remFuel)
      hrel1 (by omega) hpc hinv ⟨hw, hmem, hwh, hm, hrw, hok⟩
      (fun s1 hpc1 hinv1 ⟨w1, _, rm1, rw1, ok1, mem1⟩ =>
        startupPhase0_part2_tail_ok prog (off + copyDataMemProg.length) s1 b remFuel
          hrel2 (by omega) hpc1 hinv1 ⟨w1, rm1, rw1, ok1, mem1⟩
          (fun st' hpc' hinv' hpost' => hcont st' (by rw [seqProg_length]; omega) hinv' hpost')))

private theorem startupPhase0_branch_ok {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxMem : M ≤ maxMem)
    {b : Bool} (hbRej : M < 4 ∨ witBound M < wLen → b = false)
    {prog : List (WordInstr 16)} {off : ℕ} {st : WordState 16} {remFuel : ℕ}
    (hrel : RelocatesTo (seqProg
      (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      [.jz sRegOk 1 2, .reject]) prog off)
    (hlen : off + (seqProg
      (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      [.jz sRegOk 1 2, .reject]).length < prog.length)
    (hpc : st.pc = off)
    (hinv : WordStateInv M wLen maxW maxMem st)
    (hpre : st.width = targetW M ∧ st.mem = [] ∧ st.witHead = 0 ∧
      st.regs sRegW = targetW M ∧ st.regs sRegM = M ∧ st.regs sRegOk = (if 4 ≤ M then 1 else 0))
    (hcont : ∀ st', st'.pc = off + (seqProg
        (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
        [.jz sRegOk 1 2, .reject]).length →
      WordStateInv M wLen maxW maxMem st' →
      4 ≤ M ∧ wLen ≤ witBound M ∧ st'.width = targetW M ∧
      st'.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ∧
      st'.witHead = 1 ∧ st'.regs sRegM = M ∧ st'.regs sRegWLen = wLen ∧
      st'.regs sRegW = targetW M →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b
      (10200 + (M + 1) * 17 + (targetW M + 1) * 5000 + (witBound M + 2) * 7 + remFuel) := by
  have hrelL : RelocatesTo (seqProg copyDataMemProg
      (seqProg computeWitBoundProg scanWitBoundProg)) prog off :=
    relocatesTo_seq_left hrel
  let qOff := off +
    (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg)).length
  have hrelR : RelocatesTo ([.jz sRegOk 1 2, .reject] : List (WordInstr 16)) prog qOff :=
    relocatesTo_seq_right hrel
  have hlenAll : qOff + 2 < prog.length := by
    simpa [qOff, seqProg, List.length_append, Nat.add_assoc] using hlen
  refine haltsWith_mono (by dsimp only; omega)
    (startupPhase0_part2_ok (dataBits := dataBits) (witBits := witBits)
      (wLen := wLen) (maxW := maxW) hmaxMem prog off st b (10 + remFuel)
      hrelL (by omega) hpc hinv hpre
      (fun s1 hpc1 hinv1 ⟨hw1, hmem1, hwh1, hm1, hrw1, hok1, hwl1⟩ => ?_))
  have hWge := targetW_ge_3900 M
  have hW1 : 1 ≤ s1.width := by omega
  have hi0 := relocatesTo_at (ins := .jz sRegOk 1 2) hrelR (i := 0) (by simp) rfl
  have hi1 := relocatesTo_at (ins := .reject) hrelR (i := 1) (by simp) rfl
  simp only [shiftWordInstr] at hi0 hi1
  rw [Nat.add_zero] at hi0
  have hpc1' : s1.pc = qOff := hpc1
  by_cases hpass : 4 ≤ M ∧ wLen ≤ witBound M
  · have hokNz : s1.regs sRegOk ≠ 0 := by simp [hok1, hpass.1, hpass.2]
    have hstep0 : stepWordInstr prog dataBits M witBits wLen s1 =
        Sum.inr { s1 with pc := qOff + 2 } := by
      simp [stepWordInstr, hpc1', hi0, hW1, hokNz]
    let s2 : WordState 16 := { s1 with pc := qOff + 2 }
    have hinv2 : WordStateInv M wLen maxW maxMem s2 :=
      ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
        fun h => by dsimp only [s2] at h; omega⟩
    have hpc2 : s2.pc = off + (seqProg
        (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
        [.jz sRegOk 1 2, .reject]).length := by
      simp [s2, qOff, seqProg, List.length_append, Nat.add_assoc]
    have hct := hcont s2 hpc2 hinv2
      ⟨hpass.1, hpass.2, hw1, hmem1, hwh1, hm1, hwl1 hpass.2, hrw1⟩
    have c0 := haltsWith_step (ins := .jz sRegOk (qOff + 1) (qOff + 2)) (hpc1' ▸ hi0)
      ⟨hW1, by omega, by omega⟩ hstep0 ⟨hinv2.1, hinv2.2.1⟩ hct
    exact haltsWith_mono (by omega) c0
  · have hfail : M < 4 ∨ witBound M < wLen := by omega
    have hbF : b = false := hbRej hfail
    have hokZ : s1.regs sRegOk = 0 := by
      by_cases hw : wLen ≤ witBound M
      · have hm4 : ¬ (4 ≤ M) := fun h => hpass ⟨h, hw⟩
        simp [hok1, hw, hm4]
      · simp [hok1, hw]
    have hstep0 : stepWordInstr prog dataBits M witBits wLen s1 =
        Sum.inr { s1 with pc := qOff + 1 } := by
      simp [stepWordInstr, hpc1', hi0, hW1, hokZ]
    let s2 : WordState 16 := { s1 with pc := qOff + 1 }
    have hinv2 : WordStateInv M wLen maxW maxMem s2 :=
      ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.1, hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1,
        fun h => by dsimp only [s2] at h; omega⟩
    have hstep1 : stepWordInstr prog dataBits M witBits wLen s2 = Sum.inl false := by
      simp [stepWordInstr, s2, hi1]
    have c1 : HaltsWith prog dataBits M witBits wLen maxW maxMem s2 b (1 + remFuel) := by
      rw [hbF]
      exact haltsWith_mono (by omega : 1 ≤ 1 + remFuel)
        ⟨⟨.reject, hi1, trivial, by rw [hstep1]; trivial⟩, by simp [execWordExact, hstep1]⟩
    have c0 := haltsWith_step (ins := .jz sRegOk (qOff + 1) (qOff + 2)) (hpc1' ▸ hi0)
      ⟨hW1, by omega, by omega⟩ hstep0 ⟨hinv2.1, hinv2.2.1⟩ c1
    exact haltsWith_mono (by omega) c0

theorem startupPhase0_ok {dataBits : ℕ → Bool} {M : ℕ} {witBits : ℕ → Bool}
    {wLen maxW maxMem : ℕ} (hmaxW : targetW M ≤ maxW) (hmaxMem : M ≤ maxMem)
    {prog : List (WordInstr 16)} {off : ℕ} {st : WordState 16} {b : Bool} {remFuel : ℕ}
    (hrel : RelocatesTo startupPhase0Prog prog off)
    (hlen : off + startupPhase0Prog.length < prog.length)
    (hpc : st.pc = off)
    (hinv : WordStateInv M wLen maxW maxMem st)
    (hpre : st.width = 0 ∧ st.mem = [] ∧ st.witHead = 0)
    (hbRej : M < 4 ∨ witBound M < wLen → b = false)
    (hcont : ∀ st', st'.pc = off + startupPhase0Prog.length →
      WordStateInv M wLen maxW maxMem st' →
      4 ≤ M ∧ wLen ≤ witBound M ∧ st'.width = targetW M ∧
      st'.mem = List.ofFn (fun j : Fin M => if dataBits j.1 then 1 else 0) ∧
      st'.witHead = 1 ∧ st'.regs sRegM = M ∧ st'.regs sRegWLen = wLen ∧
      st'.regs sRegW = targetW M →
      HaltsWith prog dataBits M witBits wLen maxW maxMem st' b remFuel) :
    HaltsWith prog dataBits M witBits wLen maxW maxMem st b
      (10500 + (M + 2) * 30 + (targetW M + 1) * 5100 + (witBound M + 2) * 7 + remFuel) := by
  have hrelSeq : RelocatesTo (seqProg
      (seqProg scanDataLenProg
        (seqProg (growConstProg 20) (seqProg checkMGe4Prog growToTargetWProg)))
      (seqProg
        (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
        [.jz sRegOk 1 2, .reject]))
      prog off := hrel
  have hrel1 : RelocatesTo (seqProg scanDataLenProg
      (seqProg (growConstProg 20) (seqProg checkMGe4Prog growToTargetWProg))) prog off :=
    relocatesTo_seq_left hrelSeq
  let p2Off := off + (seqProg scanDataLenProg
    (seqProg (growConstProg 20) (seqProg checkMGe4Prog growToTargetWProg))).length
  have hrel2 : RelocatesTo (seqProg
      (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      [.jz sRegOk 1 2, .reject]) prog p2Off :=
    relocatesTo_seq_right hrelSeq
  have hlenAll : p2Off + (seqProg
      (seqProg copyDataMemProg (seqProg computeWitBoundProg scanWitBoundProg))
      [.jz sRegOk 1 2, .reject]).length < prog.length := by
    simpa [p2Off, startupPhase0Prog, seqProg, List.length_append, Nat.add_assoc] using hlen
  have hrun := startupPhase0_part1_ok (dataBits := dataBits) (M := M) (witBits := witBits)
    (wLen := wLen) (maxW := maxW) (maxMem := maxMem) hmaxW prog off st b
    (10200 + (M + 1) * 17 + (targetW M + 1) * 5000 + (witBound M + 2) * 7 + remFuel)
    hrel1 (by omega) hpc hinv hpre
    (fun s1 hpc1 hinv1 hpost1 => by
      refine startupPhase0_branch_ok hmaxMem hbRej hrel2 hlenAll hpc1 hinv1 hpost1
        (fun st' hpc' hinv' hpost' => hcont st' (by
          simpa [p2Off, startupPhase0Prog, seqProg, List.length_append, Nat.add_assoc] using hpc')
          hinv' hpost'))
  exact haltsWith_mono (by dsimp only; omega) hrun

end StartupPhase0

end Superlinear.ComputationBridge.WordRAM
