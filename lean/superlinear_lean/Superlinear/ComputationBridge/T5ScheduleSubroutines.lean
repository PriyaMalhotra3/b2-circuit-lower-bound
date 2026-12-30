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

public import Superlinear.ComputationBridge.T5ScheduleSubP2
public import Superlinear.ComputationBridge.T5ScheduleSubP3
public import Superlinear.ComputationBridge.T5ScheduleSubP4

@[expose] public section

namespace Superlinear.ComputationBridge.T5ScheduleSubroutines

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines

section BuildQStepCircuit

attribute [local irreducible] qbP2Pure qbP3Pure qbP4Pure in
theorem buildQStepCircuit_execOk {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (buildQStepCircuitCode offs) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          QBuildQStepPre cfg args ∧
          s.mem.length + qbBuildMem (args.getD 0 0) + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + qbBuildMem (args.getD 0 0) ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ QBuildQStepPost cfg s.mem s'.mem args res)
        (fun _ => qbBuildTime (args.getD 0 0)) := by
  intro Mut args vs r cs
  let bodyMem : List ℕ → ℕ := fun a => qbBuildBodyMem (a.getD 0 0)
  let bodyTime : List ℕ → ℕ := fun a => qbBuildBodyTime (a.getD 0 0)
  intro code hext off ms b remFuel hc hrel hlen hpc ⟨hok, hp, hmm⟩ hcont
  refine miniMutExecBlockOk_frameSubBody_mem_at (lib := lib) (nArgs := 1) (K := 56)
    bodyMem bodyTime (body := buildQStepCircuitBody offs) (cfg := cfg)
    (dataBits := dataBits) (witBits := witBits)
    (MutOf := fun _ _ => False) (PreMem := fun _ a => QBuildQStepPre cfg a)
    (PostMem := fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r') (by decide)
    (fun _ _ ⟨k, ha, _⟩ => by rw [ha]; rfl) ?_
    Mut args vs r cs hext hc hrel hlen hpc ⟨hok, fun _ h => h.elim, hp, hmm⟩ hcont
  intro Mut' args' vs' cs' fp orig s0 _ hfpMin hOrig hfpS0 hMutB _ hfrOrig hpre code' hext' off'
    ms' b' rem hc' hrel' hlen' hpc' ⟨hmsEq, hf0, hmm0⟩ hcont'
  subst ms'
  rcases hpre with ⟨k, rfl, hkW⟩
  have hs0Max : s0.mem.length + qbBuildBodyMem k ≤ cfg.maxMem := by
    have := hf0.2.1.1
    dsimp only [bodyMem, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hmm0
    omega
  have hOrigLe : orig.mem.length ≤ s0.mem.length := hfrOrig.1
  have hP0 : MiniStateOk lib _ cfg dataBits witBits _ _ _ :=
    qbP0_execOk (lib := lib) (cfg := cfg) (OuterMut := Mut') (dataBits := dataBits)
    (witBits := witBits) (fp := fp) (k := k) (s0 := s0) (vs := vs') (cs := cs')
    hkW hfpMin hOrig hfpS0 hMutB hs0Max
  have hP1to4 : MiniStateOk lib (qbSeqs [qbP1Body offs, qbP2Body offs, qbP3Body offs,
        qbP4Body offs]) cfg dataBits witBits
      (fun s => ∃ bPtr gatesPtr, QBState0 cfg Mut' dataBits witBits fp k bPtr gatesPtr
        (8192 * (k + 2) ^ 3) s0 vs' cs' (24576 * (k + 2) ^ 3 + 1800 * (k + 2) + 800) s)
      (fun s' => ∃ res, MiniMachineOk cfg Mut' dataBits witBits s' (res ++ vs') cs' ∧
        MemFrame cfg.M (fun a => False ∨ (fp ≤ a ∧ a < fp + 56)) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + qbBuildBodyMem k ∧
        QBuildQStepPost cfg orig.mem s'.mem [k] res)
      (24500 * (k + 2) ^ 3 + 584300 * (k + 2) ^ 2 + 682400 * (k + 2) + 143400) := by
    intro c' he' o' ms1 b1 rem1 hc1 hr1 hl1 hp1 ⟨bPtr, gatesPtr, hs0⟩ hcont1
    exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
      (fun _ h => h) (fun _ h => h) (by linarith only [])
      (miniStateOk_seq (qbP1_execOk offs hSpec hs0Max) (miniStateOk_seq
        (qbP2_execOk offs hSpec hs0Max) (miniStateOk_seq (qbP3_execOk offs hSpec hs0Max)
          (qbP4_execOk offs hSpec hOrigLe hMutB hs0Max)))))
      he' hc1 hr1 hl1 hp1 hs0 hcont1
  exact (miniStateOk_mono (dataBits := dataBits) (witBits := witBits)
    (fun _ h => h) (fun _ h => h) (c' := bodyTime [k])
    (by
      dsimp only [bodyTime, qbBuildBodyTime, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hsq : (k + 2) ^ 2 ≤ (k + 2) ^ 3 := by
        calc (k + 2) ^ 2 = (k + 2) ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ (k + 2) ^ 2 * (k + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = (k + 2) ^ 3 := by ring
      linarith only [qb_k2_le_cube k, hsq])
    (miniStateOk_seq hP0 hP1to4)) hext' hc' hrel' hlen' hpc' hf0 hcont'

theorem buildQStepCircuit_spec {lib : List MiniInstr} (offs : QBuildOffsets)
    {cfg : MiniCfg} {dataBits witBits : ℕ → Bool} {entryOff : ℕ}
    (hSpec : QBuildSpecs lib offs cfg dataBits witBits)
    (hLen : entryOff + (buildQStepCircuitCode offs).length + 1 ≤ lib.length)
    (hRel : MiniRelocatesTo (buildQStepCircuitCode offs ++ [⟨.ret, 0⟩]) lib entryOff) :
    MiniSubSpec (buildQStepCircuitCode offs) lib entryOff cfg dataBits witBits
      (fun _ a => QBuildQStepPre cfg a)
      (fun m0 a m' r' => QBuildQStepPost cfg m0 m' a r')
      (fun a => qbBuildMem (a.getD 0 0))
      (fun a => qbBuildTime (a.getD 0 0)) :=
  miniSubSpec_of_execBlockOk _ _ _ _ hLen hRel (buildQStepCircuit_execOk offs hSpec)


end BuildQStepCircuit

end Superlinear.ComputationBridge.T5ScheduleSubroutines
