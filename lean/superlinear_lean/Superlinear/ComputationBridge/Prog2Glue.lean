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

public import Superlinear.ComputationBridge.MiniEntry
public import Superlinear.ComputationBridge.Prog2Reduction

/-!
# Program 2 Glue: from a `transferVerifies` Subroutine to `TransferProg2SimHyp`

`TransferSubImpl` packages a linked `MiniVM` library rooted at `MiniEntry.mainTrampoline`
together with a zero-argument subroutine at `off` returning `[if transferVerifies M x w then 1
else 0]` within polynomial memory `(M + 2) ^ cm` and time `(M + 2) ^ ct`.

`transferProg2SimHyp_of_subImpl` turns any such implementation into
`TransferProg2SimHyp computationLangs` via `MiniEntry.miniHaltsWith_mainProgram` (whole-program
execution from `miniInitState`) and `Prog2Reduction.transferProg2SimHyp_of_miniSpec`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.Prog2Glue

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.WordRAM
open Superlinear.ComputationBridge.MiniCEK Superlinear.ComputationBridge.MiniLib
open Superlinear.ComputationBridge.MiniEntry Superlinear.ComputationBridge.Prog2Reduction

/-- A linked `MiniVM` implementation of `transferVerifies` as a zero-argument subroutine. -/
structure TransferSubImpl where
  lib : List MiniInstr
  sub : List MiniInstr
  off : ℕ
  root : CodeExtends mainTrampoline lib
  M₀ : ℕ
  cm : ℕ
  ct : ℕ
  hcm : cm ≤ 1199
  hct : ct ≤ 4999
  spec : ∀ (cfg : MiniCfg) (x : Fin cfg.M → Bool) (w : List Bool),
    M₀ ≤ cfg.M → cfg.W = targetW cfg.M → cfg.wLen = w.length → w.length ≤ witBound cfg.M →
    MiniSubSpec sub lib off cfg (finDataBits x) (listWitBits w)
      (fun _ args => args = [])
      (fun _ _ _ res => res = [if transferVerifies cfg.M x w then 1 else 0])
      (fun _ => (cfg.M + 2) ^ cm) (fun _ => (cfg.M + 2) ^ ct)

/-- The whole Program 2 bytecode for an implementation. -/
def TransferSubImpl.code (I : TransferSubImpl) : List MiniInstr :=
  mainProgram I.lib [⟨.call, I.off⟩]

theorem pow_add_le_pow_succ {A c k : ℕ} (hA : c + 1 ≤ A) : A ^ k + c ≤ A ^ (k + 1) := by
  have h1 : 1 ≤ A ^ k := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]
  have h2 : A ^ k * (c + 1) ≤ A ^ k * A := Nat.mul_le_mul_left _ hA
  have h3 : A ^ k * (c + 1) = A ^ k * c + A ^ k := by rw [Nat.mul_succ]
  have h4 : c ≤ A ^ k * c := Nat.le_mul_of_pos_left c h1
  omega

theorem lt_two_pow_of_le_base {v A W k : ℕ} (hk : 2 ≤ k) (hA : 2 ≤ A) (hv : v ≤ A)
    (hpw : A ^ k ≤ 2 ^ W) : v < 2 ^ W := by
  have h3 : A ^ 1 < A ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Nat.pow_one] at h3
  omega

theorem lt_two_pow_targetW_of_le {M v : ℕ} (hv : v ≤ M + 2) : v < 2 ^ targetW M :=
  lt_two_pow_of_le_base (A := M + 2) (W := targetW M) (k := 1300) (by decide) (by omega) hv
    (pow_targetW_ge M)

theorem transferMiniSpec_of_subImpl (I : TransferSubImpl) : TransferMiniSpec I.code := by
  refine ⟨I.M₀ + I.code.length + codeMaxImm I.code + 64, I.cm + 1, I.ct + 1,
    by have := I.hcm; omega, by have := I.hct; omega, ?_⟩
  intro M hM x w hw maxMem hmem hmaxW
  have hW5 : 5 ≤ targetW M := by have := targetW_ge_3900 M; omega
  have hM4 : 4 ≤ M := by omega
  have hMW : M < 2 ^ targetW M := lt_two_pow_targetW_of_le (by omega)
  have hA : 33 ≤ M + 2 := by omega
  have hcmP : (M + 2) ^ I.cm + 32 ≤ (M + 2) ^ (I.cm + 1) := pow_add_le_pow_succ (by omega)
  have hctP : (M + 2) ^ I.ct + 20 ≤ (M + 2) ^ (I.ct + 1) := pow_add_le_pow_succ (by omega)
  have hWLW : w.length < 2 ^ targetW M := by omega
  have hCLW : I.code.length + 1 < 2 ^ targetW M := by omega
  let cfg : MiniCfg :=
    { W := targetW M, maxMem := maxMem, M := M, wLen := w.length, codeLen := I.code.length,
      hW5 := hW5, hM4 := hM4, hMW := hMW, hWLW := hWLW, hMaxW := hmaxW, hCLW := hCLW }
  have hminAddr : cfg.minAddr = M + 2 + 2 * I.code.length + w.length := rfl
  have hcM : cfg.M = M := rfl
  have hcMax : cfg.maxMem = maxMem := rfl
  have hSub := I.spec cfg x w (by change I.M₀ ≤ M; omega) rfl rfl hw
  have hCall := @miniBlockOk_call _ _ _ _ _ _ (fun _ => False) _ _ _ _ hSub
    (fun _ _ _ _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp) [] [] []
  have hBlk : MiniExecBlockOk I.lib [⟨.call, I.off⟩] cfg (finDataBits x) (listWitBits w)
      (fun s => MiniMachineOk cfg (fun _ => False) (finDataBits x) (listWitBits w) s [] [] ∧
        s.mem.length = cfg.minAddr + 26)
      (fun _ s' => ∃ Mut : ℕ → Prop,
        MiniMachineOk cfg Mut (finDataBits x) (listWitBits w) s'
          [if transferVerifies M x w then 1 else 0] [] ∧
        s'.mem.length + 4 ≤ cfg.maxMem)
      (fun _ => (M + 2) ^ I.ct + 2) := by
    refine miniExecBlockOk_mono (fun s ⟨hok, hlen⟩ => ⟨hok, rfl, ?mem⟩) ?post
      (fun _ _ => le_rfl) hCall
    case mem =>
      rw [hlen, hminAddr, hcM, hcMax]; omega
    case post =>
      rintro s s' ⟨_, hlen⟩ ⟨res, hok', _, hlen', hres⟩
      refine ⟨fun _ => False, ?_, ?_⟩
      · rw [hres] at hok'; exact hok'
      · rw [hcMax]
        have hlen'' : s'.mem.length ≤ s.mem.length + (M + 2) ^ I.cm + 2 := hlen'
        rw [hlen, hminAddr] at hlen''
        omega
  have hImm : ∀ ins ∈ mainProgram I.lib [⟨.call, I.off⟩], ins.imm < 2 ^ cfg.W := by
    intro ins hins
    have h1 : ins.imm ≤ codeMaxImm I.code := imm_le_codeMaxImm I.code ins hins
    exact lt_two_pow_targetW_of_le (by omega)
  have hrun := miniHaltsWith_mainProgram (cfg := cfg) (b0 := transferVerifies M x w)
    I.root rfl hImm (by rw [hminAddr, hcMax]; omega) hBlk
  exact miniHaltsWith_mono (by omega) hrun

theorem transferProg2SimHyp_of_subImpl (I : TransferSubImpl) :
    TransferProg2SimHyp computationLangs :=
  transferProg2SimHyp_of_miniSpec (transferMiniSpec_of_subImpl I)

end Superlinear.ComputationBridge.Prog2Glue
