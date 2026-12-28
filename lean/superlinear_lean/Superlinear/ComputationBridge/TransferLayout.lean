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

public import Superlinear.ComputationBridge.TransferSpec
public import Superlinear.ComputationBridge.MiniLib

/-!
# Shared Heap Layout Contracts for the `transferVerifies` MiniVM Implementation

* `TVParams.slot`: slot `i` of the `tvSlots = 28`-word parameter record (declaration order of
  `TVParams` fields).
* `TVParamsMemOk cfg mem P p`: `mem[P .. P + 28)` stores `p` (read-only for all callees).
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferSpec

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib

/-- Number of words in the parameter record. -/
def tvSlots : ℕ := 28

/-- Slot layout of `TVParams` (declaration order). -/
def TVParams.slot (p : TVParams) : ℕ → ℕ
  | 0 => p.n
  | 1 => p.k
  | 2 => p.L
  | 3 => p.m
  | 4 => p.lQ
  | 5 => p.cfgBits
  | 6 => p.lHalf
  | 7 => p.b
  | 8 => p.a
  | 9 => p.J
  | 10 => p.D
  | 11 => p.hIdx
  | 12 => p.wT
  | 13 => p.wH
  | 14 => p.tblEntries
  | 15 => p.jBlkBits
  | 16 => p.tPosBits
  | 17 => p.rPrefLen
  | 18 => p.logQ
  | 19 => p.Q
  | 20 => p.T
  | 21 => p.densBits
  | 22 => p.trialBits
  | 23 => p.recBits
  | 24 => p.irred
  | 25 => p.irredQ
  | 26 => p.jReqBits
  | 27 => p.coordBits
  | _ => 0

/-- Heap invariant: `mem[P .. P + tvSlots)` stores the parameter record `p`. -/
def TVParamsMemOk (cfg : MiniCfg) (mem : List ℕ) (P : ℕ) (p : TVParams) : Prop :=
  P + tvSlots < 2 ^ cfg.W ∧
  ∀ i, i < tvSlots → P + i < mem.length ∧ P + i ≠ cfg.M ∧ mem.getD (P + i) 0 = p.slot i

theorem tvParamsMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState} {P : ℕ}
    {p : TVParams} (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ x, x < s1.mem.length → ¬ Mut x)
    (hm : TVParamsMemOk cfg s1.mem P p) : TVParamsMemOk cfg s2.mem P p := by
  refine ⟨hm.1, fun i hi => ?_⟩
  obtain ⟨hlt, hne, hv⟩ := hm.2 i hi
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne, ?_⟩
  rw [List.getD_eq_getElem?_getD, hfr.2 _ hlt (hdisj _ hlt) hne, ← List.getD_eq_getElem?_getD]
  exact hv

theorem tvParamsMemOk_frameFalse {cfg : MiniCfg} {s1 s2 : MiniState} {P : ℕ} {p : TVParams}
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2)
    (hm : TVParamsMemOk cfg s1.mem P p) : TVParamsMemOk cfg s2.mem P p :=
  tvParamsMemOk_frame hfr (fun _ _ h => h) hm

theorem tvParamsMemOk_get {cfg : MiniCfg} {mem : List ℕ} {P : ℕ} {p : TVParams}
    (hm : TVParamsMemOk cfg mem P p) {i : ℕ} (hi : i < tvSlots) :
    mem.getD (P + i) 0 = p.slot i :=
  (hm.2 i hi).2.2

end Superlinear.ComputationBridge.TransferSpec
