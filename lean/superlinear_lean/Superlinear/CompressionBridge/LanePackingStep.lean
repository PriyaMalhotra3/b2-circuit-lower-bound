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

public import Superlinear.CompressionBridge.LanePackingEnergy
public import Superlinear.CompressionBridge.LaneBlockCompression

/-!
# The Lane Packing Step as a Prop-Shaped Step (`compression.md §§4–5`)

* `LanePackSetup.ofShape`: packing setup of a graph of degree `2^m` with `lanePackBits m + L''`
  lane bits (greedy base coloring, good tag offsets).
* `LanePackSetup.packStepResult`: the exact `(18)` packing step
  `S.closedValue = ∑ ι, (packedLane ι).closedValue`.
* `packShapedStep m L'' R_fn`: degree `2^m`, `lanePackBits m + L''` lane bits ↦ degree
  `lanePackDPrime m`, `L''` lane bits; `ρ = 126/127`, `c = lanePackErr m C₀`, `κ = K = 4d^2`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Lane bits consumed by one packing step at degree `2^m`: `k + m + log₂ J` with `k = m + 2`. -/
def lanePackBits (m : ℕ) : ℕ := (m + 2) + m + Nat.log 2 (lanePackJ (2 ^ m))

namespace LanePackSetup

/-- Packing setup with a chosen greedy coloring and offsets `φ = 0` (before choosing `φ`). -/
noncomputable def ofShape₀ (G : LaneBaseGraph) {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') : LanePackSetup G where
  m := m
  hd := hd
  L' := L''
  hL := hL
  col := Classical.choose (exists_laneCol G hd)
  col_ne := (Classical.choose_spec (exists_laneCol G hd)).1
  col_adj := (Classical.choose_spec (exists_laneCol G hd)).2
  phi := fun _ => 0

/-- Packing setup of a graph of degree `2^m` with `lanePackBits m + L''` lane bits: greedy
coloring and good tag offsets (`compression.md §4`). -/
noncomputable def ofShape (G : LaneBaseGraph) {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') : LanePackSetup G :=
  { ofShape₀ G hd hL with phi := (ofShape₀ G hd hL).goodPhi }

lemma phiGood_ofShape (G : LaneBaseGraph) {m L'' : ℕ} (hd : G.d = 2 ^ m)
    (hL : G.L = lanePackBits m + L'') : (ofShape G hd hL).PhiGood :=
  (ofShape₀ G hd hL).phiGood_goodPhi

variable {G : LaneBaseGraph} (P : LanePackSetup G)

variable {C₀ : ℝ}
  (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)

/-- The exact `(18)` lane packing step (`compression.md §§4–5`). -/
noncomputable def packStepResult (hφ : P.PhiGood) (S : LaneState G) : LaneStepResult S where
  Idx := P.PackIdx R_fn S
  graph ι := P.packedGraph hφ (P.chooseLayout R_fn S ι)
  state ι := P.packedLane R_fn hφ P.roleCounts S ι
  exact := (P.closedValue_eq_sum_packedFG R_fn S).trans
    (Finset.sum_congr rfl fun ι _ => (P.closedValue_packedLane R_fn hφ P.roleCounts S ι).symm)

end LanePackSetup

/-- The lane packing step as a Prop-shaped step: degree `2^m` with `lanePackBits m + L''` lane
bits ↦ degree `lanePackDPrime m` with `L''` lane bits; `ρ = 126/127`, `c = lanePackErr m C₀`,
`κ = lanePackBigK (2^m)` (`compression.md §5`). -/
noncomputable def packShapedStep (m L'' : ℕ) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀) :
    PShapedStep (fun G => G.d = 2 ^ m ∧ G.L = lanePackBits m + L'')
      (fun G => G.d = lanePackDPrime m ∧ G.L = L'') where
  step G hG S := (LanePackSetup.ofShape G hG.down.1 hG.down.2).packStepResult R_fn
    (LanePackSetup.phiGood_ofShape G hG.down.1 hG.down.2) S
  next _ _ _ _ := ⟨⟨rfl, rfl⟩⟩
  ρ := 126 / 127
  c := lanePackErr m C₀
  κ := lanePackBigK (2 ^ m)
  energy G hG S ι :=
    (LanePackSetup.ofShape G hG.down.1 hG.down.2).packedLane_Lc_le_sq R_fn
      (LanePackSetup.phiGood_ofShape G hG.down.1 hG.down.2) _ S ι
  pos G hG S ι := by
    rw [mul_comm]
    exact ((LanePackSetup.ofShape G hG.down.1 hG.down.2).numPos_eq_packed
      (LanePackSetup.phiGood_ofShape G hG.down.1 hG.down.2)
      (LanePackSetup.ofShape G hG.down.1 hG.down.2).roleCounts _).symm

end Superlinear.CompressionBridge
