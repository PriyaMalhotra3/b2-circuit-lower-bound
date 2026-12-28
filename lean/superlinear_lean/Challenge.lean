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

public import Superlinear.Spec
public import Superlinear.Interfaces

/-!
# Trusted Specifications for Stage 3 Unconditional NP Lower Bound

All theorem specifications audited by `comparator_test` against `Superlinear.*`:
- `main_contradiction_from_bridges` (verified NOW in `Superlinear.MainTheorem`)
- Individual Stage-3 bridge specifications (enabled sequentially as provers close them)
- `np_superlinear_b2_lower_bound` (ultimate unconditional headline theorem)
-/

@[expose] public section

namespace Superlinear

/-- Top-level conditional assembly: all six Stage-3 bridges imply the superlinear `B_2` lower
bound for `L_NP`. -/
theorem main_contradiction_from_bridges
    (L : ComputationLangs)
    (hGeom : GeometryBridgeProp)
    (hWalks : WalksBridgeProp)
    (hCompDiag : CompressionDiagBridgeProp L)
    (hTrans : TransferBridgeProp L)
    (hProg : ProgramsFitInLProp L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) := by
  sorry

/-- Ultimate unconditional headline theorem: explicit NP language `L_NP` requires strictly more
than `(1 / 10) N √(log₂ N)` `B_2` gates for all sufficiently large `N`. -/
theorem np_superlinear_b2_lower_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) := by
  sorry

end Superlinear
