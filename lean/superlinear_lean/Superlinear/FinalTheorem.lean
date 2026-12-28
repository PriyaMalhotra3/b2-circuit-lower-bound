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

public import Superlinear.MainTheorem
public import Superlinear.GeometryBridge.GeometryAssembly
public import Superlinear.WalksBridge.WalksAssembly
public import Superlinear.CompressionBridge.CompressionDiagWiring
public import Superlinear.ComputationBridge.TransferT4Bridge
public import Superlinear.ComputationBridge.Prog2Compiler

/-!
# Final Unconditional Superlinear `B_2` Circuit Lower Bound for `L_NP`

Instantiates `main_contradiction_from_bridges` with all five independently proved Stage-3
bridges (`geometryBridgeProp_proved`, `walksBridgeProp_proved`,
`compressionDiagBridgeProp_proved`, `transferBridgeProp_proved`, `programsFitInL_proved`) to
establish `Superlinear.np_superlinear_b2_lower_bound` unconditionally.
-/

@[expose] public section

namespace Superlinear

/-- Ultimate unconditional headline theorem: explicit NP language `L_NP` requires strictly more
than `(1 / 10) N √(log₂ N)` `B_2` gates for all sufficiently large `N`. -/
theorem np_superlinear_b2_lower_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) :=
  main_contradiction_from_bridges
    ComputationBridge.computationLangs
    GeometryBridge.geometryBridgeProp_proved
    WalksBridge.walksBridgeProp_proved
    CompressionBridge.compressionDiagBridgeProp_proved
    ComputationBridge.transferBridgeProp_proved
    ComputationBridge.programsFitInL_proved

end Superlinear
