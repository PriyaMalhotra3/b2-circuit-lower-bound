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

public import Superlinear.WalksBridge.S3Barycenter
public import Superlinear.WalksBridge.S4Amplification

/-!
# Walks Bridge Assembly (`walks.md` §§1–4): `WalksBridgeProp`

Combines the shift-table `§3` log-Poincaré bound (`walks_s3_deg4_log_poincare`) with the `§4`
degree-4 amplification theorem (`comparison_family_of_deg4_log_poincare`, `A = 3 / 25`,
`8 * A = 24 / 25 < 1`) into an unconditional proof of `Superlinear.WalksBridgeProp`.
-/

@[expose] public section

namespace Superlinear.WalksBridge

/-- Complete `walks.md` §§1–4 bridge at `c_walk = 11 / 100` (`WalksBridgeProp`). -/
theorem walksBridgeProp_proved : WalksBridgeProp := by
  intro hG
  obtain ⟨k, t, b, hk, ht, hb, htb, hseq⟩ := walks_s3_deg4_log_poincare hG
  refine ⟨k, t, b, hk, ht, hb, htb, fun hB => ?_⟩
  exact comparison_family_of_deg4_log_poincare (3 / 25 : ℝ) (by norm_num) (by norm_num) (hseq hB)

end Superlinear.WalksBridge
