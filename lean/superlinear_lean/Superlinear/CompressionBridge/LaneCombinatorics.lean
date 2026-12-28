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

public import Superlinear.CompressionBridge.S1S7TensorCompression

/-!
# Lane Packing Combinatorics (`compression.md §4`)

Parameters `k, K = 4 d^2, Q = 3K/4, J`, thick/thin position types, bundle and host counts,
and tag offsets for the lane packing step.

All statements are standalone: they only use abstract `Fin` indices, finsets and `F_2` vectors.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ## Parameters -/

/-- `compression.md` §4: `k = ⌈log₂(2d + 2)⌉`. -/
def lanePackK (d : ℕ) : ℕ := Nat.clog 2 (2 * d + 2)

/-- `compression.md` §4: `K = 2^k d`. -/
def lanePackBigK (d : ℕ) : ℕ := 2 ^ lanePackK d * d

/-- `compression.md` §4: `Q = 3K/4`. -/
def lanePackQ (d : ℕ) : ℕ := 3 * lanePackBigK d / 4

/-- `compression.md` §4: number of excluded tag values `2d((d+1) + (d+1)^2)`. -/
def lanePackTagBound (d : ℕ) : ℕ := 2 * d * ((d + 1) + (d + 1) ^ 2)

/-- `compression.md` §4: `J`, the least power of `2` strictly greater than
`2d((d+1) + (d+1)^2)`. -/
def lanePackJ (d : ℕ) : ℕ := 2 ^ Nat.clog 2 (lanePackTagBound d + 1)

/-- `2d + 1 < 2^k`, so `2d + 1` distinct nonzero `k`-bit color vectors exist. -/
theorem lanePackK_spec (d : ℕ) : 2 * d + 1 < 2 ^ lanePackK d := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 2)
  unfold lanePackK
  omega

/-- For `d = 2^m`, `k = m + 2`. -/
theorem lanePackK_eq (m : ℕ) : lanePackK (2 ^ m) = m + 2 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : (2 : ℕ) ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
  have h3 : (2 : ℕ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  unfold lanePackK
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by rw [h2]; omega)
  · have : m + 1 < Nat.clog 2 (2 * 2 ^ m + 2) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by rw [h3]; omega)
    omega

/-- For `d = 2^m`, `2^k = 4d`. -/
theorem two_pow_lanePackK (m : ℕ) : 2 ^ lanePackK (2 ^ m) = 4 * 2 ^ m := by
  rw [lanePackK_eq, pow_add]
  ring

/-- For `d = 2^m`, `K = 4 d^2`. -/
theorem lanePackBigK_eq (m : ℕ) : lanePackBigK (2 ^ m) = 4 * (2 ^ m) ^ 2 := by
  unfold lanePackBigK
  rw [two_pow_lanePackK]
  ring

/-- For `d = 2^m`, `Q = 3 d^2`. -/
theorem lanePackQ_eq (m : ℕ) : lanePackQ (2 ^ m) = 3 * (2 ^ m) ^ 2 := by
  unfold lanePackQ
  rw [lanePackBigK_eq, show 3 * (4 * (2 ^ m) ^ 2) = 3 * (2 ^ m) ^ 2 * 4 by ring,
    Nat.mul_div_cancel _ (by norm_num)]

/-- For `d = 2^m`, `K / 4 = d^2`. -/
theorem lanePackBigK_div_four (m : ℕ) : lanePackBigK (2 ^ m) / 4 = (2 ^ m) ^ 2 := by
  rw [lanePackBigK_eq, mul_comm, Nat.mul_div_cancel _ (by norm_num)]

/-- For `d = 2^m`, `K / 2 = 2 d^2`. -/
theorem lanePackBigK_div_two (m : ℕ) : lanePackBigK (2 ^ m) / 2 = 2 * (2 ^ m) ^ 2 := by
  rw [lanePackBigK_eq, show 4 * (2 ^ m) ^ 2 = 2 * (2 ^ m) ^ 2 * 2 by ring,
    Nat.mul_div_cancel _ (by norm_num)]

/-- For `d = 2^m`, `Q = 3 (K / 4)`. -/
theorem lanePackQ_eq_three_mul_quarter (m : ℕ) :
    lanePackQ (2 ^ m) = 3 * (lanePackBigK (2 ^ m) / 4) := by
  rw [lanePackQ_eq, lanePackBigK_div_four]

/-- Outgoing thin domains of a bundle: `d 2^(k-1) = K/2`. -/
theorem lanePack_out_domains (m : ℕ) :
    2 ^ m * 2 ^ (lanePackK (2 ^ m) - 1) = lanePackBigK (2 ^ m) / 2 := by
  rw [lanePackBigK_div_two, lanePackK_eq, show m + 2 - 1 = m + 1 by omega]
  ring

/-- Incoming thick-source domains of a bundle: `d 2^(k-2) = K/4`. -/
theorem lanePack_in_domains (m : ℕ) :
    2 ^ m * 2 ^ (lanePackK (2 ^ m) - 2) = lanePackBigK (2 ^ m) / 4 := by
  rw [lanePackBigK_div_four, lanePackK_eq, show m + 2 - 2 = m by omega]
  ring

/-- Each bundle carries exactly `Q` domains: `d 2^(k-1) + d 2^(k-2) = Q`. -/
theorem lanePack_bundle_domains (m : ℕ) :
    2 ^ m * 2 ^ (lanePackK (2 ^ m) - 1) + 2 ^ m * 2 ^ (lanePackK (2 ^ m) - 2) =
      lanePackQ (2 ^ m) := by
  rw [lanePackK_eq, lanePackQ_eq, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega]
  ring

/-- Host role count for `D^*`: `d K/2 + d K/4 = d Q`. -/
theorem lanePack_host_role_count (m : ℕ) :
    2 ^ m * (lanePackBigK (2 ^ m) / 2) + 2 ^ m * (lanePackBigK (2 ^ m) / 4) =
      2 ^ m * lanePackQ (2 ^ m) := by
  rw [lanePackBigK_div_two, lanePackBigK_div_four, lanePackQ_eq]
  ring

/-- `2d((d+1) + (d+1)^2) < J`. -/
theorem lanePackJ_gt (d : ℕ) : lanePackTagBound d < lanePackJ d :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)

/-- `J` is a power of `2`. -/
theorem lanePackJ_isPow (d : ℕ) : ∃ j : ℕ, lanePackJ d = 2 ^ j :=
  ⟨_, rfl⟩

/-- `J` is the least power of `2` exceeding `2d((d+1) + (d+1)^2)`. -/
theorem lanePackJ_least (d j : ℕ) (h : lanePackTagBound d < 2 ^ j) :
    lanePackJ d ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt h))

/-- `log₂ J` is the exponent of `J`. -/
theorem lanePackJ_log (d : ℕ) :
    Nat.log 2 (lanePackJ d) = Nat.clog 2 (lanePackTagBound d + 1) :=
  Nat.log_pow (by norm_num) _

/-! ## Thick/thin equidistribution -/

/-- Arithmetic helper: `4 c = 2^k` forces `c = 2^(k-2)`. -/
theorem eq_two_pow_sub_two_of_four_mul {c k : ℕ} (h : 4 * c = 2 ^ k) : c = 2 ^ (k - 2) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [pow_zero] at h
      omega
    · rw [pow_one] at h
      omega
  · have h4 : (2 : ℕ) ^ k = 2 ^ (k - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hk]
    omega

/-- `compression.md` §4: for distinct nonzero tests `a₁, a₂` and any translation `τ`, each of
the four thick/thin type pairs `(a₁·U, a₂·(U+τ)) = (b₁, b₂)` occurs for exactly `2^(k-2)`
vectors `U`. -/
theorem lane_type_pair_count {k : ℕ} (a₁ a₂ τ : Fin k → ZMod 2)
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hne : a₁ ≠ a₂) (b₁ b₂ : ZMod 2) :
    (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
      (∑ i : Fin k, a₁ i * u i = b₁) ∧
      (∑ i : Fin k, a₂ i * (u i + τ i) = b₂))).card = 2 ^ (k - 2) :=
  eq_two_pow_sub_two_of_four_mul (f2_thick_thin_split a₁ a₂ τ h1 h2 hne b₁ b₂)

/-! ## Greedy coloring by nonzero `k`-bit vectors -/

/-- `compression.md` §4: greedy coloring of a simple graph of degree `≤ 2d` by nonzero
`k`-bit vectors, distinct on adjacent vertices, whenever `2d + 1 < 2^k`. -/
theorem lane_greedy_color_vectors {n d k : ℕ} (adj : Fin n → Finset (Fin n))
    (hirr : ∀ x : Fin n, x ∉ adj x) (hsym : ∀ x y : Fin n, y ∈ adj x → x ∈ adj y)
    (hdeg : ∀ x : Fin n, (adj x).card ≤ 2 * d) (hk : 2 * d + 1 < 2 ^ k) :
    ∃ col : Fin n → (Fin k → ZMod 2),
      (∀ x : Fin n, col x ≠ 0) ∧ (∀ x y : Fin n, y ∈ adj x → col x ≠ col y) := by
  classical
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp [ZMod.card]
  have hS : ∀ S : Finset (Fin n), ∃ col : Fin n → (Fin k → ZMod 2),
      (∀ x : Fin n, col x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, y ∈ adj x → col x ≠ col y) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card (by omega)
        (0 : Fin k → ZMod 2)
      exact ⟨fun _ => v, fun _ => hv, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert x S hx ih =>
      obtain ⟨col, hnz, hcol⟩ := ih
      let forb : Finset (Fin k → ZMod 2) := insert 0 ((adj x).image col)
      have hforb : forb.card < 2 ^ k := by
        have hi : ((adj x).image col).card ≤ (adj x).card := Finset.card_image_le
        have hd := hdeg x
        have hins : forb.card ≤ ((adj x).image col).card + 1 := Finset.card_insert_le _ _
        omega
      obtain ⟨c, hc⟩ : ∃ c, c ∉ forb := by
        by_contra hall
        have hsub : (Finset.univ : Finset (Fin k → ZMod 2)) ⊆ forb := fun c _ => by
          by_contra hcf
          exact hall ⟨c, hcf⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, hcard] at this
        omega
      have hc0 : c ≠ 0 := fun h => hc (h ▸ Finset.mem_insert_self _ _)
      have hcadj : ∀ y ∈ adj x, col y ≠ c := fun y hy h =>
        hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy, h⟩))
      refine ⟨Function.update col x c, ?_, ?_⟩
      · intro z
        by_cases hz : z = x
        · rw [hz, Function.update_self]
          exact hc0
        · rw [Function.update_of_ne hz]
          exact hnz z
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd hab (hirr _)
        · have hne : b ≠ a := fun h => hx (h ▸ hbS)
          rw [Function.update_self, Function.update_of_ne hne]
          exact fun h => hcadj b hab h.symm
        · have hne : a ≠ b := fun h => hx (h ▸ haS)
          rw [Function.update_of_ne hne, Function.update_self]
          exact hcadj a (hsym a b hab)
        · have hna : a ≠ x := fun h => hx (h ▸ haS)
          have hnb : b ≠ x := fun h => hx (h ▸ hbS)
          rw [Function.update_of_ne hna, Function.update_of_ne hnb]
          exact hcol a haS b hbS hab
  obtain ⟨col, hnz, hcol⟩ := hS Finset.univ
  exact ⟨col, hnz, fun x y hxy => hcol x (Finset.mem_univ _) y (Finset.mem_univ _) hxy⟩

/-- The coloring with `k = lanePackK d` bits (`2d + 1 < 2^k` holds automatically). -/
theorem lane_color_vectors_packK {n d : ℕ} (adj : Fin n → Finset (Fin n))
    (hirr : ∀ x : Fin n, x ∉ adj x) (hsym : ∀ x y : Fin n, y ∈ adj x → x ∈ adj y)
    (hdeg : ∀ x : Fin n, (adj x).card ≤ 2 * d) :
    ∃ col : Fin n → (Fin (lanePackK d) → ZMod 2),
      (∀ x : Fin n, col x ≠ 0) ∧ (∀ x y : Fin n, y ∈ adj x → col x ≠ col y) :=
  lane_greedy_color_vectors adj hirr hsym hdeg (lanePackK_spec d)

/-- `compression.md` §4: on any arc `x → y` of the colored base graph, each thick/thin type
pair occurs for exactly `2^(k-2)` source vectors `U`, for any translation `τ`. -/
theorem lane_arc_type_pair_count {n k : ℕ} (adj : Fin n → Finset (Fin n))
    (col : Fin n → (Fin k → ZMod 2)) (hnz : ∀ x : Fin n, col x ≠ 0)
    (hcol : ∀ x y : Fin n, y ∈ adj x → col x ≠ col y)
    {x y : Fin n} (hxy : y ∈ adj x) (τ : Fin k → ZMod 2) (b₁ b₂ : ZMod 2) :
    (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
      (∑ i : Fin k, col x i * u i = b₁) ∧
      (∑ i : Fin k, col y i * (u i + τ i) = b₂))).card = 2 ^ (k - 2) :=
  lane_type_pair_count (col x) (col y) τ (hnz x) (hnz y) (hcol x y hxy) b₁ b₂

/-! ## Tag offsets -/

/-- The tag space `F_2^{log₂ J}` of order `J`. -/
abbrev LaneTag (d : ℕ) : Type := Fin (Nat.log 2 (lanePackJ d)) → ZMod 2

/-- `|Tag| = J`. -/
theorem laneTag_card (d : ℕ) : Fintype.card (LaneTag d) = lanePackJ d := by
  have h : Fintype.card (LaneTag d) = 2 ^ Nat.log 2 (lanePackJ d) := by
    simp [LaneTag, ZMod.card]
  rw [h, lanePackJ_log]
  rfl

/-- `compression.md` §4: tag offsets `phi_x ∈ Tag` avoiding the self conflicts
(`≤ 2d(d+1)` values) and pairwise conflicts (`≤ (d+1)^2` values per neighbor) exist. -/
theorem lane_tag_offsets {n d : ℕ}
    (nbrs : Fin n → Finset (Fin n)) (hirr : ∀ x : Fin n, x ∉ nbrs x)
    (hsym : ∀ x y : Fin n, y ∈ nbrs x → x ∈ nbrs y)
    (selfForb : Fin n → Finset (LaneTag d))
    (pairForb : Fin n → Fin n → Finset (LaneTag d))
    (hpairsym : ∀ x y : Fin n, pairForb x y = pairForb y x)
    (hdeg : ∀ x : Fin n, (nbrs x).card ≤ 2 * d)
    (hself : ∀ x : Fin n, (selfForb x).card ≤ 2 * d * (d + 1))
    (hpair : ∀ x y : Fin n, (pairForb x y).card ≤ (d + 1) ^ 2) :
    ∃ phi : Fin n → LaneTag d,
      (∀ x : Fin n, phi x ∉ selfForb x) ∧
      (∀ x y : Fin n, y ∈ nbrs x → phi x + phi y ∉ pairForb x y) :=
  greedy_tag_offsets nbrs hirr hsym selfForb pairForb hpairsym hdeg hself hpair
    (by rw [laneTag_card]; exact lanePackJ_gt d)

end Superlinear.CompressionBridge
