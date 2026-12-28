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

public import Superlinear.CompressionBridge.CompressionDiagSubstPlanDef
public import Superlinear.CompressionBridge.CompressionDiagStepHelpersBase
public import Superlinear.CompressionBridge.CompressionDiagExecFG
public import Superlinear.CompressionBridge.CompressionDiagPackColor

/-!
# Compression-to-Diag `hBuildPackPlan` Part 1 (Pure Facts, Helpers, Phases 0–1b)

Pure index/layout characterizations for `canonPack` Move 5 (`canonPackSt5`), reusable
`MemStmt` execution and well-formedness helpers, heap layout and slot-clobber definitions,
and Phases 0–1b of `hBuildPackPlan` (header/init, `dotTbl`, and `cdTbl`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Pure Bit-Slicing, Parity, `nonTT`, `canonCD`, and `six_site_net` Facts -/

section PackPlanPure

/-- `lanePackJ (2 ^ m)` is at least `16`, and bounds `Q`, `2 ^ (m + 2)`, and `lanePackBits m`. -/
lemma packPlan_param_lt_J (m : ℕ) :
    16 ≤ lanePackJ (2 ^ m) ∧
    2 ^ m < lanePackJ (2 ^ m) ∧
    2 ^ (m + 2) < lanePackJ (2 ^ m) ∧
    lanePackQ (2 ^ m) < lanePackJ (2 ^ m) ∧
    lanePackBits m < lanePackJ (2 ^ m) ∧
    2 * m + 2 < lanePackJ (2 ^ m) ∧
    Nat.log 2 (lanePackJ (2 ^ m)) < lanePackJ (2 ^ m) := by
  have hgt := lanePackJ_gt (2 ^ m)
  have htb : lanePackTagBound (2 ^ m) =
      2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m := by
    unfold lanePackTagBound; ring
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hJpow := packColor_lanePackJ_eq_pow (2 ^ m)
  set jlog := Nat.log 2 (lanePackJ (2 ^ m))
  have h12 : 12 < lanePackJ (2 ^ m) := packColor_twelve_lt_lanePackJ m
  have hj4 : 4 ≤ jlog := by
    by_contra hlt
    have hle : jlog ≤ 3 := by omega
    have hp : 2 ^ jlog ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle
    rw [← hJpow] at hp
    omega
  have h16 : 16 ≤ lanePackJ (2 ^ m) := by
    rw [hJpow]
    exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hj4)
  have h2m2 : 2 ^ (m + 2) < lanePackJ (2 ^ m) := packColor_two_pow_add_two_lt_lanePackJ m
  have h2m : 2 ^ m < lanePackJ (2 ^ m) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2m2
  have hQ : lanePackQ (2 ^ m) < lanePackJ (2 ^ m) := by
    rw [lanePackQ_eq]; nlinarith
  have hsh : 2 * m + 2 < 2 ^ (2 * m + 2) := Nat.lt_two_pow_self
  have h4d2 : 2 ^ (2 * m + 2) = 4 * (2 ^ m) ^ 2 := by rw [pow_add, pow_mul']; ring
  have h2sh : 2 * (2 * m + 2) < lanePackJ (2 ^ m) := by nlinarith
  have h2jl : ∀ k : ℕ, 4 ≤ k → 2 * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h4 : 4 ≤ k
      · have := ih h4; rw [pow_succ]; omega
      · have : k = 3 := by omega
        subst this; decide
  have hjl_le : 2 * jlog ≤ lanePackJ (2 ^ m) := by rw [hJpow]; exact h2jl jlog hj4
  have hbits : lanePackBits m < lanePackJ (2 ^ m) := by
    unfold lanePackBits; change m + 2 + m + jlog < _; omega
  exact ⟨h16, h2m, h2m2, hQ, hbits, by omega, by omega⟩

/-- Bit-slice `U` (low `m + 2` bits) of a `LanePackSetup.laneEquiv` vector. -/
lemma packPlan_laneEquiv_u {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).1 = vecToNat v &&& (2 ^ (P.m + 2) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m + 2
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : k < G.L := by have := P.hL; omega
    rw [vecToNat_testBit (P.laneEquiv v).1 ⟨k, hk⟩, vecToNat_testBit v ⟨k, hidx⟩]
    have hbit : (P.laneEquiv v).1 ⟨k, hk⟩ = v ⟨k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
        (Fin.castAdd (Nat.log 2 (lanePackJ (2 ^ P.m)))
          (Fin.castAdd P.m ⟨k, hk⟩)))) = _
      congr 1
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

/-- Bit-slice `s` (bits `[m + 2, 2 * m + 2)`) of a `LanePackSetup.laneEquiv` vector. -/
lemma packPlan_laneEquiv_s {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).2.1 = (vecToNat v >>> (P.m + 2)) &&& (2 ^ P.m - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : P.m + 2 + k < G.L := by have := P.hL; omega
    rw [vecToNat_testBit (P.laneEquiv v).2.1 ⟨k, hk⟩,
      vecToNat_testBit v ⟨P.m + 2 + k, hidx⟩]
    have hbit : (P.laneEquiv v).2.1 ⟨k, hk⟩ = v ⟨P.m + 2 + k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
        (Fin.castAdd (Nat.log 2 (lanePackJ (2 ^ P.m)))
          (Fin.natAdd (P.m + 2) ⟨k, hk⟩)))) = _
      congr 1
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

/-- Bit-slice `j` (tag bits starting at `2 * m + 2`) of a `LanePackSetup.laneEquiv` vector. -/
lemma packPlan_laneEquiv_j {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).2.2.1 =
      (vecToNat v >>> (2 * P.m + 2)) &&& (lanePackJ (2 ^ P.m) - 1) := by
  conv_rhs => rw [packColor_lanePackJ_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < Nat.log 2 (lanePackJ (2 ^ P.m))
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : 2 * P.m + 2 + k < G.L := by have := P.hL; omega
    rw [vecToNat_testBit (P.laneEquiv v).2.2.1 ⟨k, hk⟩,
      vecToNat_testBit v ⟨2 * P.m + 2 + k, hidx⟩]
    have hbit : (P.laneEquiv v).2.2.1 ⟨k, hk⟩ = v ⟨2 * P.m + 2 + k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
        (Fin.natAdd (P.m + 2 + P.m) ⟨k, hk⟩))) = _
      congr 1; apply Fin.ext; dsimp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

/-- Bit-slice `g` (high `L'` bits starting at `lanePackBits m`) of `laneEquiv`. -/
lemma packPlan_laneEquiv_g {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).2.2.2 = vecToNat v >>> lanePackBits P.m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight]
  by_cases hk : k < P.L'
  · have hidx : lanePackBits P.m + k < G.L := by
      have := P.hL; unfold lanePackBits; omega
    rw [vecToNat_testBit (P.laneEquiv v).2.2.2 ⟨k, hk⟩,
      vecToNat_testBit v ⟨lanePackBits P.m + k, hidx⟩]
    have hbit : (P.laneEquiv v).2.2.2 ⟨k, hk⟩ = v ⟨lanePackBits P.m + k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.natAdd (lanePackBits P.m) ⟨k, hk⟩)) = _
      congr 1
    rw [hbit]
  · rw [vecToNat_testBit_ge _ (Nat.le_of_not_lt hk),
      vecToNat_testBit_ge _ (by have := P.hL; unfold lanePackBits; omega)]

private lemma ppl_mod_split (n a b : ℕ) :
    n % 2 ^ (a + b) = n % 2 ^ a + (n / 2 ^ a) % 2 ^ b * 2 ^ a := by
  rw [pow_add]
  have h1 := Nat.div_add_mod n (2 ^ a)
  have h2 := Nat.div_add_mod (n / 2 ^ a) (2 ^ b)
  have hlt : n % 2 ^ a + (n / 2 ^ a) % 2 ^ b * 2 ^ a < 2 ^ a * 2 ^ b := by
    have hm1 : n % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    have hm2 : (n / 2 ^ a) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    calc n % 2 ^ a + (n / 2 ^ a) % 2 ^ b * 2 ^ a
        < 2 ^ a + (n / 2 ^ a) % 2 ^ b * 2 ^ a := Nat.add_lt_add_right hm1 _
      _ = ((n / 2 ^ a) % 2 ^ b + 1) * 2 ^ a := by ring
      _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ hm2
      _ = 2 ^ a * 2 ^ b := Nat.mul_comm _ _
  have heq : n = (n % 2 ^ a + (n / 2 ^ a) % 2 ^ b * 2 ^ a) +
      (2 ^ a * 2 ^ b) * ((n / 2 ^ a) / 2 ^ b) := by
    calc n = 2 ^ a * (n / 2 ^ a) + n % 2 ^ a := h1.symm
      _ = 2 ^ a * (2 ^ b * (n / 2 ^ a / 2 ^ b) + n / 2 ^ a % 2 ^ b) + n % 2 ^ a := by rw [h2]
      _ = _ := by ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Exact integer packing formula for `P.laneEquiv.symm (U, s, j, g)`. -/
lemma packPlan_laneEquiv_symm_nat {G : LaneBaseGraph} (P : LanePackSetup G)
    (U : Fin (P.m + 2) → ZMod 2) (s : Fin P.m → ZMod 2)
    (j : LaneTag (2 ^ P.m)) (g : Fin P.L' → ZMod 2) :
    vecToNat (P.laneEquiv.symm (U, s, j, g)) =
      vecToNat s * 2 ^ (P.m + 2) + vecToNat j * 2 ^ (2 * P.m + 2) +
        vecToNat g * 2 ^ lanePackBits P.m + vecToNat U := by
  set v := P.laneEquiv.symm (U, s, j, g)
  have hv : P.laneEquiv v = (U, s, j, g) := P.laneEquiv.apply_symm_apply _
  have hu := packPlan_laneEquiv_u P v
  have hs := packPlan_laneEquiv_s P v
  have hj := packPlan_laneEquiv_j P v
  have hg := packPlan_laneEquiv_g P v
  rw [hv] at hu hs hj hg
  dsimp only at hu hs hj hg
  rw [Nat.and_two_pow_sub_one_eq_mod] at hu hs
  rw [Nat.shiftRight_eq_div_pow] at hs hj hg
  conv at hj => rhs; rw [packColor_lanePackJ_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
  set n := vecToNat v
  have h0 : n = n % 2 ^ lanePackBits P.m + (n / 2 ^ lanePackBits P.m) * 2 ^ lanePackBits P.m := by
    have := Nat.div_add_mod n (2 ^ lanePackBits P.m); linarith
  have hb_eq : lanePackBits P.m = (2 * P.m + 2) + Nat.log 2 (lanePackJ (2 ^ P.m)) := by
    unfold lanePackBits; omega
  have h1 := ppl_mod_split n (2 * P.m + 2) (Nat.log 2 (lanePackJ (2 ^ P.m)))
  have h2 := ppl_mod_split n (P.m + 2) P.m
  have hm_eq : P.m + 2 + P.m = 2 * P.m + 2 := by omega
  rw [hm_eq] at h2
  rw [← hb_eq] at h1
  rw [hu, hs, hj, hg]
  omega

/-- Subtraction on `Fin k → ZMod 2` equals addition, so `finVecEquiv` maps it to XOR. -/
lemma packPlan_finVecEquiv_sub {k : ℕ} (a b : Fin k → ZMod 2) :
    (finVecEquiv k (a - b)).val = (finVecEquiv k a).val ^^^ (finVecEquiv k b).val := by
  have heq : a - b = a + b := by
    funext i
    have hz : ∀ x y : ZMod 2, x - y = x + y := by decide
    exact hz (a i) (b i)
  rw [heq, finVecEquiv_add]

/-- Low-`k`-bit XOR parity of `t`. -/
def packPlanParity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => packPlanParity k t ^^^ ((t >>> k) &&& 1)

lemma packPlanParity_lt_two : ∀ (k t : ℕ), packPlanParity k t < 2
  | 0, _ => Nat.zero_lt_succ 1
  | k + 1, t => by
    have h1 : packPlanParity k t < 2 ^ 1 := packPlanParity_lt_two k t
    have h2 : (t >>> k) &&& 1 < 2 ^ 1 := by
      change (t >>> k) &&& (2 ^ 1 - 1) < 2 ^ 1
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    exact Nat.xor_lt_two_pow h1 h2

private lemma ppl_parity_cast_zmod2 : ∀ (k a u : ℕ),
    (packPlanParity k (a &&& u) : ZMod 2) =
      LanePackSetup.dot (natToVec k a) (natToVec k u)
  | 0, _, _ => by simp [packPlanParity, LanePackSetup.dot]
  | k + 1, a, u => by
    unfold LanePackSetup.dot
    rw [Fin.sum_univ_castSucc]
    have ih := ppl_parity_cast_zmod2 k a u
    have hpref : (∑ i : Fin k, natToVec (k + 1) a i.castSucc * natToVec (k + 1) u i.castSucc) =
        LanePackSetup.dot (natToVec k a) (natToVec k u) := rfl
    rw [hpref, ← ih]
    dsimp only [packPlanParity]
    have hbit : ((a &&& u) >>> k) &&& 1 = if (a &&& u).testBit k then 1 else 0 := by
      have htb : (a &&& u).testBit k = decide (((a &&& u) >>> k) % 2 = 1) := by
        rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
      change ((a &&& u) >>> k) &&& (2 ^ 1 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, pow_one, htb]
      have hm := Nat.mod_lt ((a &&& u) >>> k) (by decide : 0 < 2)
      by_cases h1 : ((a &&& u) >>> k) % 2 = 1
      · simp [h1]
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; omega
    have hlast : (((if (a &&& u).testBit k then 1 else 0 : ℕ)) : ZMod 2) =
        natToVec (k + 1) a (Fin.last k) * natToVec (k + 1) u (Fin.last k) := by
      simp only [natToVec, Fin.val_last, Nat.testBit_and]
      by_cases ha : a.testBit k = true <;> by_cases hu : u.testBit k = true <;> simp [ha, hu]
    rw [hbit, ← hlast]
    have hp := packPlanParity_lt_two k (a &&& u)
    have hxor : ∀ x y : ℕ, x < 2 → y < 2 → ((x ^^^ y : ℕ) : ZMod 2) = (x : ZMod 2) + (y : ZMod 2) :=
      fun x y hx hy => by
        interval_cases x <;> interval_cases y <;> decide
    exact hxor _ _ hp (by split_ifs <;> decide)

/-- `packPlanParity k (a &&& u)` equals `1` iff `dot (natToVec k a) (natToVec k u) = 1`. -/
lemma packPlanParity_eq_dot (k a u : ℕ) :
    packPlanParity k (a &&& u) =
      if LanePackSetup.dot (natToVec k a) (natToVec k u) = 1 then 1 else 0 := by
  have hc := ppl_parity_cast_zmod2 k a u
  have hp := packPlanParity_lt_two k (a &&& u)
  rw [← hc]
  interval_cases h : packPlanParity k (a &&& u) <;> decide

/-- `P.thick` in terms of `packPlanParity` on `col` and the low `m + 2` bits of the lane. -/
lemma packPlan_thick_iff_dot {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (v : G.Lane) :
    P.thick (x, v) ↔
      LanePackSetup.dot (P.col x)
        (natToVec (P.m + 2) (vecToNat v &&& (2 ^ (P.m + 2) - 1))) = 1 := by
  rw [← packPlan_laneEquiv_u P v, natToVec_vecToNat]
  rfl

/-- Every old arc of `G` is external to `P.phase1Map` (by `G.loopless`). -/
lemma packPlan_phase1Map_ne {G : LaneBaseGraph} (P : LanePackSetup G) (f : G.Arc) :
    P.phase1Map (G.arcSrc f) ≠ P.phase1Map (G.arcDst f) := by
  intro h
  unfold LanePackSetup.phase1Map at h
  by_cases hs : P.thick (G.arcSrc f) <;> by_cases hd : P.thick (G.arcDst f)
  · rw [if_pos hs, if_pos hd] at h
    have h1 := congrArg (fun p : P.NewPos => p.1.1) (Sum.inl_injective h)
    exact G.loopless f.1 h1.symm
  · rw [if_pos hs, if_neg hd] at h; exact Sum.inl_ne_inr h
  · rw [if_neg hs, if_pos hd] at h; exact Sum.inr_ne_inl h
  · rw [if_neg hs, if_neg hd] at h
    have h1 := congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h))
    exact G.loopless f.1 h1.symm

private lemma ppl_mergeExtArcList_all {numA : ℕ} (ps pd : Fin numA → ℕ)
    (hall : ∀ e, ps e ≠ pd e) :
    ∀ k, k ≤ numA → mergeExtArcList ps pd k = (List.finRange numA).take k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < numA := hk
    dsimp only [mergeExtArcList]
    rw [dif_pos hlt, if_pos (hall ⟨k, hlt⟩), ppl_mergeExtArcList_all ps pd hall k (by omega),
      List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
      List.getElem_finRange]
    rfl

/-- Prefix list of non-thick-to-thick old arc indices in `[0, k)`. -/
noncomputable def packPlanNonTTIdxList (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) : ℕ → List (Fin (cf.nX * 2 ^ cf.G.L * cf.G.d))
  | 0 => []
  | k + 1 =>
    if h : k < cf.nX * 2 ^ cf.G.L * cf.G.d then
      if ¬ P.thickThick (canonArcEquiv cf hd_pos ⟨k, h⟩) then
        packPlanNonTTIdxList cf hd_pos P k ++ [⟨k, h⟩]
      else packPlanNonTTIdxList cf hd_pos P k
    else packPlanNonTTIdxList cf hd_pos P k

lemma packPlanNonTTIdxList_length_le (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) : ∀ k, (packPlanNonTTIdxList cf hd_pos P k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    have ih := packPlanNonTTIdxList_length_le cf hd_pos P k
    dsimp only [packPlanNonTTIdxList]
    split_ifs
    · omega
    · rw [List.length_append, List.length_singleton]; omega
    · omega

private lemma ppl_nonTTIdxList_eq_filterMap (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) :
    ∀ k, k ≤ cf.nX * 2 ^ cf.G.L * cf.G.d →
      packPlanNonTTIdxList cf hd_pos P k =
        ((List.finRange (cf.nX * 2 ^ cf.G.L * cf.G.d)).take k).filterMap fun i =>
          if ¬ P.thickThick (canonArcEquiv cf hd_pos i) then some i else none
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < cf.nX * 2 ^ cf.G.L * cf.G.d := hk
    dsimp only [packPlanNonTTIdxList]
    rw [dif_pos hlt, ppl_nonTTIdxList_eq_filterMap cf hd_pos P k (by omega),
      List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
      List.getElem_finRange, Option.toList_some, List.filterMap_append]
    by_cases ht : ¬ P.thickThick (canonArcEquiv cf hd_pos ⟨k, hlt⟩)
    · simp [ht]
    · simp [ht]

private lemma ppl_pureSubtypeList_map_cast {α : Type} {n m : ℕ} (hlen : n = m)
    (e : Fin n ≃ α) (p : α → Prop) {dp : DecidablePred p}
    (q : Fin m → Prop) {dq : DecidablePred q} (f : α → Fin m)
    (hpq : ∀ i : Fin n, p (e i) ↔ q (Fin.cast hlen i))
    (hf : ∀ i : Fin n, f (e i) = Fin.cast hlen i) :
    (@pureSubtypeList α n e p dp).map (fun x => f x.1) =
      (List.finRange m).filterMap (fun j => @ite _ (q j) (dq j) (some j) none) := by
  subst hlen
  unfold pureSubtypeList
  rw [List.map_filterMap]
  refine List.filterMap_congr fun i _ => ?_
  have hqi : p (e i) ↔ q i := hpq i
  by_cases hi : p (e i)
  · rw [dif_pos hi, if_pos (hqi.mp hi), Option.map_some, hf i]; rfl
  · rw [dif_neg hi, if_neg (fun hq => hi (hqi.mpr hq)), Option.map_none]

/-- `packNonTTList` along `mergeExtArcEquiv cA0 cV1 P.phase1Map` maps under `cA0.symm` to
`packPlanNonTTIdxList ... numA0`. -/
lemma packPlan_nonTTList_map (cf : CanonCfg) (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) :
    let S := packDummy b
    let cA0 := canonArcEquiv cf hd_pos
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
    (packNonTTList P S cA1).map (fun e => cA0.symm e.1.1) =
      packPlanNonTTIdxList cf hd_pos P (cf.nX * 2 ^ cf.G.L * cf.G.d) := by
  intro S cA0 cV1 cA1
  let numA0 := cf.nX * 2 ^ cf.G.L * cf.G.d
  let ps : Fin numA0 → ℕ := fun e => (cV1.symm (P.phase1Map (cf.G.arcSrc (cA0 e)))).val
  let pd : Fin numA0 → ℕ := fun e => (cV1.symm (P.phase1Map (cf.G.arcDst (cA0 e)))).val
  have hall : ∀ e : Fin numA0, ps e ≠ pd e := fun e heq =>
    packPlan_phase1Map_ne P (cA0 e) (cV1.symm.injective (Fin.ext heq))
  have hext : mergeExtArcList ps pd numA0 = List.finRange numA0 := by
    rw [ppl_mergeExtArcList_all ps pd hall numA0 le_rfl, List.take_of_length_le (by simp)]
  have hlen : (mergeExtArcList ps pd numA0).length = numA0 := by
    rw [hext, List.length_finRange]
  let cA1' : Fin (mergeExtArcList ps pd numA0).length ≃ (P.phase1 S).Arc := cA1
  have hcA1 : ∀ i : Fin (mergeExtArcList ps pd numA0).length,
      (cA1' i).1 = cA0 (Fin.cast hlen i) := by
    intro i
    have h1 := mergeExtArcEquiv_apply_symm (sh := laneShape cf.G b) cA0 cV1 P.phase1Map i
    change (cA1 i).1 = cA0 (Fin.cast hlen i)
    rw [← h1]
    congr 1
    have hg : (mergeExtArcList ps pd numA0)[i.val]'i.isLt =
        (List.finRange numA0)[i.val]'(by simpa using i.isLt.trans_eq hlen) := by
      congr 1
    rw [List.getElem_finRange] at hg
    exact hg
  rw [ppl_nonTTIdxList_eq_filterMap cf hd_pos P numA0 le_rfl,
    List.take_of_length_le (by simp [numA0])]
  dsimp only [packNonTTList]
  exact ppl_pureSubtypeList_map_cast (α := (P.phase1 S).Arc) hlen cA1'
    (fun e => ¬ P.thickThick e.1)
    (fun j => ¬ P.thickThick (canonArcEquiv cf hd_pos j))
    (fun e => cA0.symm e.1)
    (fun i => by rw [hcA1 i])
    (fun i => by rw [hcA1 i]; exact cA0.symm_apply_apply _)

/-- `packNonTTList` has length equal to the number of pieces `numΓ`. -/
lemma packPlan_nonTTList_length (cf : CanonCfg) (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    (P : LanePackSetup cf.G) :
    let S := packDummy b
    let cA0 := canonArcEquiv cf hd_pos
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
    (packNonTTList P S cA1).length =
      cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) := by
  intro S cA0 cV1 cA1
  let eCD : P.Piece ≃ {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} :=
    { toFun := canonCdSub P S
      invFun := fun e => canonCdInv P e.1.1 e.2
      left_inv := fun γ => (canonCdInv_unique P rfl).symm
      right_inv := fun e => Subtype.ext (Subtype.ext (canonCdOld_canonCdInv P e.1.1 e.2)) }
  have hc1 := Fintype.card_congr (packNonTTEquiv P S cA1)
  have hc2 := Fintype.card_congr eCD
  rw [Fintype.card_fin] at hc1
  exact hc1.trans (hc2.symm.trans (packPiece_card P cf.eX))

/-- `packPlanNonTTIdxList` has strictly increasing entries; indexing via `packNonTTEquiv`. -/
lemma packPlan_nonTTEquiv_symm_of_getElem (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (hd_pos : 0 < cf.G.d) (P : LanePackSetup cf.G)
    (e : {e : (P.phase1 (packDummy b)).Arc // ¬ P.thickThick e.1}) :
    let S := packDummy b
    let cA0 := canonArcEquiv cf hd_pos
    let cV1 := packPhase1PosEquiv P cf.eX
    let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
    let L := packPlanNonTTIdxList cf hd_pos P (cf.nX * 2 ^ cf.G.L * cf.G.d)
    ∃ hk : ((packNonTTEquiv P S cA1).symm e).val < L.length,
      L[((packNonTTEquiv P S cA1).symm e).val]'hk = cA0.symm e.1.1 := by
  intro S cA0 cV1 cA1 L
  have hmap := packPlan_nonTTList_map cf b hd_pos P
  set k := (packNonTTEquiv P S cA1).symm e
  have hlen : (packNonTTList P S cA1).length = L.length := by
    have := congrArg List.length hmap
    simpa [L, S, cA0, cV1, cA1] using this
  have hk : k.val < L.length := k.isLt.trans_eq hlen
  refine ⟨hk, ?_⟩
  have hg : ((packNonTTList P S cA1).map (fun x => cA0.symm x.1.1))[k.val]'(by
      simp [k.isLt]) = L[k.val]'hk := by
    congr 1
  rw [← hg, List.getElem_map]
  have hap : (packNonTTList P S cA1)[k.val]'k.isLt = e :=
    (packNonTTEquiv P S cA1).apply_symm_apply e
  rw [hap]

/-- Encoded `(tag, u, h')` triple of a `P.CDIdx` element. -/
def packPlanCdTriple {G : LaneBaseGraph} (P : LanePackSetup G) {β : P.Bundle} :
    P.CDIdx β → ℕ × ℕ × ℕ
  | Sum.inl (u, h') => (0, vecToNat u.1, h'.val)
  | Sum.inr ⟨h', u⟩ => (1, vecToNat u.1, h'.val)

/-- Prefix of the outgoing half of `canonCDList P x` encoded as triples, for `u < ku`. -/
def packPlanCdOutPref {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) (ku : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  ((List.finRange (2 ^ (P.m + 2))).take ku).flatMap fun u =>
    if LanePackSetup.dot (P.col x) (natToVec (P.m + 2) u.val) = 0 then
      (List.finRange G.d).map fun h' => (0, u.val, h'.val)
    else []

/-- Prefix of the incoming `u`-slice of `canonCDList P x` at slot `h'`, for `u < ku`. -/
noncomputable def packPlanCdInUPref {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (h' : Fin G.d) (ku : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.finRange (2 ^ (P.m + 2))).take ku).filterMap fun u =>
    if LanePackSetup.dot (P.col x) (natToVec (P.m + 2) u.val) = 0 ∧
        LanePackSetup.dot (P.col (G.inBase x h').1)
          (natToVec (P.m + 2) u.val + (P.displParts (G.inBase x h')).1) = 1 then
      some (1, u.val, h'.val)
    else none

/-- Prefix of the incoming half of `canonCDList P x` encoded as triples, for `h' < kh`. -/
noncomputable def packPlanCdInPref {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (kh : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.finRange G.d).take kh).flatMap fun h' =>
    packPlanCdInUPref P x h' (2 ^ (P.m + 2))

private lemma ppl_filterMap_sub_flatMap {α β : Type*} (p : α → Prop) [DecidablePred p]
    (f : {a : α // p a} → List β) (g : α → List β) (hfg : ∀ a ha, f ⟨a, ha⟩ = g a) :
    ∀ ls : List α,
      (ls.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a // p a}) else none).flatMap f =
        ls.flatMap fun a => if p a then g a else []
  | [] => rfl
  | a :: as => by
    by_cases ha : p a
    · simp only [List.filterMap_cons, dif_pos ha, List.flatMap_cons, if_pos ha, hfg a ha,
        ppl_filterMap_sub_flatMap p f g hfg as]
    · simp only [List.filterMap_cons, dif_neg ha, List.flatMap_cons, if_neg ha,
        List.nil_append, ppl_filterMap_sub_flatMap p f g hfg as]

lemma packPlan_cdList_map {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    (canonCDList P x).map (packPlanCdTriple P) =
      packPlanCdOutPref P x (2 ^ (P.m + 2)) ++ packPlanCdInPref P x G.d := by
  unfold canonCDList packPlanCdOutPref packPlanCdInPref packPlanCdInUPref
  rw [List.map_append]
  have ht1 : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (P.m + 2)) =
      List.finRange (2 ^ (P.m + 2)) := List.take_of_length_le (by simp)
  have ht2 : (List.finRange G.d).take G.d = List.finRange G.d :=
    List.take_of_length_le (by simp)
  rw [ht1, ht2]
  congr 1
  · unfold canonThinUList allBoolZModVecs
    rw [List.map_flatMap, List.filterMap_map]
    let p : Fin (2 ^ (P.m + 2)) → Prop :=
      fun u => LanePackSetup.dot (P.col x) (natToVec (P.m + 2) u.val) = 0
    have hfm : (List.finRange (2 ^ (P.m + 2))).filterMap
        ((fun u : Fin (P.m + 2) → ZMod 2 =>
          if h : LanePackSetup.dot (P.col x) u = 0 then some (⟨u, h⟩ : P.ThinU x) else none) ∘
          fun v : Fin (2 ^ (P.m + 2)) => natToVec (P.m + 2) v.val) =
        ((List.finRange (2 ^ (P.m + 2))).filterMap fun u =>
          if h : p u then some (⟨u, h⟩ : {u // p u}) else none).map
          (fun u => (⟨natToVec (P.m + 2) u.1.val, u.2⟩ : P.ThinU x)) := by
      rw [List.map_filterMap]
      refine List.filterMap_congr fun u _ => ?_
      dsimp only [Function.comp_apply, p]
      by_cases hu : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) u.val) = 0
      · rw [dif_pos hu, dif_pos hu, Option.map_some]
      · rw [dif_neg hu, dif_neg hu, Option.map_none]
    rw [hfm, List.flatMap_map]
    refine ppl_filterMap_sub_flatMap p _ _ (fun u hu => ?_) _
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    refine List.map_congr_left fun h' _ => ?_
    change (0, vecToNat (natToVec (P.m + 2) u.val), h'.val) = (0, u.val, h'.val)
    rw [vecToNat_natToVec_of_lt u.isLt]
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun h' _ => ?_
    unfold canonInUList allBoolZModVecs
    rw [List.map_map, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun u _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hu : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) u.val) = 0 ∧
        LanePackSetup.dot (P.col (G.inBase x h').1)
          (natToVec (P.m + 2) u.val + (P.displParts (G.inBase x h')).1) = 1
    · rw [dif_pos hu, if_pos hu, Option.map_some]
      change some (1, vecToNat (natToVec (P.m + 2) u.val), h'.val) = some (1, u.val, h'.val)
      rw [vecToNat_natToVec_of_lt u.isLt]
    · rw [dif_neg hu, if_neg hu, Option.map_none]

lemma packPlan_cdOutPref_len_le {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) (ku : ℕ) :
    (packPlanCdOutPref P x ku).length ≤ (packPlanCdOutPref P x (2 ^ (P.m + 2))).length := by
  unfold packPlanCdOutPref
  have hsp : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (P.m + 2)) =
      (List.finRange (2 ^ (P.m + 2))).take ku ++ (List.finRange (2 ^ (P.m + 2))).drop ku := by
    rw [List.take_of_length_le (by simp), List.take_append_drop]
  conv_rhs => rw [hsp, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

lemma packPlan_cdInPref_len_le {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (kh : ℕ) (hkh : kh < G.d) (ku : ℕ) :
    (packPlanCdOutPref P x (2 ^ (P.m + 2))).length +
      (packPlanCdInPref P x kh).length +
      (packPlanCdInUPref P x ⟨kh, hkh⟩ ku).length ≤ lanePackQ (2 ^ P.m) := by
  have htot : (packPlanCdOutPref P x (2 ^ (P.m + 2))).length +
      (packPlanCdInPref P x G.d).length = lanePackQ (2 ^ P.m) := by
    have := congrArg List.length (packPlan_cdList_map P x)
    simpa [List.length_map, List.length_append, canonCDList_length] using this.symm
  have hstep : packPlanCdInPref P x (kh + 1) =
      packPlanCdInPref P x kh ++ packPlanCdInUPref P x ⟨kh, hkh⟩ (2 ^ (P.m + 2)) := by
    unfold packPlanCdInPref
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hkh),
      List.getElem_finRange, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
    rfl
  have hle1 : (packPlanCdInPref P x (kh + 1)).length ≤ (packPlanCdInPref P x G.d).length := by
    unfold packPlanCdInPref
    have hsp : (List.finRange G.d).take G.d =
        (List.finRange G.d).take (kh + 1) ++ (List.finRange G.d).drop (kh + 1) := by
      rw [List.take_of_length_le (by simp), List.take_append_drop]
    conv_rhs => rw [hsp, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have hle2 : (packPlanCdInUPref P x ⟨kh, hkh⟩ ku).length ≤
      (packPlanCdInUPref P x ⟨kh, hkh⟩ (2 ^ (P.m + 2))).length := by
    unfold packPlanCdInUPref
    have hsp : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (P.m + 2)) =
        (List.finRange (2 ^ (P.m + 2))).take ku ++ (List.finRange (2 ^ (P.m + 2))).drop ku := by
      rw [List.take_of_length_le (by simp), List.take_append_drop]
    conv_rhs => rw [hsp, List.filterMap_append, List.length_append]
    exact Nat.le_add_right _ _
  rw [hstep, List.length_append] at hle1
  omega

/-- `canonPackS4` degree and `canonPackSites` length bounds without needing a choice `ι`. -/
lemma packPlan_s4_deg_bounds {G : LaneBaseGraph} (P : LanePackSetup G) (b : G.Arc → ℕ) :
    let S := packDummy b
    let S4 := canonPackS4 P S
    (∀ p, S4.outDeg p ≤ canonPackDeg4 P.m) ∧
    (∀ p, S4.inDeg p ≤ canonPackDeg4 P.m) ∧
    (∀ p, (canonPackSites P S S4 p).length ≤ canonPackSitesBound P.m) := by
  let m := P.m
  let S := packDummy b
  let S0 := laneCanonSlots G b
  let S1 := canonPackS1 P b
  let S2 := canonPackS2 P S
  let S3 := canonPackS3 P S
  let S4 := canonPackS4 P S
  have hd0_out : ∀ v, S0.outDeg v ≤ 2 ^ m := fun _ => P.hd.le
  have hd0_in : ∀ v, S0.inDeg v ≤ 2 ^ m := fun _ => P.hd.le
  have hd1_out : ∀ p, S1.outDeg p ≤ canonPackDeg1 m := fun p =>
    (S0.merge_outDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd0_out _).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ m)
          (canonPack1Children_length_le P p)))
  have hd1_in : ∀ p, S1.inDeg p ≤ canonPackDeg1 m := fun p =>
    (S0.merge_inDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => hd0_in _).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ m)
          (canonPack1Children_length_le P p)))
  have hd2_out : ∀ p, S2.outDeg p ≤ canonPackDeg2 m := fun p =>
    S1.coarsen_outDeg_le _ _ _ _ _ _ _ _ _ (fun u =>
      (canonPhase2OutList_length_le P S S1 u).trans (P.hd ▸ Nat.add_le_add_left (hd1_out u) _)) p
  have hd2_in : ∀ p, S2.inDeg p ≤ canonPackDeg2 m := fun p =>
    S1.coarsen_inDeg_le _ _ _ _ _ _ _ _ _ (fun u =>
      (canonPhase2InList_length_le P S S1 u).trans (P.hd ▸ Nat.add_le_add_left (hd1_in u) _)) p
  have hd3_out : ∀ p, S3.outDeg p ≤ canonPackDeg3 m := fun p =>
    S2.refine_outDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_out
      (canonPhase3Fine_length_le P S) p
  have hd3_in : ∀ p, S3.inDeg p ≤ canonPackDeg3 m := fun p =>
    S2.refine_inDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_in
      (canonPhase3Fine_length_le P S) p
  have hd4_out : ∀ p, S4.outDeg p ≤ canonPackDeg4 m := fun p =>
    (@flip_outDeg_le _ S3 (P.cdRev S) (P.decCdRev S) p).trans
      (Nat.add_le_add (hd3_out p) (hd3_in p))
  have hd4_in : ∀ p, S4.inDeg p ≤ canonPackDeg4 m := fun p =>
    (@flip_inDeg_le _ S3 (P.cdRev S) (P.decCdRev S) p).trans
      (Nat.add_le_add (hd3_in p) (hd3_out p))
  have hSit : ∀ p, (canonPackSites P S S4 p).length ≤ canonPackSitesBound m := fun p => by
    simpa [canonPackSitesBound, P.hd] using canonPackSites_length_le P S S4 hd4_in p
  exact ⟨hd4_out, hd4_in, hSit⟩

/-- Cardinalities of `six_site_net`'s vertex, demand, and supply types. -/
lemma packPlan_six_cardV : Fintype.card six_site_net.V = 6 := by
  change Fintype.card (Fin 6) = 6; exact Fintype.card_fin 6

lemma packPlan_six_cardI : Fintype.card six_site_net.I = 2 := by
  change Fintype.card (Fin 2) = 2; exact Fintype.card_fin 2

lemma packPlan_six_cardE : Fintype.card six_site_net.E = 8 := by
  change Fintype.card (Fin 8) = 8; exact Fintype.card_fin 8

private lemma ppl_nodup_eq_nil {α : Type*} {l : List α} (h : ∀ x, x ∉ l) : l = [] := by
  cases l with
  | nil => rfl
  | cons x _ => exact absurd List.mem_cons_self (h x)

private lemma ppl_nodup_eq_singleton {α : Type*} {l : List α} {a : α}
    (hnd : l.Nodup) (h : ∀ x, x ∈ l ↔ x = a) : l = [a] := by
  cases l with
  | nil => exact absurd ((h a).mpr rfl) List.not_mem_nil
  | cons x xs =>
    have hxa : x = a := (h x).mp List.mem_cons_self
    subst hxa
    have hxs : xs = [] := ppl_nodup_eq_nil fun y hy => by
      have hyx : y = x := (h y).mp (List.mem_cons_of_mem x hy)
      exact (List.nodup_cons.mp hnd).1 (hyx ▸ hy)
    rw [hxs]

/-- Exact `incDemSrc` of `six_site_net` (each vertex has at most one). -/
lemma packPlan_six_incDemSrc (v : Fin 6) :
    incDemSrc six_site_net v =
      (match v with | 0 => [(0 : Fin 2)] | 2 => [(1 : Fin 2)] | _ => [] : List (Fin 2)) := by
  have hnd : (incDemSrc six_site_net v : List (Fin 2)).Nodup := incDemSrc_nodup six_site_net v
  have hm : ∀ i : Fin 2, i ∈ (incDemSrc six_site_net v : List (Fin 2)) ↔
      (![(0 : Fin 6), 2] : Fin 2 → Fin 6) i = v := fun i => mem_incDemSrc six_site_net v i
  have h0 : ∀ i : Fin 2, (![(0 : Fin 6), 2] : Fin 2 → Fin 6) i = 0 ↔ i = 0 := by decide
  have h2 : ∀ i : Fin 2, (![(0 : Fin 6), 2] : Fin 2 → Fin 6) i = 2 ↔ i = 1 := by decide
  have hn : ∀ (u : Fin 6), u ≠ 0 → u ≠ 2 → ∀ i : Fin 2,
      (![(0 : Fin 6), 2] : Fin 2 → Fin 6) i ≠ u := by decide
  fin_cases v
  · exact ppl_nodup_eq_singleton hnd fun i => (hm i).trans (h0 i)
  · exact ppl_nodup_eq_nil fun i hi => hn 1 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_singleton hnd fun i => (hm i).trans (h2 i)
  · exact ppl_nodup_eq_nil fun i hi => hn 3 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_nil fun i hi => hn 4 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_nil fun i hi => hn 5 (by decide) (by decide) i ((hm i).mp hi)

/-- Exact `incDemDst` of `six_site_net` (each vertex has at most one). -/
lemma packPlan_six_incDemDst (v : Fin 6) :
    incDemDst six_site_net v =
      (match v with | 1 => [(0 : Fin 2)] | 3 => [(1 : Fin 2)] | _ => [] : List (Fin 2)) := by
  have hnd : (incDemDst six_site_net v : List (Fin 2)).Nodup := incDemDst_nodup six_site_net v
  have hm : ∀ i : Fin 2, i ∈ (incDemDst six_site_net v : List (Fin 2)) ↔
      (![(1 : Fin 6), 3] : Fin 2 → Fin 6) i = v := fun i => mem_incDemDst six_site_net v i
  have h1 : ∀ i : Fin 2, (![(1 : Fin 6), 3] : Fin 2 → Fin 6) i = 1 ↔ i = 0 := by decide
  have h3 : ∀ i : Fin 2, (![(1 : Fin 6), 3] : Fin 2 → Fin 6) i = 3 ↔ i = 1 := by decide
  have hn : ∀ (u : Fin 6), u ≠ 1 → u ≠ 3 → ∀ i : Fin 2,
      (![(1 : Fin 6), 3] : Fin 2 → Fin 6) i ≠ u := by decide
  fin_cases v
  · exact ppl_nodup_eq_nil fun i hi => hn 0 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_singleton hnd fun i => (hm i).trans (h1 i)
  · exact ppl_nodup_eq_nil fun i hi => hn 2 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_singleton hnd fun i => (hm i).trans (h3 i)
  · exact ppl_nodup_eq_nil fun i hi => hn 4 (by decide) (by decide) i ((hm i).mp hi)
  · exact ppl_nodup_eq_nil fun i hi => hn 5 (by decide) (by decide) i ((hm i).mp hi)

/-- Explicit `Fin 8 → Fin 6` source map of `six_site_net` (defeq to `six_site_net.supSrc`). -/
def packPlanSixSupSrc : Fin 8 → Fin 6 := ![0, 1, 0, 1, 2, 2, 3, 3]

/-- Explicit `Fin 8 → Fin 6` destination map of `six_site_net` (defeq to `six_site_net.supDst`). -/
def packPlanSixSupDst : Fin 8 → Fin 6 := ![2, 2, 4, 5, 4, 5, 4, 5]

/-- `eIdx six_site_net` typed on `Fin 8` for clean `List.map` rewrites. -/
noncomputable def packPlanSixEIdx (e : Fin 8) : ℕ := (eIdx six_site_net e).val

/-- Compile-time `eIdx` list for `canonPackSupOut` at site `v₀ : Fin 6`. -/
noncomputable def packPlanSupOutEIdxs (v₀ : Fin 6) : List ℕ :=
  ((List.finRange 8).filter fun e : Fin 8 => decide (packPlanSixSupSrc e = v₀)).map
    packPlanSixEIdx

/-- Compile-time `eIdx` list for `canonPackSupIn` at site `v₀ : Fin 6`. -/
noncomputable def packPlanSupInEIdxs (v₀ : Fin 6) : List ℕ :=
  ((List.finRange 8).filter fun e : Fin 8 => decide (packPlanSixSupDst e = v₀)).map
    packPlanSixEIdx

/-- Compile-time `(eIdx, dir)` list for `supSegList` at site `v₀ : Fin 6`. -/
noncomputable def packPlanSupSegPairs (v₀ : Fin 6) : List (ℕ × ℕ) :=
  (incSupSrc six_site_net v₀).map (fun e => ((eIdx six_site_net e).val, 0)) ++
  (incSupDst six_site_net v₀).map (fun e => ((eIdx six_site_net e).val, 1))

lemma packPlanSupOutEIdxs_props (v₀ : Fin 6) :
    (packPlanSupOutEIdxs v₀).length ≤ 8 ∧ ∀ x ∈ packPlanSupOutEIdxs v₀, x < 8 := by
  refine ⟨?_, ?_⟩
  · unfold packPlanSupOutEIdxs
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro x hx
    simp only [packPlanSupOutEIdxs, List.mem_map] at hx
    obtain ⟨e, _, rfl⟩ := hx
    exact (eIdx six_site_net e).isLt.trans_eq packPlan_six_cardE

lemma packPlanSupInEIdxs_props (v₀ : Fin 6) :
    (packPlanSupInEIdxs v₀).length ≤ 8 ∧ ∀ x ∈ packPlanSupInEIdxs v₀, x < 8 := by
  refine ⟨?_, ?_⟩
  · unfold packPlanSupInEIdxs
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro x hx
    simp only [packPlanSupInEIdxs, List.mem_map] at hx
    obtain ⟨e, _, rfl⟩ := hx
    exact (eIdx six_site_net e).isLt.trans_eq packPlan_six_cardE

lemma packPlanSupSegPairs_props (v₀ : Fin 6) :
    (packPlanSupSegPairs v₀).length ≤ 16 ∧
    ∀ p ∈ packPlanSupSegPairs v₀, p.1 < 8 ∧ p.2 ≤ 1 := by
  have hl1 : (incSupSrc six_site_net v₀).length ≤ 8 :=
    (incSupSrc_nodup six_site_net v₀).length_le_card.trans_eq packPlan_six_cardE
  have hl2 : (incSupDst six_site_net v₀).length ≤ 8 :=
    (incSupDst_nodup six_site_net v₀).length_le_card.trans_eq packPlan_six_cardE
  refine ⟨by simp only [packPlanSupSegPairs, List.length_append, List.length_map]; omega, ?_⟩
  intro p hp
  simp only [packPlanSupSegPairs, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
  · exact ⟨(eIdx six_site_net e).isLt.trans_eq packPlan_six_cardE, Nat.zero_le 1⟩
  · exact ⟨(eIdx six_site_net e).isLt.trans_eq packPlan_six_cardE, le_rfl⟩

/-- `finPrefixOff` over a list equals the sum of the prefix `l.take k`. -/
lemma packPlan_finPrefixOff_list {α : Type*} (w : α → ℕ) :
    ∀ (l : List α) (k : Fin l.length),
      finPrefixOff (fun j : Fin l.length => w (l[j.val]'j.isLt)) k =
        ((l.take k.val).map w).sum
  | [], k => k.elim0
  | x :: xs, ⟨0, _⟩ => rfl
  | x :: xs, ⟨k + 1, hk⟩ => by
    dsimp only [finPrefixOff]
    have ih := packPlan_finPrefixOff_list w xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    change w x + finPrefixOff (fun j : Fin xs.length => w (xs[j.val]'j.isLt))
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = _
    rw [ih]
    rfl

/-- `Fin` sum over a list equals `(l.map w).sum`. -/
lemma packPlan_finSum_list {α : Type*} (w : α → ℕ) :
    ∀ (l : List α), (∑ j : Fin l.length, w (l[j.val]'j.isLt)) = (l.map w).sum
  | [] => by simp
  | x :: xs => by
    change (∑ j : Fin (xs.length + 1), w ((x :: xs)[j.val]'j.isLt)) = w x + (xs.map w).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (w x + ·) (packPlan_finSum_list w xs)

/-- `uW_p + wW_p = S4.nBits p` for `canonPackPlacement` (since every `S4` arc is a demand arc). -/
lemma packPlan_uw_eq_nBits {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) :
    let L := familyLocal fun γ => Rz (canonPieceDem P S γ)
    let demU := canonPackDemU P S S4 p
    let demW := canonPackDemW P S S4 p
    (∑ k : Fin demU.length, L.a (demU[k.val]'k.isLt).1) +
      (∑ k : Fin demW.length, L.a (demW[k.val]'k.isLt).1) = S4.nBits p := by
  intro L demU demW
  let Pl := (canonPackPlacement P Rz S).toDummy
  have hne : ∀ e : (P.phase3b S).Arc, ∃ i : L.I, Pl.arcOf i = e := fun e => by
    by_contra h
    exact (canonIsEmpty_nonDem P Rz S).elim ⟨e, h⟩
  let eArc : L.I ≃ (P.phase3b S).Arc :=
    Equiv.ofBijective Pl.arcOf ⟨Pl.inj, hne⟩
  let eU0 : Fin demU.length ≃ {i : L.I // Pl.site (L.demSrc i) = p} :=
    listMemEquiv demU (canonPackInc_nodup P S S4 p six_site_net.demSrc)
      (canonPackInc_mem P S S4 p six_site_net.demSrc)
  let eU1 : {i : L.I // Pl.site (L.demSrc i) = p} ≃
      {e : (P.phase3b S).Arc // (P.phase3b S).src e = p} :=
    Equiv.subtypeEquiv eArc fun i =>
      ⟨fun h => (Pl.site_demSrc i).symm.trans h, fun h => (Pl.site_demSrc i).trans h⟩
  let eW0 : Fin demW.length ≃ {i : L.I // Pl.site (L.demDst i) = p} :=
    listMemEquiv demW (canonPackInc_nodup P S S4 p six_site_net.demDst)
      (canonPackInc_mem P S S4 p six_site_net.demDst)
  let eW1 : {i : L.I // Pl.site (L.demDst i) = p} ≃
      {e : (P.phase3b S).Arc // (P.phase3b S).dst e = p} :=
    Equiv.subtypeEquiv eArc fun i =>
      ⟨fun h => (Pl.site_demDst i).symm.trans h, fun h => (Pl.site_demDst i).trans h⟩
  have hu : (∑ k : Fin demU.length, L.a (demU[k.val]'k.isLt).1) = S4.outTotal p :=
    Fintype.sum_equiv ((eU0.trans eU1).trans (S4.outSlots p).symm) _ _ fun k => by
      have h1 := (S4.outSlots p).apply_symm_apply (eU1 (eU0 k))
      change L.a (eU0 k).1 = (P.phase3b S).b (S4.outSlots p ((S4.outSlots p).symm (eU1 (eU0 k)))).1
      rw [h1]
      exact (Pl.width (eU0 k).1).symm
  have hw : (∑ k : Fin demW.length, L.a (demW[k.val]'k.isLt).1) = S4.inTotal p :=
    Fintype.sum_equiv ((eW0.trans eW1).trans (S4.inSlots p).symm) _ _ fun k => by
      have h1 := (S4.inSlots p).apply_symm_apply (eW1 (eW0 k))
      change L.a (eW0 k).1 = (P.phase3b S).b (S4.inSlots p ((S4.inSlots p).symm (eW1 (eW0 k)))).1
      rw [h1]
      exact (Pl.width (eW0 k).1).symm
  rw [hu, hw]; rfl

/-- `substNonDemOutList` and `substNonDemInList` are empty for `canonPackPlacement`. -/
lemma packPlan_nonDemLists_nil {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (Rz : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) :
    substNonDemOutList S4 (canonPackPlacement P Rz S).toDummy p = [] ∧
    substNonDemInList S4 (canonPackPlacement P Rz S).toDummy p = [] := by
  have he := canonIsEmpty_nonDem P Rz S
  constructor
  · cases h : substNonDemOutList S4 (canonPackPlacement P Rz S).toDummy p with
    | nil => rfl
    | cons x _ => exact he.elim x.1
  · cases h : substNonDemInList S4 (canonPackPlacement P Rz S).toDummy p with
    | nil => rfl
    | cons x _ => exact he.elim x.1

/-- Simplified characterization of `canonPackSites2` at `Sum.inr (Sum.inl w)`. -/
lemma packPlan_sites2_map {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (w : G.Pos) :
    (canonPackSites2 P S (Sum.inr (Sum.inl w))).map (fun v => (v.1.1, v.1.2.val)) =
      if hw : P.thick w then []
      else
        ((List.finRange G.d).map fun h =>
          (canonCdInv P (G.outArc w h) (fun ht => hw ht.1), 2)) ++
        ((List.finRange G.d).filterMap fun h =>
          if hs : P.thick (G.arcSrc (G.inArc w h)) then
            some (canonCdInv P (G.inArc w h) (fun ht => hw (by
              have hd := ht.2; rwa [G.arcDst_inArc] at hd)), 2)
          else none) := by
  have hsite2 : ∀ (f : G.Arc) (hf : ¬ P.thickThick f),
      canonPackSite P S (canonCdInv P f hf) 2 = Sum.inr (Sum.inl w) ↔
        (if P.thick (G.arcSrc f) then G.arcDst f else G.arcSrc f) = w := by
    intro f hf
    rw [canonPackSite_two, pack_phase1Map_thin P _ (canonNotThickCOld P _)]
    have hc : canonCOld P (canonCdInv P f hf) =
        if P.thick (G.arcSrc f) then G.arcDst f else G.arcSrc f := by
      unfold canonCOld; rw [canonCdOld_canonCdInv]
    rw [hc]
    exact ⟨fun h => Sum.inl_injective (Sum.inr_injective h), fun h => by rw [h]⟩
  unfold canonPackSites2
  dsimp only
  rw [List.filterMap_append, List.map_append, List.filterMap_map, List.filterMap_map,
    List.map_filterMap, List.map_filterMap]
  by_cases hw : P.thick w
  · rw [dif_pos hw, List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.filterMap_eq_nil_iff]
    refine ⟨fun h _ => ?_, fun h _ => ?_⟩
    · dsimp only [Function.comp_apply]
      by_cases hf : ¬ P.thickThick (G.outArc w h)
      · rw [dif_pos hf]
        have hn2 : ¬ canonPackSite P S (canonCdInv P (G.outArc w h) hf) 2 =
            Sum.inr (Sum.inl w) := by
          rw [hsite2, G.arcSrc_outArc, if_pos hw]
          intro heq
          exact G.loopless (w.1, h) (congrArg Prod.fst heq)
        rw [dif_neg hn2, Option.map_none]
      · rw [dif_neg hf, Option.map_none]
    · dsimp only [Function.comp_apply]
      by_cases hf : ¬ P.thickThick (G.inArc w h)
      · rw [dif_pos hf]
        have hns : ¬ P.thick (G.arcSrc (G.inArc w h)) := fun hs =>
          hf ⟨hs, by rw [G.arcDst_inArc]; exact hw⟩
        have hn2 : ¬ canonPackSite P S (canonCdInv P (G.inArc w h) hf) 2 =
            Sum.inr (Sum.inl w) := by
          rw [hsite2, if_neg hns]
          intro heq
          have hx : (G.inBase w.1 h).1 = w.1 := congrArg Prod.fst heq
          exact G.loopless (G.inBase w.1 h) ((G.dst_inBase w.1 h).trans hx.symm)
        rw [dif_neg hn2, Option.map_none]
      · rw [dif_neg hf, Option.map_none]
  · rw [dif_neg hw]
    congr 1
    · rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun h _ => ?_
      have hf : ¬ P.thickThick (G.outArc w h) := fun ht => hw ht.1
      have h2 : canonPackSite P S (canonCdInv P (G.outArc w h) hf) 2 = Sum.inr (Sum.inl w) := by
        rw [hsite2, G.arcSrc_outArc, if_neg hw]
      dsimp only [Function.comp_apply]
      rw [dif_pos hf, dif_pos h2, Option.map_some]
      rfl
    · refine List.filterMap_congr fun h _ => ?_
      dsimp only [Function.comp_apply]
      by_cases hs : P.thick (G.arcSrc (G.inArc w h))
      · have hf : ¬ P.thickThick (G.inArc w h) := fun ht =>
          hw (by have hd := ht.2; rwa [G.arcDst_inArc] at hd)
        have h2 : canonPackSite P S (canonCdInv P (G.inArc w h) hf) 2 = Sum.inr (Sum.inl w) := by
          rw [hsite2, if_pos hs, G.arcDst_inArc]
        rw [dif_pos hf, dif_pos h2, dif_pos hs, Option.map_some]
        rfl
      · have hf : ¬ P.thickThick (G.inArc w h) := fun ht => hs ht.1
        have hn2 : ¬ canonPackSite P S (canonCdInv P (G.inArc w h) hf) 2 =
            Sum.inr (Sum.inl w) := by
          rw [hsite2, if_neg hs]
          intro heq
          have hx : (G.inBase w.1 h).1 = w.1 := congrArg Prod.fst heq
          exact G.loopless (G.inBase w.1 h) ((G.dst_inBase w.1 h).trans hx.symm)
        rw [dif_pos hf, dif_neg hn2, dif_neg hs, Option.map_none]

/-- `P.slotEquiv.symm` agrees with `(canonSlotEquiv P.m).symm`. -/
lemma packPlan_slotEquiv_symm {G : LaneBaseGraph} (P : LanePackSetup G) (h : Fin G.d) :
    P.slotEquiv.symm h = (canonSlotEquiv P.m).symm ⟨h.val, h.isLt.trans_eq P.hd⟩ := rfl

/-- `canonArcEquiv` inverse value for any `(x, h, g)`. -/
lemma packPlan_canonArcEquiv_symm (cf : CanonCfg) (hd_pos : 0 < cf.G.d)
    (x : cf.G.X) (h : Fin cf.G.d) (g : cf.G.Lane) :
    ((canonArcEquiv cf hd_pos).symm ((x, h), g)).val =
      ((cf.eX.symm x).val * 2 ^ cf.G.L + vecToNat g) * cf.G.d + h.val := rfl

/-- `packNewPosEquiv` inverse value. -/
lemma packPlan_newPosEquiv_symm {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (q : P.NewPos) :
    ((packNewPosEquiv P eX).symm q).val =
      ((eX.symm q.1.1).val * lanePackJ (2 ^ P.m) + vecToNat q.1.2) * 2 ^ P.L' +
        vecToNat q.2 := rfl

/-- `packBundleEquiv` inverse value in `vecToNat` form. -/
lemma packPlan_bundleEquiv_symm {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (β : P.Bundle) :
    ((packBundleEquiv P eX).symm β).val =
      (((eX.symm β.1).val * G.d + β.2.1.val) * lanePackJ (2 ^ P.m) + vecToNat β.2.2.1) *
        2 ^ P.L' + vecToNat β.2.2.2 := rfl

/-- Bit-mask/shift decoding of `a * 2 ^ k + b` when `b < 2 ^ k`. -/
lemma packPlan_mulPow_and (a b k : ℕ) (hb : b < 2 ^ k) :
    (a * 2 ^ k + b) &&& (2 ^ k - 1) = b := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

lemma packPlan_mulPow_shr (a b k : ℕ) (hb : b < 2 ^ k) :
    (a * 2 ^ k + b) >>> k = a := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hb, Nat.add_zero]

lemma packPlan_mulAdd_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

lemma packPlan_half_of_two_mul_lt {w x : ℕ} (hw : 1 ≤ w) (h : 2 * x < 2 ^ w) :
    x < 2 ^ (w - 1) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  omega

end PackPlanPure

/-! ### §2: Sizes, Heap Layout, Scalar Slots, and `packPlanClobs` -/

section PackPlanLayout

/-- Per-vertex dynamic pool budget (in words) for `hBuildPackPlan`. -/
def packPlanPerVertHeap (m : ℕ) : ℕ :=
  76 * canonPackSitesBound m + 4 * canonPackDeg4 m

/-- Number of old positions `nX * 2 ^ (lanePackBits m + Lp)`. -/
def packPlanNumPos (nX Lp m : ℕ) : ℕ := nX * 2 ^ (lanePackBits m + Lp)

/-- Number of old arcs `numPos * 2 ^ m`. -/
def packPlanNumA0 (nX Lp m : ℕ) : ℕ := packPlanNumPos nX Lp m * 2 ^ m

/-- Number of packed new positions `nX * J * 2 ^ Lp`. -/
def packPlanNumNP (nX Lp m : ℕ) : ℕ := nX * lanePackJ (2 ^ m) * 2 ^ Lp

/-- Number of bundles `nX * 2 ^ m * J * 2 ^ Lp`. -/
def packPlanNumB (nX Lp m : ℕ) : ℕ := nX * 2 ^ m * lanePackJ (2 ^ m) * 2 ^ Lp

/-- Number of pieces `numB * Q`. -/
def packPlanNumG (nX Lp m : ℕ) : ℕ := packPlanNumB nX Lp m * lanePackQ (2 ^ m)

/-- Number of phase-1 positions `numNP + (numPos + numG * 2)`. -/
def packPlanNumV (nX Lp m : ℕ) : ℕ :=
  packPlanNumNP nX Lp m + (packPlanNumPos nX Lp m + packPlanNumG nX Lp m * 2)

/-- Static-prefix size (header + tables + scratch before the dynamic per-vertex pool). -/
def packPlanStaticSz (nX Lp m : ℕ) : ℕ :=
  12 + nX * 2 ^ (m + 2) + 3 * (nX * lanePackQ (2 ^ m)) +
    packPlanNumA0 nX Lp m +
    2 * packPlanNumG nX Lp m + 16 * packPlanNumG nX Lp m +
    packPlanNumA0 nX Lp m + packPlanNumG nX Lp m + packPlanNumG nX Lp m +
    9 * packPlanNumV nX Lp m + 2 * packPlanNumG nX Lp m + 2 * packPlanNumG nX Lp m

/-- Total heap words allocated by `hBuildPackPlan` (linear in `nX * 2 ^ Lp` times `O_m(1)`). -/
def packPlanHeapSz (nX Lp m : ℕ) : ℕ :=
  packPlanStaticSz nX Lp m + packPlanNumV nX Lp m * packPlanPerVertHeap m

/-- Contiguous phase-ordered heap offsets relative to `hp0`. -/
structure PackPlanPtrs where
  hp0 : ℕ
  nX : ℕ
  Lp : ℕ
  m : ℕ

namespace PackPlanPtrs

variable (pt : PackPlanPtrs)

def dotTbl : ℕ := pt.hp0 + 12
def cdTbl : ℕ := pt.dotTbl + pt.nX * 2 ^ (pt.m + 2)
def oldToNtt : ℕ := pt.cdTbl + 3 * (pt.nX * lanePackQ (2 ^ pt.m))
def aArr : ℕ := pt.oldToNtt + packPlanNumA0 pt.nX pt.Lp pt.m
def supArcs : ℕ := pt.aArr + 2 * packPlanNumG pt.nX pt.Lp pt.m
def oldToGam : ℕ := pt.supArcs + 16 * packPlanNumG pt.nX pt.Lp pt.m
def nttToGam : ℕ := pt.oldToGam + packPlanNumA0 pt.nX pt.Lp pt.m
def gamToCd : ℕ := pt.nttToGam + packPlanNumG pt.nX pt.Lp pt.m
def vertHdr : ℕ := pt.gamToCd + packPlanNumG pt.nX pt.Lp pt.m
def uRel : ℕ := pt.vertHdr + 9 * packPlanNumV pt.nX pt.Lp pt.m
def wRel : ℕ := pt.uRel + 2 * packPlanNumG pt.nX pt.Lp pt.m
def pool : ℕ := pt.wRel + 2 * packPlanNumG pt.nX pt.Lp pt.m

lemma pool_eq : pt.pool = pt.hp0 + packPlanStaticSz pt.nX pt.Lp pt.m := by
  dsimp only [pool, wRel, uRel, vertHdr, gamToCd, nttToGam, oldToGam, supArcs, aArr,
    oldToNtt, cdTbl, dotTbl, packPlanStaticSz]
  omega

lemma chain :
    pt.hp0 + 12 = pt.dotTbl ∧
    pt.dotTbl + pt.nX * 2 ^ (pt.m + 2) = pt.cdTbl ∧
    pt.cdTbl + 3 * (pt.nX * lanePackQ (2 ^ pt.m)) = pt.oldToNtt ∧
    pt.oldToNtt + packPlanNumA0 pt.nX pt.Lp pt.m = pt.aArr ∧
    pt.aArr + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.supArcs ∧
    pt.supArcs + 16 * packPlanNumG pt.nX pt.Lp pt.m = pt.oldToGam ∧
    pt.oldToGam + packPlanNumA0 pt.nX pt.Lp pt.m = pt.nttToGam ∧
    pt.nttToGam + packPlanNumG pt.nX pt.Lp pt.m = pt.gamToCd ∧
    pt.gamToCd + packPlanNumG pt.nX pt.Lp pt.m = pt.vertHdr ∧
    pt.vertHdr + 9 * packPlanNumV pt.nX pt.Lp pt.m = pt.uRel ∧
    pt.uRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.wRel ∧
    pt.wRel + 2 * packPlanNumG pt.nX pt.Lp pt.m = pt.pool :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PackPlanPtrs

/-- Word-width bounds derived automatically when `1 ≤ nX` and `hp0 + packPlanHeapSz < 2 ^ w`. -/
lemma packPlan_bounds_of_heap {w hp0 nX Lp m : ℕ} (hw : 9 ≤ w) (hnX : 1 ≤ nX)
    (hEnd : hp0 + packPlanHeapSz nX Lp m < 2 ^ w) :
    lanePackBits m + Lp < w ∧
    Lp < w ∧
    lanePackBits m < w ∧
    Nat.log 2 (lanePackJ (2 ^ m)) < w ∧
    2 * m + 2 < w ∧
    m + 2 < w ∧
    m < w ∧
    lanePackJ (2 ^ m) < 2 ^ w ∧
    lanePackQ (2 ^ m) < 2 ^ (w - 1) ∧
    2 ^ (lanePackBits m + Lp) < 2 ^ w ∧
    2 ^ Lp < 2 ^ w ∧
    2 ^ (m + 2) < 2 ^ w := by
  have hst : packPlanStaticSz nX Lp m ≤ packPlanHeapSz nX Lp m := Nat.le_add_right _ _
  have hpos_le : 2 ^ (lanePackBits m + Lp) ≤ packPlanNumPos nX Lp m := by
    unfold packPlanNumPos; exact Nat.le_mul_of_pos_left _ hnX
  have hpos_lt : packPlanNumPos nX Lp m < 2 ^ w := by
    have : packPlanNumPos nX Lp m ≤ packPlanNumV nX Lp m := by unfold packPlanNumV; omega
    have : packPlanNumV nX Lp m ≤ packPlanStaticSz nX Lp m := by unfold packPlanStaticSz; omega
    omega
  have h2L : 2 ^ (lanePackBits m + Lp) < 2 ^ w := lt_of_le_of_lt hpos_le hpos_lt
  have hLw : lanePackBits m + Lp < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L
  have hbits_def : lanePackBits m = m + 2 + m + Nat.log 2 (lanePackJ (2 ^ m)) := rfl
  have hJ_le : lanePackJ (2 ^ m) ≤ packPlanNumNP nX Lp m := by
    unfold packPlanNumNP
    have h1 : lanePackJ (2 ^ m) ≤ nX * lanePackJ (2 ^ m) := Nat.le_mul_of_pos_left _ hnX
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos Lp))
  have hJ_lt : lanePackJ (2 ^ m) < 2 ^ w := by
    have : packPlanNumNP nX Lp m ≤ packPlanNumV nX Lp m := by unfold packPlanNumV; omega
    have : packPlanNumV nX Lp m ≤ packPlanStaticSz nX Lp m := by unfold packPlanStaticSz; omega
    omega
  have hQ_le : lanePackQ (2 ^ m) ≤ nX * lanePackQ (2 ^ m) := Nat.le_mul_of_pos_left _ hnX
  have h2Q : 2 * lanePackQ (2 ^ m) < 2 ^ w := by
    have : 3 * (nX * lanePackQ (2 ^ m)) ≤ packPlanStaticSz nX Lp m := by
      unfold packPlanStaticSz; omega
    omega
  have hQ_half : lanePackQ (2 ^ m) < 2 ^ (w - 1) :=
    packPlan_half_of_two_mul_lt (by omega) h2Q
  have h2Lp : 2 ^ Lp < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2L
  have h2m2 : 2 ^ (m + 2) < 2 ^ w :=
    lt_trans (packColor_two_pow_add_two_lt_lanePackJ m) hJ_lt
  exact ⟨hLw, by omega, by omega, by omega, by omega, by omega, by omega,
    hJ_lt, hQ_half, h2L, h2Lp, h2m2⟩

/-- Explicit linear-in-`nX * 2 ^ Lp` upper bound on `packPlanHeapSz`. -/
lemma packPlanHeapSz_le_linear (nX Lp m : ℕ) :
    let d := 2 ^ m
    let J := lanePackJ d
    let Q := lanePackQ d
    let B := 2 ^ lanePackBits m
    let vC := J + B + 2 * (d * J * Q)
    packPlanHeapSz nX Lp m ≤
      12 + nX * 2 ^ Lp * (2 ^ (m + 2) + 3 * Q + 2 * (B * d) + 24 * (d * J * Q) +
        vC * (9 + packPlanPerVertHeap m)) := by
  intro d J Q B vC
  have hLp : 1 ≤ 2 ^ Lp := Nat.one_le_two_pow
  have hnX_le : nX ≤ nX * 2 ^ Lp := Nat.le_mul_of_pos_right nX hLp
  have hpos : packPlanNumPos nX Lp m = nX * 2 ^ Lp * B := by
    dsimp only [packPlanNumPos, B]; rw [pow_add]; ring
  have ha0 : packPlanNumA0 nX Lp m = nX * 2 ^ Lp * (B * d) := by
    dsimp only [packPlanNumA0, d]; rw [hpos]; ring
  have hnp : packPlanNumNP nX Lp m = nX * 2 ^ Lp * J := by
    dsimp only [packPlanNumNP, J, d]; ring
  have hng : packPlanNumG nX Lp m = nX * 2 ^ Lp * (d * J * Q) := by
    dsimp only [packPlanNumG, packPlanNumB, d, J, Q]; ring
  have hnv : packPlanNumV nX Lp m = nX * 2 ^ Lp * vC := by
    dsimp only [packPlanNumV, vC]; rw [hnp, hpos, hng]; ring
  have h1 : nX * 2 ^ (m + 2) ≤ nX * 2 ^ Lp * 2 ^ (m + 2) := Nat.mul_le_mul_right _ hnX_le
  have h2 : 3 * (nX * Q) ≤ 3 * (nX * 2 ^ Lp * Q) :=
    Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right Q hnX_le)
  have hQeq : lanePackQ (2 ^ m) = Q := rfl
  unfold packPlanHeapSz packPlanStaticSz
  rw [ha0, hng, hnv, hQeq]
  have hrhs : 12 + nX * 2 ^ Lp * (2 ^ (m + 2) + 3 * Q + 2 * (B * d) + 24 * (d * J * Q) +
        vC * (9 + packPlanPerVertHeap m)) =
      12 + nX * 2 ^ Lp * 2 ^ (m + 2) + 3 * (nX * 2 ^ Lp * Q) +
        2 * (nX * 2 ^ Lp * (B * d)) + 24 * (nX * 2 ^ Lp * (d * J * Q)) +
        9 * (nX * 2 ^ Lp * vC) + nX * 2 ^ Lp * vC * packPlanPerVertHeap m := by ring
  rw [hrhs]
  omega

/-- Scalar register abbreviations for `hBuildPackPlan` (all in `{49, 274} ∪ [78, 97] ∪ [220, 257]`).
-/
abbrev packPlanRLp : ℕ := 220
abbrev packPlanRTwoL : ℕ := 221
abbrev packPlanRTwoLp : ℕ := 222
abbrev packPlanRNumA0 : ℕ := 223
abbrev packPlanRNumNP : ℕ := 224
abbrev packPlanRNumB : ℕ := 225
abbrev packPlanRNumG : ℕ := 226
abbrev packPlanRNumV : ℕ := 227
abbrev packPlanRNpPos : ℕ := 228
abbrev packPlanRVTbl : ℕ := 229
abbrev packPlanRATbl : ℕ := 230
abbrev packPlanRSlotInv : ℕ := 231
abbrev packPlanRAArr : ℕ := 232
abbrev packPlanRSupArcs : ℕ := 233
abbrev packPlanRVertHdr : ℕ := 234
abbrev packPlanRDotTbl : ℕ := 235
abbrev packPlanRCdTbl : ℕ := 236
abbrev packPlanROldToNtt : ℕ := 237
abbrev packPlanROldToGam : ℕ := 238
abbrev packPlanRNttToGam : ℕ := 239
abbrev packPlanRGamToCd : ℕ := 240
abbrev packPlanRURel : ℕ := 241
abbrev packPlanRWRel : ℕ := 242

abbrev packPlanRP0 : ℕ := 243
abbrev packPlanRP1 : ℕ := 244
abbrev packPlanRP2 : ℕ := 245
abbrev packPlanRP3 : ℕ := 246
abbrev packPlanRP4 : ℕ := 247
abbrev packPlanRP5 : ℕ := 248
abbrev packPlanRP6 : ℕ := 249
abbrev packPlanRP7 : ℕ := 250
abbrev packPlanRP8 : ℕ := 251
abbrev packPlanRP9 : ℕ := 252
abbrev packPlanRP10 : ℕ := 253
abbrev packPlanRP11 : ℕ := 254
abbrev packPlanRP12 : ℕ := 255
abbrev packPlanRP13 : ℕ := 256
abbrev packPlanRP14 : ℕ := 257

/-- Environment slots initialized in Phase 0 and kept read-only in Phases 1–4. -/
def packPlanEnvClobs : List ℕ :=
  [220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231,
   232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242]

/-- Scratch slots used inside Phases 1–4 (disjoint from `packPlanEnvClobs` and `dvPlanPtr`). -/
def packPlanWorkClobs : List ℕ :=
  [78, 79, 80, 81, 82, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257]

/-- All scalar slots in `[32, 300)` that `hBuildPackPlan` may modify. -/
def packPlanClobs : List ℕ :=
  [dvHeap, dvPlanPtr] ++ packPlanEnvClobs ++ packPlanWorkClobs

/-- Every slot in `packPlanClobs` lies in `[32, 300)`. -/
lemma packPlanClobs_bounds : ∀ x ∈ packPlanClobs, 32 ≤ x ∧ x < 300 := by
  decide

/-- `packPlanClobs` is strictly disjoint from all persistent scalar slots. -/
lemma packPlanClobs_disjoint_persistent :
    ∀ x ∈ packPlanClobs,
      ¬ ((32 ≤ x ∧ x ≤ 48) ∨ (50 ≤ x ∧ x ≤ 60) ∨ (63 ≤ x ∧ x ≤ 75) ∨
        x = 164 ∨ (200 ≤ x ∧ x ≤ 211) ∨ (218 ≤ x ∧ x ≤ 219) ∨
        x = 265 ∨ (270 ≤ x ∧ x ≤ 273) ∨ x = 276) := by
  decide

end PackPlanLayout

/-! ### §3: `packPlanWF`, `packPlanFr`, and `packPlanRuns` Micro-Lemmas -/

section PackPlanMicro

/-- Decidable check that all `HExpr` variable slots lie in `[32, 300)`. -/
def packPlanVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => packPlanVarsInB e1 && packPlanVarsInB e2
  | .load e => packPlanVarsInB e
  | .descr e => packPlanVarsInB e

lemma packPlan_varsIn {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, packPlanVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [packPlanVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [packPlanVarsInB, Bool.and_eq_true] at h
    exact ⟨packPlan_varsIn h300 h.1, packPlan_varsIn h300 h.2⟩
  | .load e, h => packPlan_varsIn (e := e) h300 h
  | .descr e, h => packPlan_varsIn (e := e) h300 h

/-- Bundled `AllSlotsLt`, `maxConst ≤ K`, and `NoStoreOut` predicate. -/
def packPlanWF (K : ℕ) (s : MemStmt) : Prop :=
  (∀ w, 32 ≤ 2 ^ w → 300 ≤ 2 ^ w → s.AllSlotsLt (2 ^ w)) ∧
  s.maxConst ≤ K ∧
  s.NoStoreOut = true

lemma packPlanWF_mono {K1 K2 : ℕ} {s : MemStmt} (hK : K1 ≤ K2) (h : packPlanWF K1 s) :
    packPlanWF K2 s :=
  ⟨h.1, le_trans h.2.1 hK, h.2.2⟩

lemma packPlanWF_nop (K : ℕ) : packPlanWF K .nop :=
  ⟨fun _ _ _ => trivial, Nat.zero_le K, rfl⟩

lemma packPlanWF_seq {K : ℕ} {s1 s2 : MemStmt} (h1 : packPlanWF K s1) (h2 : packPlanWF K s2) :
    packPlanWF K (.seq s1 s2) :=
  ⟨fun w h32 h300 => ⟨h1.1 w h32 h300, h2.1 w h32 h300⟩,
   max_le h1.2.1 h2.2.1,
   by simp [MemStmt.NoStoreOut, h1.2.2, h2.2.2]⟩

lemma packPlanWF_assign {K dst : ℕ} {e : HExpr} (hd : dst < 300) (hsp : e.depth ≤ 32)
    (hv : packPlanVarsInB e = true) (hc : e.maxConst ≤ K) :
    packPlanWF K (hAssign dst e) :=
  ⟨fun w h32 h300 => hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h300) h32 hsp
      (packPlan_varsIn h300 hv),
   by rw [hAssign_maxConst]; exact hc,
   hAssign_noStoreOut dst e⟩

lemma packPlanWF_store {K : ℕ} {a v : HExpr} (ha : a.depth ≤ 32) (hv : 1 + v.depth ≤ 32)
    (va : packPlanVarsInB a = true) (vv : packPlanVarsInB v = true)
    (ca : a.maxConst ≤ K) (cv : v.maxConst ≤ K) :
    packPlanWF K (hStore a v) :=
  ⟨fun w h32 h300 => hStore_allSlotsLt w a v h32 ha hv
      (packPlan_varsIn h300 va) (packPlan_varsIn h300 vv),
   by rw [hStore_maxConst]; exact max_le ca cv,
   hStore_noStoreOut a v⟩

lemma packPlanWF_ifZero {K : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (de : e.depth ≤ 32) (ve : packPlanVarsInB e = true) (ce : e.maxConst ≤ K)
    (h1 : packPlanWF K s1) (h2 : packPlanWF K s2) :
    packPlanWF K (hIfZero e s1 s2) :=
  ⟨fun w h32 h300 => hIfZero_allSlotsLt w e s1 s2 h32 de (packPlan_varsIn h300 ve)
      (h1.1 w h32 h300) (h2.1 w h32 h300),
   by rw [hIfZero_maxConst]; exact max_le ce (max_le h1.2.1 h2.2.1),
   hIfZero_noStoreOut e h1.2.2 h2.2.2⟩

lemma packPlanWF_for {K idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 ≤ K) (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (dlo : lo.depth ≤ 32) (dhi : hi.depth ≤ 32)
    (vlo : packPlanVarsInB lo = true) (vhi : packPlanVarsInB hi = true)
    (clo : lo.maxConst ≤ K) (chi : hi.maxConst ≤ K) (hB : packPlanWF K body) :
    packPlanWF K (hForRange idx bnd lo hi body) :=
  ⟨fun w h32 h300 => hForRange_allSlotsLt w idx bnd lo hi body h32
      ⟨hi1.1, lt_of_lt_of_le hi1.2 h300⟩ (lt_of_lt_of_le hb h300) dlo dhi
      (packPlan_varsIn h300 vlo) (packPlan_varsIn h300 vhi) (hB.1 w h32 h300),
   by rw [hForRange_maxConst]; exact max_le clo (max_le chi (max_le h1 hB.2.1)),
   hForRange_noStoreOut idx bnd lo hi hB.2.2⟩

lemma packPlan_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma packPlan_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Fast Boolean subset/membership helpers for `List ℕ` clobber sets. -/
def packPlanSubB (l1 l2 : List ℕ) : Bool := l1.all (fun x => l2.contains x)
def packPlanNotInB (x : ℕ) (l : List ℕ) : Bool := !l.contains x
def packPlanAllLt300B (l : List ℕ) : Bool := l.all (fun x => decide (x < 300))

lemma packPlan_notMem_of_B {x : ℕ} {l : List ℕ} (h : packPlanNotInB x l = true) : x ∉ l := by
  simp only [packPlanNotInB, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h

lemma packPlan_notMem_sub {l1 l2 : List ℕ} (hs : packPlanSubB l1 l2 = true)
    {x : ℕ} (hx : x ∉ l2) : x ∉ l1 := by
  intro h1
  simp only [packPlanSubB, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
  exact hx (hs x h1)

lemma packPlan_notMem_ge300 {l : List ℕ} (hl : packPlanAllLt300B l = true)
    {x : ℕ} (hx : 300 ≤ x) : x ∉ l := by
  intro hm
  simp only [packPlanAllLt300B, List.all_eq_true, decide_eq_true_eq] at hl
  have := hl x hm; omega

/-- Frame relation: `wm'` equals `wm` on `[32, ∞)` outside `cl` and `[lo, hi)`. -/
def packPlanFr (cl : List ℕ) (lo hi : ℕ) (wm wm' : ℕ → ℕ) : Prop :=
  ∀ x, 32 ≤ x → x ∉ cl → (x < lo ∨ hi ≤ x) → wm' x = wm x

lemma packPlanFr_refl (cl : List ℕ) (lo hi : ℕ) (wm : ℕ → ℕ) :
    packPlanFr cl lo hi wm wm := fun _ _ _ _ => rfl

lemma packPlanFr_of_ge32 {cl : List ℕ} {lo hi : ℕ} {wm wm' : ℕ → ℕ}
    (h : ∀ x, 32 ≤ x → wm' x = wm x) : packPlanFr cl lo hi wm wm' :=
  fun x hx _ _ => h x hx

lemma packPlanFr_of_reg {dst : ℕ} {cl : List ℕ} {lo hi : ℕ} {wm wm' : ℕ → ℕ}
    (hd : cl.contains dst = true) (h : ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :
    packPlanFr cl lo hi wm wm' := fun x hx hnot _ =>
  h x hx fun heq => hnot (heq ▸ (by simpa using hd))

lemma packPlanFr_of_addr {addr lo hi : ℕ} {cl : List ℕ} {wm wm' : ℕ → ℕ}
    (hlo : lo ≤ addr) (hhi : addr < hi) (h : ∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) :
    packPlanFr cl lo hi wm wm' := fun x hx _ hrg =>
  h x hx (by omega)

lemma packPlanFr_widen {cl1 cl2 : List ℕ} {lo1 hi1 lo2 hi2 : ℕ} {wm wm' : ℕ → ℕ}
    (hs : packPlanSubB cl1 cl2 = true) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : packPlanFr cl1 lo1 hi1 wm wm') : packPlanFr cl2 lo2 hi2 wm wm' :=
  fun x hx hnot hrg => h x hx (packPlan_notMem_sub hs hnot) (by omega)

lemma packPlanFr_widen_empty {cl1 cl2 : List ℕ} {lo2 hi2 : ℕ} {wm wm' : ℕ → ℕ}
    (hs : packPlanSubB cl1 cl2 = true)
    (h : packPlanFr cl1 0 0 wm wm') : packPlanFr cl2 lo2 hi2 wm wm' :=
  fun x hx hnot _ => h x hx (packPlan_notMem_sub hs hnot) (Or.inr (Nat.zero_le x))

lemma packPlanFr_trans {cl : List ℕ} {lo hi : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (h1 : packPlanFr cl lo hi w0 w1) (h2 : packPlanFr cl lo hi w1 w2) :
    packPlanFr cl lo hi w0 w2 :=
  fun x hx hnot hrg => (h2 x hx hnot hrg).trans (h1 x hx hnot hrg)

lemma packPlanFr_reg {cl : List ℕ} {lo hi s : ℕ} {wm wm' : ℕ → ℕ}
    (h : packPlanFr cl lo hi wm wm') (hlo : lo = hi ∨ 300 ≤ lo)
    (hs : 32 ≤ s ∧ s < 300) (hn : packPlanNotInB s cl = true) : wm' s = wm s :=
  h s hs.1 (packPlan_notMem_of_B hn) (by rcases hlo with rfl | h3 <;> omega)

lemma packPlanFr_heap {cl : List ℕ} {lo hi x : ℕ} {wm wm' : ℕ → ℕ}
    (h : packPlanFr cl lo hi wm wm') (hcl : packPlanAllLt300B cl = true)
    (hx : 300 ≤ x) (hrg : x < lo ∨ hi ≤ x) : wm' x = wm x :=
  h x (by omega) (packPlan_notMem_ge300 hcl hx) hrg

/-- Hoare-style total-correctness predicate for `outMem`-preserving `MemStmt` execution. -/
def packPlanRuns (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (wm om : ℕ → ℕ)
    (cost : ℕ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∀ rem, cost ≤ rem → ∃ wm' rem',
    evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
    rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ Q wm'

lemma packPlan_mono {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {c1 c2 : ℕ} {Q1 Q2 : (ℕ → ℕ) → Prop} (hc : c1 ≤ c2)
    (h : packPlanRuns w R A u Dc s wm om c1 Q1)
    (hQ : ∀ wm', (∀ a, wm' a < 2 ^ w) → Q1 wm' → Q2 wm') :
    packPlanRuns w R A u Dc s wm om c2 Q2 := by
  intro rem hrem
  obtain ⟨wm', rem', hev, hr, hwm', hq⟩ := h rem (le_trans hc hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hc rem) hr, hwm', hQ wm' hwm' hq⟩

lemma packPlan_cost {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm om : ℕ → ℕ}
    {c1 c2 : ℕ} {Q : (ℕ → ℕ) → Prop} (hc : c1 ≤ c2)
    (h : packPlanRuns w R A u Dc s wm om c1 Q) :
    packPlanRuns w R A u Dc s wm om c2 Q :=
  packPlan_mono hc h fun _ _ hq => hq

lemma packPlan_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) {Q : (ℕ → ℕ) → Prop} (hQ : Q wm) :
    packPlanRuns w R A u Dc .nop wm om 0 Q :=
  fun rem _ => ⟨wm, rem, by rw [evalMemStmt], le_rfl, hwm, hQ⟩

lemma packPlan_seq {w R A u : ℕ} {Dc : ℕ → ℕ} {s1 s2 : MemStmt} {wm om : ℕ → ℕ}
    {c1 c2 : ℕ} {Q1 Q2 : (ℕ → ℕ) → Prop} (hw : 1 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : packPlanRuns w R A u Dc s1 wm om c1 Q1)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → Q1 wm1 → packPlanRuns w R A u Dc s2 wm1 om c2 Q2) :
    packPlanRuns w R A u Dc (.seq s1 s2) wm om (c1 + c2) Q2 := by
  intro rem hrem
  obtain ⟨w1, r1, e1, hr1, hw1, hq1⟩ := h1 rem (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hq2⟩ := h2 w1 hw1 hq1 r1 (by omega)
  exact ⟨w2, r2, hMemStmt_seq_eq hw hwm e1 e2, by omega, hw2, hq2⟩

lemma packPlan_ifZero_raw {w R A u : ℕ} {Dc : ℕ → ℕ} {e : HExpr} {s1 s2 : MemStmt}
    {wm om : ℕ → ℕ} {ce cB val : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (hsp : e.depth ≤ 32) (hv : packPlanVarsInB e = true)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hce : hExprCost w e + 24 ≤ ce)
    (hT : val = 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s1 wm1 om cB Q)
    (hE : val ≠ 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s2 wm1 om cB Q) :
    packPlanRuns w R A u Dc (hIfZero e s1 s2) wm om (ce + cB) Q := by
  intro rem hrem
  have hw1 : 1 ≤ w := by omega
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) (packPlan_512 hw)
  obtain ⟨w1, r1, e1, hr1, hv1, hf1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw1 e 0 wm om rem val (by omega)
      (packPlan_varsIn h300 hv) hwm hl hev (by omega)
  have hw1_lt := (evalMemStmt_props w R A u Dc hw1 rem _ wm om w1 om r1 e1 hwm).2
  have hge : ∀ a, 32 ≤ a → w1 a = wm a := fun a ha => hf1 a (Or.inr (by omega))
  by_cases h0 : val = 0
  · obtain ⟨w2, r2, e2, hr2, hw2, hq2⟩ := hT h0 w1 hw1_lt hge (r1 - 18) (by omega)
    have eif : evalMemStmt w R A u Dc (.ifZero 0 s1 s2) w1 om r1 = some (w2, om, r2) := by
      rw [evalMemStmt, if_neg (by omega), hv1, if_pos h0, e2]
    exact ⟨w2, r2, hMemStmt_seq_eq hw1 hwm e1 eif, by omega, hw2, hq2⟩
  · obtain ⟨w2, r2, e2, hr2, hw2, hq2⟩ := hE h0 w1 hw1_lt hge (r1 - 24) (by omega)
    have eif : evalMemStmt w R A u Dc (.ifZero 0 s1 s2) w1 om r1 = some (w2, om, r2) := by
      rw [evalMemStmt, if_neg (by omega), hv1, if_neg h0, e2]
    exact ⟨w2, r2, hMemStmt_seq_eq hw1 hwm e1 eif, by omega, hw2, hq2⟩

lemma packPlan_ifV {w R A u : ℕ} {Dc : ℕ → ℕ} {s : ℕ} {s1 s2 : MemStmt}
    {wm om : ℕ → ℕ} {cB val : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (hs : 32 ≤ s ∧ s < 300) (hval : wm s = val)
    (hT : val = 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s1 wm1 om cB Q)
    (hE : val ≠ 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s2 wm1 om cB Q) :
    packPlanRuns w R A u Dc (hIfZero (eV s) s1 s2) wm om (50 + cB) Q :=
  packPlan_ifZero_raw hw hwm (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs])
    trivial (by rw [evalHExpr_var, hval]) (by dsimp [hExprCost]; omega) hT hE

private lemma ppl_xor_eq_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hk
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp [ha, hb] at hk ⊢
  · rintro rfl; exact Nat.xor_self a

lemma packPlan_ifEqC {w R A u : ℕ} {Dc : ℕ → ℕ} {s c : ℕ} {s1 s2 : MemStmt}
    {wm om : ℕ → ℕ} {cB val : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (hs : 32 ≤ s ∧ s < 300)
    (hval : wm s = val) (hc : c < 2 ^ w)
    (hT : val = c → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s1 wm1 om cB Q)
    (hE : val ≠ c → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc s2 wm1 om cB Q) :
    packPlanRuns w R A u Dc (hIfZero (eXor (eV s) (eC c)) s1 s2) wm om (120 + cB) Q :=
  packPlan_ifZero_raw hw hwm (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs])
    ⟨trivial, trivial⟩
    (evalHExpr_xor (by rw [evalHExpr_var, hval]) (evalHExpr_const hc))
    (by dsimp [hExprCost]; omega)
    (fun h0 => hT ((ppl_xor_eq_zero_iff val c).mp h0))
    (fun h0 => hE (fun heq => h0 ((ppl_xor_eq_zero_iff val c).mpr heq)))

lemma packPlan_ifLtV {w R A u : ℕ} {Dc : ℕ → ℕ} {s1 s2 : ℕ} {stGe stLt : MemStmt}
    {wm om : ℕ → ℕ} {cB v1 v2 : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hv1 : wm s1 = v1) (hv2 : wm s2 = v2)
    (hGe : v2 ≤ v1 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc stGe wm1 om cB Q)
    (hLt : v1 < v2 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc stLt wm1 om cB Q) :
    packPlanRuns w R A u Dc (hIfZero (eUlt (eV s1) (eV s2)) stGe stLt) wm om (120 + cB) Q :=
  packPlan_ifZero_raw hw hwm (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩
    (evalHExpr_ult (by rw [evalHExpr_var, hv1]) (by rw [evalHExpr_var, hv2]))
    (by dsimp [hExprCost]; omega)
    (fun h0 => hGe (by by_cases h : v1 < v2 <;> simp [h] at h0; omega))
    (fun h0 => hLt (by by_cases h : v1 < v2 <;> simp [h] at h0; exact h))

lemma packPlan_ifAndV {w R A u : ℕ} {Dc : ℕ → ℕ} {s1 s2 : ℕ} {stZ stNZ : MemStmt}
    {wm om : ℕ → ℕ} {cB v1 v2 : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (hv1 : wm s1 = v1) (hv2 : wm s2 = v2)
    (hZ : v1 &&& v2 = 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc stZ wm1 om cB Q)
    (hNZ : v1 &&& v2 ≠ 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPlanRuns w R A u Dc stNZ wm1 om cB Q) :
    packPlanRuns w R A u Dc (hIfZero (eAnd (eV s1) (eV s2)) stZ stNZ) wm om (120 + cB) Q :=
  packPlan_ifZero_raw hw hwm (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs1, hs2])
    ⟨trivial, trivial⟩
    (evalHExpr_band (by rw [evalHExpr_var, hv1]) (by rw [evalHExpr_var, hv2]))
    (by dsimp [hExprCost]; omega) hZ hNZ

/-- Forward-indexed `hForRange idx bnd (eC 0) hiE body` rule returning `packPlanRuns`. -/
lemma packPlan_for0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hiE : HExpr) (body : MemStmt) (stepC hi : ℕ)
    (hns : body.NoStoreOut = true)
    (hhi_d : hiE.depth ≤ 32) (hhi_v : packPlanVarsInB hiE = true)
    (hhi_c : hExprCost w hiE ≤ 24)
    {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idx → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) → P k w1 → P k w2)
    (hP0 : P 0 wm)
    (hStep : ∀ k w1 om1, k < hi → (∀ a, w1 a < 2 ^ w) → w1 idx = k → w1 bnd = hi → P k w1 →
      packPlanRuns w R A u Dc body w1 om1 stepC
        (fun w2 => w2 idx = k ∧ w2 bnd = hi ∧ P (k + 1) w2)) :
    packPlanRuns w R A u Dc (hForRange idx bnd (eC 0) hiE body) wm om
      (hi * (stepC + 174) + 126) (P hi) := by
  intro rem hrem
  have hw1 : 1 ≤ w := by omega
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) (packPlan_512 hw)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ hi ∧ w' idx = hi - n ∧ w' bnd = hi ∧ P (hi - n) w'
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w hiE + 24) +
      ((hi - 0) * (stepC + 174) + 36) ≤ hi * (stepC + 174) + 126 := by
    rw [Nat.sub_zero]; dsimp only [hExprCost]; omega
  obtain ⟨wm', om', rem', hev, hr, hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      hw1 idx bnd ⟨hidx.1, lt_of_lt_of_le hidx.2 h300⟩ ⟨hbnd.1, lt_of_lt_of_le hbnd.2 h300⟩
      hne (eC 0) hiE body stepC (by simp [HExpr.depth]) hhi_d trivial
      (packPlan_varsIn h300 hhi_v) wm om rem 0 hi hwm trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hhi_ev (Nat.zero_le _) hhi_w Inv
      (fun n w1 w2 heq ⟨hn, hi1, hb1, hp⟩ =>
        ⟨hn, (heq idx hidx.1).symm.trans hi1, (heq bnd hbnd.1).symm.trans hb1,
         hP_fr _ w1 w2 (fun a ha _ _ => heq a ha) hp⟩)
      (fun w2 heq => by
        rw [Nat.sub_zero]
        refine ⟨le_rfl, ?_, ?_, ?_⟩
        · rw [heq idx hidx.1, Function.update_of_ne hne, Function.update_self, Nat.sub_self]
        · rw [heq bnd hbnd.1, Function.update_self]
        · rw [Nat.sub_self]
          exact hP_fr 0 wm w2 (fun a ha h1 h2 => by
            rw [heq a ha, Function.update_of_ne h2, Function.update_of_ne h1]) hP0)
      (fun n w' ⟨hn, hi1, hb1, _⟩ => ⟨hb1, hi1, fun hp => by omega⟩)
      (fun n w1 om1 r1 hpos ⟨hn, hi1, hb1, hp⟩ hw1_lt hr1 => by
        obtain ⟨w2, r2, e2, hr2, _, hwi, hwb, hp2⟩ :=
          hStep (hi - n) w1 om1 (by omega) hw1_lt hi1 hb1 hp r1 hr1
        have hsucc : hi - (n - 1) = hi - n + 1 := by omega
        refine ⟨w2, om1, r2, e2, hr2, hwi.trans hi1.symm, hwb.trans hb1.symm,
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_self, hi1, hsucc]
        · rw [Function.update_of_ne hne.symm, hwb]
        · rw [hsucc]
          exact hP_fr _ w2 _ (fun a _ h1 _ => (Function.update_of_ne h1 _ _).symm) hp2)
      (le_trans hcost hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw1 hns hev
  rw [hom] at hev
  have hwm' := (evalMemStmt_props w R A u Dc hw1 rem _ wm om wm' om rem' hev hwm).2
  have hPf := hIF.2.2.2; rw [Nat.sub_zero] at hPf
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm', hPf⟩

lemma packPlan_for0C {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) (hi : ℕ) (body : MemStmt) (stepC : ℕ)
    (hns : body.NoStoreOut = true) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hhi_w : hi < 2 ^ w) (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) → P k w1 → P k w2)
    (hP0 : P 0 wm)
    (hStep : ∀ k w1 om1, k < hi → (∀ a, w1 a < 2 ^ w) → w1 idx = k → w1 bnd = hi → P k w1 →
      packPlanRuns w R A u Dc body w1 om1 stepC
        (fun w2 => w2 idx = k ∧ w2 bnd = hi ∧ P (k + 1) w2)) :
    packPlanRuns w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) wm om
      (hi * (stepC + 174) + 126) (P hi) :=
  packPlan_for0 hw idx bnd hidx hbnd hne (eC hi) body stepC hi hns
    (by simp [HExpr.depth]) rfl (by dsimp [hExprCost]; omega) hwm hhi_w
    (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩) P hP_fr hP0 hStep

lemma packPlan_for0V {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hhiS : 32 ≤ hiS ∧ hiS < 300) (hne : idx ≠ bnd) (hneH : hiS ≠ idx)
    (hi : ℕ) (body : MemStmt) (stepC : ℕ)
    (hns : body.NoStoreOut = true) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hhi_eq : wm hiS = hi) (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) → P k w1 → P k w2)
    (hP0 : P 0 wm)
    (hStep : ∀ k w1 om1, k < hi → (∀ a, w1 a < 2 ^ w) → w1 idx = k → w1 bnd = hi → P k w1 →
      packPlanRuns w R A u Dc body w1 om1 stepC
        (fun w2 => w2 idx = k ∧ w2 bnd = hi ∧ P (k + 1) w2)) :
    packPlanRuns w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body) wm om
      (hi * (stepC + 174) + 126) (P hi) :=
  packPlan_for0 hw idx bnd hidx hbnd hne (eV hiS) body stepC hi hns
    (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hhiS]) (by dsimp [hExprCost]; omega)
    hwm (hhi_eq ▸ hwm hiS)
    (fun w1 hf => ⟨trivial, by rw [evalHExpr_var, hf hiS hhiS.1 hneH, hhi_eq]⟩)
    P hP_fr hP0 hStep

/-- Generic `hAssign` and `hStore` wrappers returning `packPlanRuns`. -/
lemma packPlan_aRaw {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst : ℕ) (e : HExpr) (cost val : ℕ)
    (hsp : e.depth ≤ 32) (hv : packPlanVarsInB e = true)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ cost) :
    packPlanRuns w R A u Dc (hAssign dst e) wm om cost
      (fun w' => w' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  intro rem hrem
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) (packPlan_512 hw)
  obtain ⟨w', r', he, hr, hw', hv', hf'⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e) (om := om) (rem := rem)
      (by omega) hsp (packPlan_varsIn h300 hv) hwm hl hev (le_trans hc hrem)
  exact ⟨w', r', he, le_trans (Nat.sub_le_sub_left hc rem) hr, hw', hv', hf'⟩

lemma packPlan_sRaw {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (aE vE : HExpr) (cost addr val : ℕ)
    (h1 : aE.depth ≤ 32) (h2 : 1 + vE.depth ≤ 32)
    (va : packPlanVarsInB aE = true) (vv : packPlanVarsInB vE = true)
    (la : aE.LoadsGe 32 w R A Dc wm) (lv : vE.LoadsGe 32 w R A Dc wm)
    (ea : evalHExpr w R A Dc wm aE = some addr) (ev : evalHExpr w R A Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ cost) :
    packPlanRuns w R A u Dc (hStore aE vE) wm om cost
      (fun w' => w' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → w' x = wm x) := by
  intro rem hrem
  have h300 : 300 ≤ 2 ^ w := le_trans (by decide) (packPlan_512 hw)
  obtain ⟨w', r', he, hr, hw', hv', hf'⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (by omega) h1 h2
      (packPlan_varsIn h300 va) (packPlan_varsIn h300 vv) hwm la lv ea ev (le_trans hc hrem)
  exact ⟨w', r', he, le_trans (Nat.sub_le_sub_left hc rem) hr, hw', hv', hf'⟩

private lemma ppl_evV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by rw [evalHExpr_var, h]

lemma packPlan_aC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst c : ℕ) (hc : c < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eC c)) wm om 50
      (fun w' => w' dst = c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 50 c (by simp [HExpr.depth]) rfl trivial
    (evalHExpr_const hc) (by dsimp [hExprCost]; omega)

lemma packPlan_aV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) :
    packPlanRuns w R A u Dc (hAssign dst (eV s)) wm om 50
      (fun w' => w' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 50 v (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs])
    trivial (ppl_evV hv) (by dsimp [hExprCost]; omega)

lemma packPlan_aAddC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hlt : v + c < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm om 120
      (fun w' => w' dst = v + c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v + c) (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs])
    ⟨trivial, trivial⟩ (evalHExpr_add (ppl_evV hv) (evalHExpr_const (by omega)) hlt)
    (by dsimp [hExprCost]; omega)

lemma packPlan_aAddV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hlt : v1 + v2 < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 + v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 + v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (evalHExpr_add (ppl_evV h1) (ppl_evV h2) hlt) (by dsimp [hExprCost]; omega)

lemma packPlan_aSubC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hle : c ≤ v) :
    packPlanRuns w R A u Dc (hAssign dst (eSub (eV s) (eC c))) wm om 120
      (fun w' => w' dst = v - c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have hv_w : v < 2 ^ w := hv ▸ hwm s
  exact packPlan_aRaw hw hwm dst _ 120 (v - c) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_sub (ppl_evV hv) (evalHExpr_const (by omega)) hv_w (by omega) hle)
    (by dsimp [hExprCost]; omega)

lemma packPlan_aSubV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hle : v2 ≤ v1) :
    packPlanRuns w R A u Dc (hAssign dst (eSub (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 - v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 - v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (evalHExpr_sub (ppl_evV h1) (ppl_evV h2) (h1 ▸ hwm s1) (h2 ▸ hwm s2) hle)
    (by dsimp [hExprCost]; omega)

lemma packPlan_aAndC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hc : c < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eAnd (eV s) (eC c))) wm om 120
      (fun w' => w' dst = v &&& c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v &&& c) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_band (ppl_evV hv) (evalHExpr_const hc)) (by dsimp [hExprCost]; omega)

lemma packPlan_aAndV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) :
    packPlanRuns w R A u Dc (hAssign dst (eAnd (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 &&& v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 &&& v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (evalHExpr_band (ppl_evV h1) (ppl_evV h2)) (by dsimp [hExprCost]; omega)

lemma packPlan_aXorV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) :
    packPlanRuns w R A u Dc (hAssign dst (eXor (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 ^^^ v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 ^^^ v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (evalHExpr_xor (ppl_evV h1) (ppl_evV h2)) (by dsimp [hExprCost]; omega)

lemma packPlan_aShlC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hc : c < w) (hlt : v * 2 ^ c < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eShl (eV s) (eC c))) wm om 120
      (fun w' => w' dst = v * 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v * 2 ^ c) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩
    (hEvalHExpr_shl (ppl_evV hv) (evalHExpr_const (lt_trans hc Nat.lt_two_pow_self)) hc hlt)
    (by dsimp [hExprCost]; omega)

lemma packPlan_aShlV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hv2 : v2 < w) (hlt : v1 * 2 ^ v2 < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 * 2 ^ v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 * 2 ^ v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (hEvalHExpr_shl (ppl_evV h1) (ppl_evV h2) hv2 hlt) (by dsimp [hExprCost]; omega)

lemma packPlan_aPow2V {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hvw : v < w) :
    packPlanRuns w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) wm om 120
      (fun w' => w' dst = 2 ^ v ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have h1 : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  have hlt : 1 * 2 ^ v < 2 ^ w := by
    rw [one_mul]; exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hvw
  have he := hEvalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (evalHExpr_const h1) (ppl_evV hv) hvw hlt
  rw [one_mul] at he
  exact packPlan_aRaw hw hwm dst _ 120 (2 ^ v) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩ he (by dsimp [hExprCost]; omega)

lemma packPlan_aShrC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hc : c < w) :
    packPlanRuns w R A u Dc (hAssign dst (eShr (eV s) (eC c))) wm om 120
      (fun w' => w' dst = v >>> c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v >>> c) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_shr (ppl_evV hv) (evalHExpr_const (lt_trans hc Nat.lt_two_pow_self))
      hc (hv ▸ hwm s))
    (by dsimp [hExprCost]; omega)

lemma packPlan_aShrV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (hv2 : v2 < w) :
    packPlanRuns w R A u Dc (hAssign dst (eShr (eV s1) (eV s2))) wm om 120
      (fun w' => w' dst = v1 >>> v2 ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 120 (v1 >>> v2) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨trivial, trivial⟩
    (evalHExpr_shr (ppl_evV h1) (ppl_evV h2) hv2 (h1 ▸ hwm s1)) (by dsimp [hExprCost]; omega)

lemma packPlan_aMulC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {v : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hv : wm s = v) (hch : c < 2 ^ (w - 1)) (hlt : v * c < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eMul (eV s) (eC c))) wm om (66 * w + 150)
      (fun w' => w' dst = v * c ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have hc_w : c < 2 ^ w := lt_of_lt_of_le hch (Nat.pow_le_pow_right (by decide) (by omega))
  exact packPlan_aRaw hw hwm dst _ (66 * w + 150) (v * c) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩
    (evalHExpr_mul (ppl_evV hv) (evalHExpr_const hc_w) hlt hch) (by dsimp [hExprCost]; omega)

lemma packPlan_aAddMulC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst bS iS c : ℕ) {bv iv : ℕ}
    (hb : 32 ≤ bS ∧ bS < 300) (hi : 32 ≤ iS ∧ iS < 300)
    (hbv : wm bS = bv) (hiv : wm iS = iv) (hc : c < 256) (hlt : bv + c * iv < 2 ^ w) :
    packPlanRuns w R A u Dc (hAssign dst (eAdd (eV bS) (eMul (eV iS) (eC c)))) wm om
      (66 * w + 210)
      (fun w' => w' dst = bv + c * iv ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have hch : c < 2 ^ (w - 1) := lt_of_lt_of_le hc (packPlan_256_half hw)
  have hc_w : c < 2 ^ w := lt_of_lt_of_le (by omega) (packPlan_512 hw)
  have hm : evalHExpr w R A Dc wm (eMul (eV iS) (eC c)) = some (c * iv) := by
    rw [Nat.mul_comm c iv]
    exact evalHExpr_mul (ppl_evV hiv) (evalHExpr_const hc_w) (by rw [Nat.mul_comm]; omega) hch
  exact packPlan_aRaw hw hwm dst _ (66 * w + 210) (bv + c * iv) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hb, hi]) ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (ppl_evV hbv) hm hlt) (by dsimp [hExprCost]; omega)

lemma packPlan_aLoadV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s : ℕ) {addr val : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (ha : wm s = addr) (h32 : 32 ≤ addr) (hm : wm addr = val) :
    packPlanRuns w R A u Dc (hAssign dst (eLoad (eV s))) wm om 80
      (fun w' => w' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) :=
  packPlan_aRaw hw hwm dst _ 80 val (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hs])
    ⟨trivial, addr, ppl_evV ha, h32⟩
    ((evalHExpr_load (ppl_evV ha)).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPlan_aLoadAddC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s c : ℕ) {bv val : ℕ}
    (hs : 32 ≤ s ∧ s < 300) (hb : wm s = bv) (h32 : 32 ≤ bv + c) (hlt : bv + c < 2 ^ w)
    (hm : wm (bv + c) = val) :
    packPlanRuns w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm om 140
      (fun w' => w' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have ea := evalHExpr_add (R := R) (A := A) (Dc := Dc)
    (ppl_evV hb) (evalHExpr_const (by omega)) hlt
  exact packPlan_aRaw hw hwm dst _ 140 val (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs]) ⟨⟨trivial, trivial⟩, bv + c, ea, h32⟩
    ((evalHExpr_load ea).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPlan_aLoadAddV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (dst s1 s2 : ℕ) {v1 v2 val : ℕ}
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    (h1 : wm s1 = v1) (h2 : wm s2 = v2) (h32 : 32 ≤ v1 + v2) (hlt : v1 + v2 < 2 ^ w)
    (hm : wm (v1 + v2) = val) :
    packPlanRuns w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm om 150
      (fun w' => w' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have ea := evalHExpr_add (R := R) (A := A) (Dc := Dc) (ppl_evV h1) (ppl_evV h2) hlt
  exact packPlan_aRaw hw hwm dst _ 150 val (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hs1, hs2]) ⟨⟨trivial, trivial⟩, v1 + v2, ea, h32⟩
    ((evalHExpr_load ea).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPlan_sVC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (p c : ℕ) {addr : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (ha : wm p = addr) (hc : c < 2 ^ w) :
    packPlanRuns w R A u Dc (hStore (eV p) (eC c)) wm om 80
      (fun w' => w' addr = c ∧ ∀ x, 32 ≤ x → x ≠ addr → w' x = wm x) :=
  packPlan_sRaw hw hwm _ _ 80 addr c (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hp]) rfl trivial trivial (ppl_evV ha) (evalHExpr_const hc)
    (by dsimp [hExprCost]; omega)

lemma packPlan_sVV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (p s : ℕ) {addr val : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hs : 32 ≤ s ∧ s < 300) (ha : wm p = addr) (hv : wm s = val) :
    packPlanRuns w R A u Dc (hStore (eV p) (eV s)) wm om 80
      (fun w' => w' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → w' x = wm x) :=
  packPlan_sRaw hw hwm _ _ 80 addr val (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hs]) trivial trivial
    (ppl_evV ha) (ppl_evV hv) (by dsimp [hExprCost]; omega)

lemma packPlan_sAddCC {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (p c v : ℕ) {bv : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hb : wm p = bv) (hlt : bv + c < 2 ^ w) (hv : v < 2 ^ w) :
    packPlanRuns w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) wm om 140
      (fun w' => w' (bv + c) = v ∧ ∀ x, 32 ≤ x → x ≠ bv + c → w' x = wm x) :=
  packPlan_sRaw hw hwm _ _ 140 (bv + c) v (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hp]) rfl ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (ppl_evV hb) (evalHExpr_const (by omega)) hlt) (evalHExpr_const hv)
    (by dsimp [hExprCost]; omega)

lemma packPlan_sAddCV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (p c s : ℕ) {bv val : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hs : 32 ≤ s ∧ s < 300)
    (hb : wm p = bv) (hlt : bv + c < 2 ^ w) (hv : wm s = val) :
    packPlanRuns w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) wm om 140
      (fun w' => w' (bv + c) = val ∧ ∀ x, 32 ≤ x → x ≠ bv + c → w' x = wm x) :=
  packPlan_sRaw hw hwm _ _ 140 (bv + c) val (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (ppl_evV hb) (evalHExpr_const (by omega)) hlt) (ppl_evV hv)
    (by dsimp [hExprCost]; omega)

lemma packPlan_sAddVV {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (p i s : ℕ) {bv iv val : ℕ}
    (hp : 32 ≤ p ∧ p < 300) (hi : 32 ≤ i ∧ i < 300) (hs : 32 ≤ s ∧ s < 300)
    (hb : wm p = bv) (hiv : wm i = iv) (hlt : bv + iv < 2 ^ w) (hv : wm s = val) :
    packPlanRuns w R A u Dc (hStore (eAdd (eV p) (eV i)) (eV s)) wm om 150
      (fun w' => w' (bv + iv) = val ∧ ∀ x, 32 ≤ x → x ≠ bv + iv → w' x = wm x) :=
  packPlan_sRaw hw hwm _ _ 150 (bv + iv) val (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (by simp [packPlanVarsInB, hp, hi]) (by simp [packPlanVarsInB, hs]) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (ppl_evV hb) (ppl_evV hiv) hlt) (ppl_evV hv) (by dsimp [hExprCost]; omega)

/-- Sequential writer of `wm rBase + off` for `off ∈ offs`, advancing `sPtr`. -/
def packPlanHWriteOffs (sPtr rBase : ℕ) : List ℕ → MemStmt
  | [] => .nop
  | off :: offs =>
    .seq (hStore (eV sPtr) (eAdd (eV rBase) (eC off)))
      (.seq (hAssign sPtr (eAdd (eV sPtr) (eC 1))) (packPlanHWriteOffs sPtr rBase offs))

lemma packPlanHWriteOffs_wf {K sPtr rBase : ℕ} (h1 : 1 ≤ K)
    (hp : 32 ≤ sPtr ∧ sPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300) :
    ∀ offs : List ℕ, (∀ x ∈ offs, x ≤ K) → packPlanWF K (packPlanHWriteOffs sPtr rBase offs)
  | [], _ => packPlanWF_nop K
  | off :: offs, ho =>
    packPlanWF_seq
      (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hb])
        (Nat.zero_le K) (by simp [HExpr.maxConst, ho off (by simp)]))
      (packPlanWF_seq
        (packPlanWF_assign hp.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp]) h1)
        (packPlanHWriteOffs_wf h1 hp hb offs fun x hx => ho x (by simp [hx])))

lemma packPlan_writeOffs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sPtr rBase : ℕ) (hp : 32 ≤ sPtr ∧ sPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hne : rBase ≠ sPtr) :
    ∀ (offs : List ℕ) {wm om : ℕ → ℕ} {ptr0 bv : ℕ},
      (∀ a, wm a < 2 ^ w) → wm sPtr = ptr0 → wm rBase = bv →
      300 ≤ ptr0 → ptr0 + offs.length < 2 ^ w → (∀ x ∈ offs, bv + x < 2 ^ w) →
      packPlanRuns w R A u Dc (packPlanHWriteOffs sPtr rBase offs) wm om (260 * offs.length)
        (fun w' => w' sPtr = ptr0 + offs.length ∧
          (∀ k : Fin offs.length, w' (ptr0 + k.val) = bv + offs[k.val]'k.isLt) ∧
          packPlanFr [sPtr] ptr0 (ptr0 + offs.length) wm w')
  | [], wm, om, ptr0, bv, hwm, hptr, _, _, _, _ =>
    packPlan_nop hwm ⟨by simpa using hptr, fun k => k.elim0, packPlanFr_refl _ _ _ _⟩
  | off :: offs, wm, om, ptr0, bv, hwm, hptr, hbv, h300, hlt, ho => by
    simp only [List.length_cons] at hlt ⊢
    have ho0 : bv + off < 2 ^ w := ho off (by simp)
    refine packPlan_cost (c1 := 140 + (120 + 260 * offs.length)) (by omega) ?_
    refine packPlan_seq (by omega) hwm
      (packPlan_sRaw hw hwm (eV sPtr) (eAdd (eV rBase) (eC off)) 140 ptr0 (bv + off)
        (by simp [HExpr.depth]) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hb])
        trivial ⟨trivial, trivial⟩ (ppl_evV hptr)
        (evalHExpr_add (ppl_evV hbv) (evalHExpr_const (by omega)) ho0)
        (by dsimp [hExprCost]; omega)) fun w1 hw1 ⟨hs1, hf1⟩ => ?_
    have hp1 : w1 sPtr = ptr0 := (hf1 sPtr hp.1 (by omega)).trans hptr
    refine packPlan_seq (by omega) hw1
      (packPlan_aAddC hw hw1 sPtr sPtr 1 hp hp1 (by omega)) fun w2 hw2 ⟨hp2, hf2⟩ => ?_
    have hb2 : w2 rBase = bv := (hf2 rBase hb.1 hne).trans ((hf1 rBase hb.1 (by omega)).trans hbv)
    refine packPlan_mono le_rfl
      (packPlan_writeOffs hw sPtr rBase hp hb hne offs hw2 hp2 hb2 (by omega) (by omega)
        (fun x hx => ho x (by simp [hx]))) fun w3 _ ⟨hp3, hget3, hf3⟩ => ?_
    refine ⟨by omega, fun k => ?_, fun x hx hnot hrg => ?_⟩
    · rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        dsimp only
        rw [Nat.add_zero, List.getElem_cons_zero]
        exact (hf3 ptr0 (by omega) (by simp; omega) (Or.inl (by omega))).trans
          ((hf2 ptr0 (by omega) (by omega)).trans hs1)
      | succ j =>
        have hj : j < offs.length := Nat.lt_of_succ_lt_succ hkv
        dsimp only
        rw [show ptr0 + (j + 1) = ptr0 + 1 + j by omega, List.getElem_cons_succ]
        exact hget3 ⟨j, hj⟩
    · have hnx : x ≠ sPtr := by simpa using hnot
      exact (hf3 x hx hnot (by omega)).trans ((hf2 x hx hnx).trans (hf1 x hx (by omega)))

/-- Sequential writer of `(ei, wm rBase + ei, dir)` triples, advancing `sPtr` by 3 each. -/
def packPlanHWriteSupSegs (sPtr rBase : ℕ) : List (ℕ × ℕ) → MemStmt
  | [] => .nop
  | (ei, dir) :: ps =>
    .seq (hStore (eV sPtr) (eC ei))
      (.seq (hStore (eAdd (eV sPtr) (eC 1)) (eAdd (eV rBase) (eC ei)))
        (.seq (hStore (eAdd (eV sPtr) (eC 2)) (eC dir))
          (.seq (hAssign sPtr (eAdd (eV sPtr) (eC 3)))
            (packPlanHWriteSupSegs sPtr rBase ps))))

lemma packPlanHWriteSupSegs_wf {K sPtr rBase : ℕ} (h3 : 3 ≤ K)
    (hp : 32 ≤ sPtr ∧ sPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p.1 ≤ K ∧ p.2 ≤ K) →
      packPlanWF K (packPlanHWriteSupSegs sPtr rBase ps)
  | [], _ => packPlanWF_nop K
  | (ei, dir) :: ps, hps => by
    have h0 := hps (ei, dir) (by simp)
    exact packPlanWF_seq
      (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hp]) rfl (Nat.zero_le K) h0.1)
      (packPlanWF_seq
        (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hb])
          (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst, h0.1]))
        (packPlanWF_seq
          (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
            (by simp [packPlanVarsInB, hp]) rfl (by simp [HExpr.maxConst]; omega) h0.2)
          (packPlanWF_seq
            (packPlanWF_assign hp.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp]) h3)
            (packPlanHWriteSupSegs_wf h3 hp hb ps fun x hx => hps x (by simp [hx])))))

lemma packPlan_writeSupSegs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sPtr rBase : ℕ) (hp : 32 ≤ sPtr ∧ sPtr < 300) (hb : 32 ≤ rBase ∧ rBase < 300)
    (hne : rBase ≠ sPtr) :
    ∀ (ps : List (ℕ × ℕ)) {wm om : ℕ → ℕ} {ptr0 bv : ℕ},
      (∀ a, wm a < 2 ^ w) → wm sPtr = ptr0 → wm rBase = bv →
      300 ≤ ptr0 → ptr0 + 3 * ps.length < 2 ^ w →
      (∀ p ∈ ps, bv + p.1 < 2 ^ w ∧ p.2 < 2 ^ w) →
      packPlanRuns w R A u Dc (packPlanHWriteSupSegs sPtr rBase ps) wm om (540 * ps.length)
        (fun w' => w' sPtr = ptr0 + 3 * ps.length ∧
          (∀ k : Fin ps.length,
            let t := ps[k.val]'k.isLt
            w' (ptr0 + 3 * k.val) = t.1 ∧
            w' (ptr0 + 3 * k.val + 1) = bv + t.1 ∧
            w' (ptr0 + 3 * k.val + 2) = t.2) ∧
          packPlanFr [sPtr] ptr0 (ptr0 + 3 * ps.length) wm w')
  | [], wm, om, ptr0, bv, hwm, hptr, _, _, _, _ =>
    packPlan_nop hwm ⟨by simpa using hptr, fun k => k.elim0, packPlanFr_refl _ _ _ _⟩
  | (ei, dir) :: ps, wm, om, ptr0, bv, hwm, hptr, hbv, h300, hlt, hps => by
    simp only [List.length_cons] at hlt ⊢
    have h0 := hps (ei, dir) (by simp)
    refine packPlan_cost (c1 := 80 + (200 + (140 + (120 + 540 * ps.length)))) (by omega) ?_
    refine packPlan_seq (by omega) hwm
      (packPlan_sVC hw hwm sPtr ei hp hptr (by omega)) fun w1 hw1 ⟨hs1, hf1⟩ => ?_
    have hp1 : w1 sPtr = ptr0 := (hf1 sPtr hp.1 (by omega)).trans hptr
    have hb1 : w1 rBase = bv := (hf1 rBase hb.1 (by omega)).trans hbv
    refine packPlan_seq (by omega) hw1
      (packPlan_sRaw hw hw1 (eAdd (eV sPtr) (eC 1)) (eAdd (eV rBase) (eC ei)) 200
        (ptr0 + 1) (bv + ei) (by simp [HExpr.depth]) (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, hb])
        ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
        (evalHExpr_add (ppl_evV hp1) (evalHExpr_const (by omega)) (by omega))
        (evalHExpr_add (ppl_evV hb1) (evalHExpr_const (by omega)) h0.1)
        (by dsimp [hExprCost]; omega)) fun w2 hw2 ⟨hs2, hf2⟩ => ?_
    have hp2 : w2 sPtr = ptr0 := (hf2 sPtr hp.1 (by omega)).trans hp1
    refine packPlan_seq (by omega) hw2
      (packPlan_sAddCC hw hw2 sPtr 2 dir hp hp2 (by omega) h0.2) fun w3 hw3 ⟨hs3, hf3⟩ => ?_
    have hp3 : w3 sPtr = ptr0 := (hf3 sPtr hp.1 (by omega)).trans hp2
    refine packPlan_seq (by omega) hw3
      (packPlan_aAddC hw hw3 sPtr sPtr 3 hp hp3 (by omega)) fun w4 hw4 ⟨hp4, hf4⟩ => ?_
    have hb4 : w4 rBase = bv :=
      (hf4 rBase hb.1 hne).trans ((hf3 rBase hb.1 (by omega)).trans
        ((hf2 rBase hb.1 (by omega)).trans hb1))
    refine packPlan_mono le_rfl
      (packPlan_writeSupSegs hw sPtr rBase hp hb hne ps hw4 hp4 hb4 (by omega) (by omega)
        (fun x hx => hps x (by simp [hx]))) fun w5 _ ⟨hp5, hget5, hf5⟩ => ?_
    refine ⟨by omega, fun k => ?_, fun x hx hnot hrg => ?_⟩
    · rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        dsimp only
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        refine ⟨?_, ?_, ?_⟩
        · exact (hf5 ptr0 (by omega) (by simp; omega) (Or.inl (by omega))).trans
            ((hf4 ptr0 (by omega) (by omega)).trans ((hf3 ptr0 (by omega) (by omega)).trans
              ((hf2 ptr0 (by omega) (by omega)).trans hs1)))
        · exact (hf5 (ptr0 + 1) (by omega) (by simp; omega) (Or.inl (by omega))).trans
            ((hf4 (ptr0 + 1) (by omega) (by omega)).trans
              ((hf3 (ptr0 + 1) (by omega) (by omega)).trans hs2))
        · exact (hf5 (ptr0 + 2) (by omega) (by simp; omega) (Or.inl (by omega))).trans
            ((hf4 (ptr0 + 2) (by omega) (by omega)).trans hs3)
      | succ j =>
        have hj : j < ps.length := Nat.lt_of_succ_lt_succ hkv
        have heq : ptr0 + 3 * (j + 1) = ptr0 + 3 + 3 * j := by omega
        dsimp only
        simp only [heq, List.getElem_cons_succ]
        exact hget5 ⟨j, hj⟩
    · have hnx : x ≠ sPtr := by simpa using hnot
      exact (hf5 x hx hnot (by omega)).trans ((hf4 x hx hnx).trans
        ((hf3 x hx (by omega)).trans ((hf2 x hx (by omega)).trans (hf1 x hx (by omega)))))

/-- 6-way dispatch on `wm rV ∈ {0, 1, 2, 3, 4, 5}`. -/
def packPlanHSwitch6 (rV : ℕ) (f : Fin 6 → MemStmt) : MemStmt :=
  hIfZero (eXor (eV rV) (eC 0)) (f 0)
    (hIfZero (eXor (eV rV) (eC 1)) (f 1)
      (hIfZero (eXor (eV rV) (eC 2)) (f 2)
        (hIfZero (eXor (eV rV) (eC 3)) (f 3)
          (hIfZero (eXor (eV rV) (eC 4)) (f 4) (f 5)))))

lemma packPlanHSwitch6_wf {K rV : ℕ} (h4 : 4 ≤ K) (hr : 32 ≤ rV ∧ rV < 300)
    (f : Fin 6 → MemStmt) (hf : ∀ v, packPlanWF K (f v)) :
    packPlanWF K (packPlanHSwitch6 rV f) := by
  have hif : ∀ (c : ℕ) (s1 s2 : MemStmt), c ≤ 4 → packPlanWF K s1 → packPlanWF K s2 →
      packPlanWF K (hIfZero (eXor (eV rV) (eC c)) s1 s2) := fun c _ _ hc h1 h2 =>
    packPlanWF_ifZero (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hr])
      (by simp [HExpr.maxConst]; omega) h1 h2
  exact hif 0 _ _ (by decide) (hf 0) (hif 1 _ _ (by decide) (hf 1)
    (hif 2 _ _ (by decide) (hf 2) (hif 3 _ _ (by decide) (hf 3)
      (hif 4 _ _ (by decide) (hf 4) (hf 5)))))

lemma packPlan_switch6 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (rV : ℕ) (hr : 32 ≤ rV ∧ rV < 300)
    (f : Fin 6 → MemStmt) (v₀ : Fin 6) (hv : wm rV = v₀.val) (cB : ℕ)
    {Q : (ℕ → ℕ) → Prop}
    (hrun : ∀ w1, (∀ a, w1 a < 2 ^ w) → (∀ a, 32 ≤ a → w1 a = wm a) →
      packPlanRuns w R A u Dc (f v₀) w1 om cB Q) :
    packPlanRuns w R A u Dc (packPlanHSwitch6 rV f) wm om (600 + cB) Q := by
  have h512 := packPlan_512 hw
  have hlt : ∀ c : ℕ, c ≤ 4 → c < 2 ^ w := fun c hc => by omega
  refine packPlan_cost (c1 := 120 + (120 + (120 + (120 + (120 + cB))))) (by omega) ?_
  refine packPlan_ifEqC hw hwm hr hv (hlt 0 (by decide))
    (fun h0 w1 hw1 hg1 => by
      have : v₀ = 0 := Fin.ext h0; subst this
      exact packPlan_cost (by omega) (hrun w1 hw1 hg1))
    (fun hn0 w1 hw1 hg1 => ?_)
  refine packPlan_ifEqC hw hw1 hr ((hg1 rV hr.1).trans hv) (hlt 1 (by decide))
    (fun h1 w2 hw2 hg2 => by
      have : v₀ = 1 := Fin.ext h1; subst this
      exact packPlan_cost (by omega) (hrun w2 hw2 fun a ha => (hg2 a ha).trans (hg1 a ha)))
    (fun hn1 w2 hw2 hg2 => ?_)
  refine packPlan_ifEqC hw hw2 hr ((hg2 rV hr.1).trans ((hg1 rV hr.1).trans hv))
    (hlt 2 (by decide))
    (fun h2 w3 hw3 hg3 => by
      have : v₀ = 2 := Fin.ext h2; subst this
      exact packPlan_cost (by omega) (hrun w3 hw3 fun a ha =>
        (hg3 a ha).trans ((hg2 a ha).trans (hg1 a ha))))
    (fun hn2 w3 hw3 hg3 => ?_)
  refine packPlan_ifEqC hw hw3 hr
    ((hg3 rV hr.1).trans ((hg2 rV hr.1).trans ((hg1 rV hr.1).trans hv)))
    (hlt 3 (by decide))
    (fun h3 w4 hw4 hg4 => by
      have : v₀ = 3 := Fin.ext h3; subst this
      exact packPlan_cost (by omega) (hrun w4 hw4 fun a ha =>
        (hg4 a ha).trans ((hg3 a ha).trans ((hg2 a ha).trans (hg1 a ha)))))
    (fun hn3 w4 hw4 hg4 => ?_)
  refine packPlan_ifEqC hw hw4 hr
    ((hg4 rV hr.1).trans ((hg3 rV hr.1).trans ((hg2 rV hr.1).trans ((hg1 rV hr.1).trans hv))))
    (hlt 4 (by decide))
    (fun h4 w5 hw5 hg5 => by
      have : v₀ = 4 := Fin.ext h4; subst this
      exact hrun w5 hw5 fun a ha =>
        (hg5 a ha).trans ((hg4 a ha).trans ((hg3 a ha).trans ((hg2 a ha).trans (hg1 a ha)))))
    (fun hn4 w5 hw5 hg5 => by
      have : v₀ = 5 := Fin.ext (by have := v₀.isLt; omega); subst this
      exact hrun w5 hw5 fun a ha =>
        (hg5 a ha).trans ((hg4 a ha).trans ((hg3 a ha).trans ((hg2 a ha).trans (hg1 a ha)))))

/-- Computes `dst := dvCurGraph + 6 * (ix * 2 ^ m + h)` (only clobbers `dst`). -/
def packPlanHSetEntry (m dst ixS hS : ℕ) : MemStmt :=
  .seq (hAssign dst (eShl (eV ixS) (eC m)))
    (.seq (hAssign dst (eAdd (eV dst) (eV hS)))
      (hAssign dst (eAdd (eV dvCurGraph) (eMul (eV dst) (eC 6)))))

lemma packPlanHSetEntry_wf {K m dst ixS hS : ℕ} (h6 : 6 ≤ K) (hm : m ≤ K)
    (hd : 32 ≤ dst ∧ dst < 300) (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300) :
    packPlanWF K (packPlanHSetEntry m dst ixS hS) :=
  packPlanWF_seq
    (packPlanWF_assign hd.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hi])
      (by simp [HExpr.maxConst, hm]))
    (packPlanWF_seq
      (packPlanWF_assign hd.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hd, hh])
        (by simp [HExpr.maxConst]))
      (packPlanWF_assign hd.2 (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, dvCurGraph, hd]) (by simp [HExpr.maxConst, h6])))

lemma packPlan_setEntry {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m dst ixS hS : ℕ) {graphP nX ix h : ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (hi : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hneH : hS ≠ dst) (hneG : dvCurGraph ≠ dst)
    (hmw : m < w) (hix : ix < nX) (hhlt : h < 2 ^ m)
    (hGw : graphP + 6 * (nX * 2 ^ m) < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hI : wm ixS = ix) (hH : wm hS = h) :
    packPlanRuns w R A u Dc (packPlanHSetEntry m dst ixS hS) wm om (66 * w + 450)
      (fun w' => w' dst = graphP + 6 * (ix * 2 ^ m + h) ∧
        ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have ht : ix * 2 ^ m + h < nX * 2 ^ m := packPlan_mulAdd_lt hix hhlt
  refine packPlan_cost (c1 := 120 + (120 + (66 * w + 210))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aShlC hw hwm dst ixS m hi hI hmw (by omega)) fun w1 hw1 ⟨hv1, hf1⟩ => ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aAddV hw hw1 dst dst hS hd hh hv1 ((hf1 hS hh.1 hneH).trans hH) (by omega))
    fun w2 hw2 ⟨hv2, hf2⟩ => ?_
  have hG2 : w2 dvCurGraph = graphP :=
    (hf2 dvCurGraph (by decide) hneG).trans ((hf1 dvCurGraph (by decide) hneG).trans hG)
  refine packPlan_mono le_rfl
    (packPlan_aAddMulC hw hw2 dst dvCurGraph dst 6 (by decide) hd hG2 hv2 (by decide) (by omega))
    fun w3 _ ⟨hv3, hf3⟩ =>
      ⟨hv3, fun x hx hne => (hf3 x hx hne).trans ((hf2 x hx hne).trans (hf1 x hx hne))⟩

/-- Computes `dst := ((ix * 2 ^ L) + g) * 2 ^ m + h` (only clobbers `dst`). -/
def packPlanHArcIdx (m dst ixS gS hS : ℕ) : MemStmt :=
  .seq (hAssign dst (eShl (eV ixS) (eV dvCurL)))
    (.seq (hAssign dst (eAdd (eV dst) (eV gS)))
      (.seq (hAssign dst (eShl (eV dst) (eC m)))
        (hAssign dst (eAdd (eV dst) (eV hS)))))

lemma packPlanHArcIdx_wf {K m dst ixS gS hS : ℕ} (hm : m ≤ K)
    (hd : 32 ≤ dst ∧ dst < 300) (hi : 32 ≤ ixS ∧ ixS < 300)
    (hg : 32 ≤ gS ∧ gS < 300) (hh : 32 ≤ hS ∧ hS < 300) :
    packPlanWF K (packPlanHArcIdx m dst ixS gS hS) :=
  packPlanWF_seq
    (packPlanWF_assign hd.2 (by simp [HExpr.depth])
      (by simp [packPlanVarsInB, hi, dvCurL]) (by simp [HExpr.maxConst]))
    (packPlanWF_seq
      (packPlanWF_assign hd.2 (by simp [HExpr.depth])
        (by simp [packPlanVarsInB, hd, hg]) (by simp [HExpr.maxConst]))
      (packPlanWF_seq
        (packPlanWF_assign hd.2 (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, hd]) (by simp [HExpr.maxConst, hm]))
        (packPlanWF_assign hd.2 (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, hd, hh]) (by simp [HExpr.maxConst]))))

lemma packPlan_arcIdx {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m dst ixS gS hS : ℕ) {nX L ix g h : ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (hi : 32 ≤ ixS ∧ ixS < 300)
    (hg : 32 ≤ gS ∧ gS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (hneG : gS ≠ dst) (hneH : hS ≠ dst)
    (hLw : L < w) (hmw : m < w) (hix : ix < nX) (hglt : g < 2 ^ L) (hhlt : h < 2 ^ m)
    (hAw : nX * 2 ^ L * 2 ^ m < 2 ^ w)
    (hL : wm dvCurL = L) (hI : wm ixS = ix) (hG : wm gS = g) (hH : wm hS = h) :
    packPlanRuns w R A u Dc (packPlanHArcIdx m dst ixS gS hS) wm om 480
      (fun w' => w' dst = (ix * 2 ^ L + g) * 2 ^ m + h ∧
        ∀ x, 32 ≤ x → x ≠ dst → w' x = wm x) := by
  have hp : ix * 2 ^ L + g < nX * 2 ^ L := packPlan_mulAdd_lt hix hglt
  have ha : (ix * 2 ^ L + g) * 2 ^ m + h < nX * 2 ^ L * 2 ^ m := packPlan_mulAdd_lt hp hhlt
  have hp_le : nX * 2 ^ L ≤ nX * 2 ^ L * 2 ^ m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
  refine packPlan_cost (c1 := 120 + (120 + (120 + 120))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aShlV hw hwm dst ixS dvCurL hi (by decide) hI hL hLw (by omega))
    fun w1 hw1 ⟨hv1, hf1⟩ => ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aAddV hw hw1 dst dst gS hd hg hv1 ((hf1 gS hg.1 hneG).trans hG) (by omega))
    fun w2 hw2 ⟨hv2, hf2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aShlC hw hw2 dst dst m hd hv2 hmw (by omega)) fun w3 hw3 ⟨hv3, hf3⟩ => ?_
  have hH3 : w3 hS = h :=
    (hf3 hS hh.1 hneH).trans ((hf2 hS hh.1 hneH).trans ((hf1 hS hh.1 hneH).trans hH))
  refine packPlan_mono le_rfl
    (packPlan_aAddV hw hw3 dst dst hS hd hh hv3 hH3 (by omega)) fun w4 _ ⟨hv4, hf4⟩ =>
      ⟨hv4, fun x hx hne =>
        (hf4 x hx hne).trans ((hf3 x hx hne).trans ((hf2 x hx hne).trans (hf1 x hx hne)))⟩

/-- Computes `dst := wm (dotTbl + (ix * 2 ^ (m + 2) + (g &&& (2 ^ (m + 2) - 1))))`,
clobbering `dst` and `tmp` (`dst ≠ tmp`). -/
def packPlanHLoadDot (m dst tmp ixS gS : ℕ) : MemStmt :=
  .seq (hAssign dst (eShl (eV ixS) (eC (m + 2))))
    (.seq (hAssign tmp (eAnd (eV gS) (eC (2 ^ (m + 2) - 1))))
      (.seq (hAssign dst (eAdd (eV dst) (eV tmp)))
        (hAssign dst (eLoad (eAdd (eV packPlanRDotTbl) (eV dst))))))

lemma packPlanHLoadDot_wf {K m dst tmp ixS gS : ℕ} (hm2 : m + 2 ≤ K) (h2m2 : 2 ^ (m + 2) - 1 ≤ K)
    (hd : 32 ≤ dst ∧ dst < 300) (ht : 32 ≤ tmp ∧ tmp < 300)
    (hi : 32 ≤ ixS ∧ ixS < 300) (hg : 32 ≤ gS ∧ gS < 300) :
    packPlanWF K (packPlanHLoadDot m dst tmp ixS gS) :=
  packPlanWF_seq
    (packPlanWF_assign hd.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hi])
      (by simp [HExpr.maxConst, hm2]))
    (packPlanWF_seq
      (packPlanWF_assign ht.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hg])
        (by simp [HExpr.maxConst, h2m2]))
      (packPlanWF_seq
        (packPlanWF_assign hd.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hd, ht])
          (by simp [HExpr.maxConst]))
        (packPlanWF_assign hd.2 (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, packPlanRDotTbl, hd]) (by simp [HExpr.maxConst]))))

lemma packPlan_loadDot {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m dst tmp ixS gS : ℕ) {dotP nX ix g val : ℕ}
    (hd : 32 ≤ dst ∧ dst < 300) (ht : 32 ≤ tmp ∧ tmp < 300)
    (hi : 32 ≤ ixS ∧ ixS < 300) (hg : 32 ≤ gS ∧ gS < 300)
    (hdt : dst ≠ tmp) (hneG : gS ≠ dst) (hneDd : packPlanRDotTbl ≠ dst)
    (hneDt : packPlanRDotTbl ≠ tmp)
    (hm2w : m + 2 < w) (h2m2w : 2 ^ (m + 2) < 2 ^ w) (hix : ix < nX)
    (hdot300 : 300 ≤ dotP) (hdotw : dotP + nX * 2 ^ (m + 2) < 2 ^ w)
    (hD : wm packPlanRDotTbl = dotP) (hI : wm ixS = ix) (hG : wm gS = g)
    (hmem : wm (dotP + (ix * 2 ^ (m + 2) + (g &&& (2 ^ (m + 2) - 1)))) = val) :
    packPlanRuns w R A u Dc (packPlanHLoadDot m dst tmp ixS gS) wm om 510
      (fun w' => w' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → x ≠ tmp → w' x = wm x) := by
  have hu_lt : g &&& (2 ^ (m + 2) - 1) < 2 ^ (m + 2) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hidx : ix * 2 ^ (m + 2) + (g &&& (2 ^ (m + 2) - 1)) < nX * 2 ^ (m + 2) :=
    packPlan_mulAdd_lt hix hu_lt
  refine packPlan_cost (c1 := 120 + (120 + (120 + 150))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aShlC hw hwm dst ixS (m + 2) hi hI hm2w (by omega)) fun w1 hw1 ⟨hv1, hf1⟩ => ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aAndC hw hw1 tmp gS (2 ^ (m + 2) - 1) hg ((hf1 gS hg.1 hneG).trans hG) (by omega))
    fun w2 hw2 ⟨hv2, hf2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aAddV hw hw2 dst dst tmp hd ht ((hf2 dst hd.1 hdt).trans hv1) hv2 (by omega))
    fun w3 hw3 ⟨hv3, hf3⟩ => ?_
  have hD3 : w3 packPlanRDotTbl = dotP :=
    (hf3 _ (by decide) hneDd).trans ((hf2 _ (by decide) hneDt).trans
      ((hf1 _ (by decide) hneDd).trans hD))
  set addr := dotP + (ix * 2 ^ (m + 2) + (g &&& (2 ^ (m + 2) - 1)))
  have hm3 : w3 addr = val :=
    (hf3 addr (by omega) (by omega)).trans ((hf2 addr (by omega) (by omega)).trans
      ((hf1 addr (by omega) (by omega)).trans hmem))
  refine packPlan_mono le_rfl
    (packPlan_aLoadAddV hw hw3 dst packPlanRDotTbl dst (by decide) hd hD3 hv3
      (by omega) (by omega) hm3) fun w4 _ ⟨hv4, hf4⟩ =>
      ⟨hv4, fun x hx h1 h2 =>
        (hf4 x hx h1).trans ((hf3 x hx h1).trans ((hf2 x hx h2).trans (hf1 x hx h1)))⟩

/-- Value of a constant-or-register item (`Sum.inl c` = constant, `Sum.inr r` = register). -/
def packPlanItemVal (wm : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl c => c
  | .inr r => wm r

/-- Sequential writer of constant/register items starting at `wm sPtr`, advancing `sPtr`. -/
def packPlanHWriteItems (sPtr : ℕ) : List (ℕ ⊕ ℕ) → MemStmt
  | [] => .nop
  | it :: its =>
    .seq (hStore (eV sPtr) (Sum.elim eC eV it))
      (.seq (hAssign sPtr (eAdd (eV sPtr) (eC 1))) (packPlanHWriteItems sPtr its))

lemma packPlanHWriteItems_wf {K sPtr : ℕ} (h1 : 1 ≤ K) (hp : 32 ≤ sPtr ∧ sPtr < 300) :
    ∀ its : List (ℕ ⊕ ℕ),
      (∀ it ∈ its, Sum.elim (· ≤ K) (fun r => 32 ≤ r ∧ r < 300) it) →
      packPlanWF K (packPlanHWriteItems sPtr its)
  | [], _ => packPlanWF_nop K
  | it :: its, h => by
    have h0 := h it (by simp)
    have hs : packPlanWF K (hStore (eV sPtr) (Sum.elim eC eV it)) := by
      cases it with
      | inl c =>
        exact packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, hp]) rfl (Nat.zero_le K) h0
      | inr r =>
        dsimp only [Sum.elim_inr] at h0
        exact packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth])
          (by simp [packPlanVarsInB, hp]) (by simp [packPlanVarsInB, h0])
          (Nat.zero_le K) (Nat.zero_le K)
    exact packPlanWF_seq hs (packPlanWF_seq
      (packPlanWF_assign hp.2 (by simp [HExpr.depth]) (by simp [packPlanVarsInB, hp]) h1)
      (packPlanHWriteItems_wf h1 hp its fun x hx => h x (by simp [hx])))

lemma packPlan_writeItems {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (sPtr : ℕ) (hp : 32 ≤ sPtr ∧ sPtr < 300) :
    ∀ (its : List (ℕ ⊕ ℕ)) {wm om : ℕ → ℕ} {ptr0 : ℕ},
      (∀ a, wm a < 2 ^ w) →
      (∀ it ∈ its, Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ sPtr) it) →
      wm sPtr = ptr0 → 300 ≤ ptr0 → ptr0 + its.length < 2 ^ w →
      packPlanRuns w R A u Dc (packPlanHWriteItems sPtr its) wm om (200 * its.length)
        (fun w' => w' sPtr = ptr0 + its.length ∧
          (∀ k : Fin its.length, w' (ptr0 + k.val) = packPlanItemVal wm (its[k.val]'k.isLt)) ∧
          packPlanFr [sPtr] ptr0 (ptr0 + its.length) wm w')
  | [], wm, om, ptr0, hwm, _, hptr, _, _ =>
    packPlan_nop hwm ⟨by simpa using hptr, fun k => k.elim0, packPlanFr_refl _ _ _ _⟩
  | it :: its, wm, om, ptr0, hwm, hits, hptr, h300, hlt => by
    simp only [List.length_cons] at hlt ⊢
    have h0 := hits it (by simp)
    have hst : packPlanRuns w R A u Dc (hStore (eV sPtr) (Sum.elim eC eV it)) wm om 80
        (fun w1 => w1 ptr0 = packPlanItemVal wm it ∧ ∀ x, 32 ≤ x → x ≠ ptr0 → w1 x = wm x) := by
      cases it with
      | inl c => exact packPlan_sVC hw hwm sPtr c hp hptr h0
      | inr r => exact packPlan_sVV hw hwm sPtr r hp ⟨h0.1, h0.2.1⟩ hptr rfl
    refine packPlan_cost (c1 := 80 + (120 + 200 * its.length)) (by omega) ?_
    refine packPlan_seq (by omega) hwm hst fun w1 hw1 ⟨hs1, hf1⟩ => ?_
    have hp1 : w1 sPtr = ptr0 := (hf1 sPtr hp.1 (by omega)).trans hptr
    refine packPlan_seq (by omega) hw1
      (packPlan_aAddC hw hw1 sPtr sPtr 1 hp hp1 (by omega)) fun w2 hw2 ⟨hp2, hf2⟩ => ?_
    refine packPlan_mono le_rfl
      (packPlan_writeItems hw sPtr hp its hw2 (fun x hx => hits x (by simp [hx]))
        hp2 (by omega) (by omega)) fun w3 _ ⟨hp3, hget3, hf3⟩ => ?_
    refine ⟨by omega, fun k => ?_, fun x hx hnot hrg => ?_⟩
    · rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        dsimp only; rw [Nat.add_zero, List.getElem_cons_zero]
        exact (hf3 ptr0 (by omega) (by simp; omega) (Or.inl (by omega))).trans
          ((hf2 ptr0 (by omega) (by omega)).trans hs1)
      | succ j =>
        have hj : j < its.length := Nat.lt_of_succ_lt_succ hkv
        have hj0 := hits (its[j]'hj) (by simp)
        have h3 := hget3 ⟨j, hj⟩
        dsimp only; rw [show ptr0 + (j + 1) = ptr0 + 1 + j by omega, List.getElem_cons_succ]
        refine h3.trans ?_
        cases hit : its[j]'hj with
        | inl c => rfl
        | inr r =>
          rw [hit] at hj0
          dsimp only [Sum.elim_inr] at hj0
          exact (hf2 r hj0.1 hj0.2.2).trans (hf1 r hj0.1 (by omega))
    · have hne : x ≠ sPtr := by simpa using hnot
      exact (hf3 x hx hnot (by omega)).trans ((hf2 x hx hne).trans (hf1 x hx (by omega)))

/-- Small helper for `packPlanFr` preservation across a single-register update. -/
lemma packPlan_keep {w1 w2 : ℕ → ℕ} {d s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ d → w2 x = w1 x) (hs : 32 ≤ s) (hne : s ≠ d)
    (hv : w1 s = v) : w2 s = v := (hf s hs hne).trans hv

lemma packPlan_keepH {w1 w2 : ℕ → ℕ} {d x v : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ d → w2 a = w1 a) (hd : d < 300) (hx : 300 ≤ x)
    (hv : w1 x = v) : w2 x = v := (hf x (by omega) (by omega)).trans hv

lemma packPlan_fr_cons_reg {cl : List ℕ} {lo hi d : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (h0 : packPlanFr cl lo hi w0 w1) (hd : cl.contains d = true)
    (h1 : ∀ x, 32 ≤ x → x ≠ d → w2 x = w1 x) : packPlanFr cl lo hi w0 w2 :=
  packPlanFr_trans h0 (packPlanFr_of_reg hd h1)

lemma packPlan_fr_cons_addr {cl : List ℕ} {lo hi addr : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (h0 : packPlanFr cl lo hi w0 w1) (hlo : lo ≤ addr) (hhi : addr < hi)
    (h1 : ∀ x, 32 ≤ x → x ≠ addr → w2 x = w1 x) : packPlanFr cl lo hi w0 w2 :=
  packPlanFr_trans h0 (packPlanFr_of_addr hlo hhi h1)

lemma packPlan_fr_idx_bnd {cl : List ℕ} {lo hi idx bnd : ℕ} {w0 w1 w2 : ℕ → ℕ}
    (hidx : cl.contains idx = true) (hbnd : cl.contains bnd = true)
    (heq : ∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a)
    (h : packPlanFr cl lo hi w0 w1) : packPlanFr cl lo hi w0 w2 := fun x hx hnot hrg =>
  (heq x hx (fun e => hnot (e ▸ by simpa using hidx))
    (fun e => hnot (e ▸ by simpa using hbnd))).symm.trans (h x hx hnot hrg)

lemma packPlan_ne_reg {x s : ℕ} (hx : 300 ≤ x) (hs : s < 300) : x ≠ s := by omega

lemma packPlan_notInB_sub {s : ℕ} {l1 l2 : List ℕ} (hs : packPlanSubB l1 l2 = true)
    (hn : packPlanNotInB s l2 = true) : packPlanNotInB s l1 = true := by
  simp only [packPlanNotInB, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hn ⊢
  exact packPlan_notMem_sub hs hn

end PackPlanMicro

/-! ### §4: `PackPlanEnv`, Table Invariants, Phase 0 (Init/Header), and Phase 1a (`dotTbl`) -/

section PackPlanPhase01a

/-- Read-only scalar environment after Phase 0. -/
structure PackPlanEnv (wm : ℕ → ℕ) (pt : PackPlanPtrs)
    (graphP colP phiP fgPtr vTblP aTblP slotInvP : ℕ) : Prop where
  curNX : wm dvCurNX = pt.nX
  curL : wm dvCurL = lanePackBits pt.m + pt.Lp
  curNumPos : wm dvCurNumPos = packPlanNumPos pt.nX pt.Lp pt.m
  curGraph : wm dvCurGraph = graphP
  colArr : wm dvColArrPtr = colP
  phiArr : wm dvPhiArrPtr = phiP
  curFg : wm dvCurFg = fgPtr
  planPtr : wm dvPlanPtr = pt.hp0
  rLp : wm packPlanRLp = pt.Lp
  rTwoL : wm packPlanRTwoL = 2 ^ (lanePackBits pt.m + pt.Lp)
  rTwoLp : wm packPlanRTwoLp = 2 ^ pt.Lp
  rNumA0 : wm packPlanRNumA0 = packPlanNumA0 pt.nX pt.Lp pt.m
  rNumNP : wm packPlanRNumNP = packPlanNumNP pt.nX pt.Lp pt.m
  rNumB : wm packPlanRNumB = packPlanNumB pt.nX pt.Lp pt.m
  rNumG : wm packPlanRNumG = packPlanNumG pt.nX pt.Lp pt.m
  rNumV : wm packPlanRNumV = packPlanNumV pt.nX pt.Lp pt.m
  rNpPos : wm packPlanRNpPos = packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m
  rVTbl : wm packPlanRVTbl = vTblP
  rATbl : wm packPlanRATbl = aTblP
  rSlotInv : wm packPlanRSlotInv = slotInvP
  rAArr : wm packPlanRAArr = pt.aArr
  rSupArcs : wm packPlanRSupArcs = pt.supArcs
  rVertHdr : wm packPlanRVertHdr = pt.vertHdr
  rDotTbl : wm packPlanRDotTbl = pt.dotTbl
  rCdTbl : wm packPlanRCdTbl = pt.cdTbl
  rOldToNtt : wm packPlanROldToNtt = pt.oldToNtt
  rOldToGam : wm packPlanROldToGam = pt.oldToGam
  rNttToGam : wm packPlanRNttToGam = pt.nttToGam
  rGamToCd : wm packPlanRGamToCd = pt.gamToCd
  rURel : wm packPlanRURel = pt.uRel
  rWRel : wm packPlanRWRel = pt.wRel

/-- `PackPlanEnv` is preserved by any change confined to `dvHeap :: packPlanWorkClobs` and
heap addresses `≥ 300`. -/
lemma PackPlanEnv.frame {w1 w2 : ℕ → ℕ} {pt : PackPlanPtrs}
    {graphP colP phiP fgPtr vTblP aTblP slotInvP lo hi : ℕ} {cl : List ℕ}
    (hE : PackPlanEnv w1 pt graphP colP phiP fgPtr vTblP aTblP slotInvP)
    (hs : packPlanSubB cl (dvHeap :: packPlanWorkClobs) = true)
    (hlo : lo = hi ∨ 300 ≤ lo) (hf : packPlanFr cl lo hi w1 w2) :
    PackPlanEnv w2 pt graphP colP phiP fgPtr vTblP aTblP slotInvP := by
  have hk : ∀ s, 32 ≤ s ∧ s < 300 → packPlanNotInB s (dvHeap :: packPlanWorkClobs) = true →
      w2 s = w1 s := fun s hsr hn =>
    hf s hsr.1 (packPlan_notMem_sub hs (packPlan_notMem_of_B hn))
      (by rcases hlo with rfl | h3 <;> omega)
  exact ⟨(hk _ (by decide) rfl).trans hE.curNX,
    (hk _ (by decide) rfl).trans hE.curL,
    (hk _ (by decide) rfl).trans hE.curNumPos,
    (hk _ (by decide) rfl).trans hE.curGraph,
    (hk _ (by decide) rfl).trans hE.colArr,
    (hk _ (by decide) rfl).trans hE.phiArr,
    (hk _ (by decide) rfl).trans hE.curFg,
    (hk _ (by decide) rfl).trans hE.planPtr,
    (hk _ (by decide) rfl).trans hE.rLp,
    (hk _ (by decide) rfl).trans hE.rTwoL,
    (hk _ (by decide) rfl).trans hE.rTwoLp,
    (hk _ (by decide) rfl).trans hE.rNumA0,
    (hk _ (by decide) rfl).trans hE.rNumNP,
    (hk _ (by decide) rfl).trans hE.rNumB,
    (hk _ (by decide) rfl).trans hE.rNumG,
    (hk _ (by decide) rfl).trans hE.rNumV,
    (hk _ (by decide) rfl).trans hE.rNpPos,
    (hk _ (by decide) rfl).trans hE.rVTbl,
    (hk _ (by decide) rfl).trans hE.rATbl,
    (hk _ (by decide) rfl).trans hE.rSlotInv,
    (hk _ (by decide) rfl).trans hE.rAArr,
    (hk _ (by decide) rfl).trans hE.rSupArcs,
    (hk _ (by decide) rfl).trans hE.rVertHdr,
    (hk _ (by decide) rfl).trans hE.rDotTbl,
    (hk _ (by decide) rfl).trans hE.rCdTbl,
    (hk _ (by decide) rfl).trans hE.rOldToNtt,
    (hk _ (by decide) rfl).trans hE.rOldToGam,
    (hk _ (by decide) rfl).trans hE.rNttToGam,
    (hk _ (by decide) rfl).trans hE.rGamToCd,
    (hk _ (by decide) rfl).trans hE.rURel,
    (hk _ (by decide) rfl).trans hE.rWRel⟩

/-- 12-word `SubstPlanMem` header invariant at `planPtr`. -/
def PackPlanHdrMem (wm : ℕ → ℕ) (planPtr numV numG bS bE s1Sz maxDeg maxArgs
    aArrP supArcsP vertHdrP : ℕ) : Prop :=
  wm planPtr = numV ∧ wm (planPtr + 1) = numG ∧ wm (planPtr + 2) = 0 ∧
  wm (planPtr + 3) = bS ∧ wm (planPtr + 4) = bE ∧ wm (planPtr + 5) = s1Sz ∧
  wm (planPtr + 6) = maxDeg ∧ wm (planPtr + 7) = maxArgs ∧
  wm (planPtr + 8) = aArrP ∧ wm (planPtr + 9) = supArcsP ∧
  wm (planPtr + 10) = supArcsP ∧ wm (planPtr + 11) = vertHdrP

lemma packPlanHdrMem_frame {w1 w2 : ℕ → ℕ} {p nV nG bS bE s1 mD mA aP sP vP : ℕ}
    (h : PackPlanHdrMem w1 p nV nG bS bE s1 mD mA aP sP vP)
    (hf : ∀ x, p ≤ x → x < p + 12 → w2 x = w1 x) :
    PackPlanHdrMem w2 p nV nG bS bE s1 mD mA aP sP vP := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hk : ∀ d < 12, w2 (p + d) = w1 (p + d) := fun d hd => hf _ (by omega) (by omega)
  exact ⟨(hk 0 (by decide)).trans h0, (hk 1 (by decide)).trans h1, (hk 2 (by decide)).trans h2,
    (hk 3 (by decide)).trans h3, (hk 4 (by decide)).trans h4, (hk 5 (by decide)).trans h5,
    (hk 6 (by decide)).trans h6, (hk 7 (by decide)).trans h7, (hk 8 (by decide)).trans h8,
    (hk 9 (by decide)).trans h9, (hk 10 (by decide)).trans h10, (hk 11 (by decide)).trans h11⟩

/-- `dotTbl` invariant: `dotTbl[ix * 2^(m+2) + u] = (dot (P.col (eX ix)) (natToVec (m+2) u) == 1)`.
-/
def PackPlanDotMem (wm : ℕ → ℕ) (dotP : ℕ) (cf : CanonCfg) (P : LanePackSetup cf.G) : Prop :=
  ∀ (ix : Fin cf.nX) (u : ℕ), u < 2 ^ (P.m + 2) →
    wm (dotP + (ix.val * 2 ^ (P.m + 2) + u)) =
      if LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) u) = 1 then 1 else 0

lemma packPlanDotMem_frame {w1 w2 : ℕ → ℕ} {dotP : ℕ} {cf : CanonCfg} {P : LanePackSetup cf.G}
    (h : PackPlanDotMem w1 dotP cf P)
    (hf : ∀ x, dotP ≤ x → x < dotP + cf.nX * 2 ^ (P.m + 2) → w2 x = w1 x) :
    PackPlanDotMem w2 dotP cf P := fun ix u hu => by
  have hlt := packPlan_mulAdd_lt ix.isLt hu
  exact (hf _ (by omega) (by omega)).trans (h ix u hu)

/-- `cdTbl` invariant: 3 words per `(ix, q)` storing `packPlanCdTriple P (canonCDList[q])`. -/
def PackPlanCdMem (wm : ℕ → ℕ) (cdP : ℕ) (cf : CanonCfg) (P : LanePackSetup cf.G) : Prop :=
  ∀ (ix : Fin cf.nX) (q : Fin (lanePackQ (2 ^ P.m))),
    let t := packPlanCdTriple P
      ((canonCDList P (cf.eX ix))[q.val]'(q.isLt.trans_eq (canonCDList_length P _).symm))
    let r := cdP + 3 * (ix.val * lanePackQ (2 ^ P.m)) + 3 * q.val
    wm r = t.1 ∧ wm (r + 1) = t.2.1 ∧ wm (r + 2) = t.2.2

lemma packPlanCdMem_frame {w1 w2 : ℕ → ℕ} {cdP : ℕ} {cf : CanonCfg} {P : LanePackSetup cf.G}
    (h : PackPlanCdMem w1 cdP cf P)
    (hf : ∀ x, cdP ≤ x → x < cdP + 3 * (cf.nX * lanePackQ (2 ^ P.m)) → w2 x = w1 x) :
    PackPlanCdMem w2 cdP cf P := fun ix q => by
  have hlt := packPlan_mulAdd_lt ix.isLt q.isLt
  obtain ⟨a, b, c⟩ := h ix q
  exact ⟨(hf _ (by omega) (by omega)).trans a,
    (hf _ (by omega) (by omega)).trans b,
    (hf _ (by omega) (by omega)).trans c⟩

/-- `oldToNtt` invariant: maps every non-TT old arc's `cA0` index to its `packNonTTEquiv` index. -/
def PackPlanNttMem (wm : ℕ → ℕ) (nttP : ℕ) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (hd_pos : 0 < cf.G.d) (P : LanePackSetup cf.G) : Prop :=
  let S := packDummy b
  let cA0 := canonArcEquiv cf hd_pos
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
  ∀ e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1},
    wm (nttP + (cA0.symm e.1.1).val) = ((packNonTTEquiv P S cA1).symm e).val

lemma packPlanNttMem_frame {w1 w2 : ℕ → ℕ} {nttP : ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G}
    (h : PackPlanNttMem w1 nttP cf b hd_pos P)
    (hf : ∀ x, nttP ≤ x → x < nttP + cf.nX * 2 ^ cf.G.L * cf.G.d → w2 x = w1 x) :
    PackPlanNttMem w2 nttP cf b hd_pos P := fun e => by
  have hlt := ((canonArcEquiv cf hd_pos).symm e.1.1).isLt
  exact (hf _ (by omega) (by omega)).trans (h e)

/-- Phase 3 output invariant for all pieces `γ` with `γ.val < lim`. -/
def PackPlanPieceMem (wm : ℕ → ℕ) (pt : PackPlanPtrs) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (hd_pos : 0 < cf.G.d) (P : LanePackSetup cf.G) (lim : ℕ) : Prop :=
  let S := packDummy b
  let cA0 := canonArcEquiv cf hd_pos
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
  let cNTT := packNonTTEquiv P S cA1
  let cΓ := packPieceEquiv P cf.eX
  let numG := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
  ∀ γ : Fin numG, γ.val < lim →
    let γ₀ := cΓ γ
    let cd := canonCdSub P S γ₀
    wm (pt.oldToGam + (cA0.symm (canonCdOld P γ₀)).val) = γ.val ∧
    wm (pt.nttToGam + (cNTT.symm cd).val) = γ.val ∧
    wm (pt.gamToCd + γ.val) = numG + (cNTT.symm cd).val ∧
    (∀ i : Fin (Fintype.card six_site_net.I),
      wm (pt.aArr + γ.val * 2 + i.val) = canonPieceDem P S γ₀ ((iIdx six_site_net).symm i)) ∧
    (∀ e : Fin (Fintype.card six_site_net.E),
      let e₀ := (eIdx six_site_net).symm e
      let r := pt.supArcs + 2 * (γ.val * 8 + e.val)
      wm r = (cV1.symm (canonPackSite P S γ₀ (six_site_net.supSrc e₀))).val ∧
      wm (r + 1) = (cV1.symm (canonPackSite P S γ₀ (six_site_net.supDst e₀))).val)

lemma packPlanPieceMem_frame {w1 w2 : ℕ → ℕ} {pt : PackPlanPtrs} {cf : CanonCfg}
    {b : cf.G.Arc → ℕ} {hd_pos : 0 < cf.G.d} {P : LanePackSetup cf.G} {lim : ℕ}
    (hA0 : cf.nX * 2 ^ cf.G.L * cf.G.d = packPlanNumA0 pt.nX pt.Lp pt.m)
    (hG : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) =
      packPlanNumG pt.nX pt.Lp pt.m)
    (h : PackPlanPieceMem w1 pt cf b hd_pos P lim)
    (hf : ∀ x, pt.aArr ≤ x → x < pt.vertHdr → w2 x = w1 x) :
    PackPlanPieceMem w2 pt cf b hd_pos P lim := by
  have hc := pt.chain
  have hnttLen := packPlan_nonTTList_length cf b hd_pos P
  intro γ hγ
  obtain ⟨p1, p2, p3, p4, p5⟩ := h γ hγ
  have hγlt : γ.val < packPlanNumG pt.nX pt.Lp pt.m := γ.isLt.trans_eq hG
  have hf0 : ((canonArcEquiv cf hd_pos).symm (canonCdOld P (packPieceEquiv P cf.eX γ))).val <
      packPlanNumA0 pt.nX pt.Lp pt.m := (Fin.isLt _).trans_eq hA0
  have hn0 : ((packNonTTEquiv P (packDummy b)
      (mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
        (packPhase1PosEquiv P cf.eX) P.phase1Map)).symm
      (canonCdSub P (packDummy b) (packPieceEquiv P cf.eX γ))).val <
      packPlanNumG pt.nX pt.Lp pt.m := (Fin.isLt _).trans_eq (hnttLen.trans hG)
  refine ⟨(hf _ (by omega) (by omega)).trans p1,
    (hf _ (by omega) (by omega)).trans p2,
    (hf _ (by omega) (by omega)).trans p3,
    fun i => ?_, fun e => ?_⟩
  · have hi : i.val < 2 := i.isLt.trans_eq packPlan_six_cardI
    exact (hf _ (by omega) (by omega)).trans (p4 i)
  · have he : e.val < 8 := e.isLt.trans_eq packPlan_six_cardE
    exact ⟨(hf _ (by omega) (by omega)).trans (p5 e).1,
      (hf _ (by omega) (by omega)).trans (p5 e).2⟩

/-! ##### Phase 0: Empty (`nX = 0`) and Nonempty Initialization + 12-word Header -/

/-- Empty-graph (`nX = 0`) fast path: writes a trivial 12-word `SubstPlanMem` header. -/
def packPlanHInitEmpty (s1Sz bS bE maxDeg maxArgs : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvPlanPtr (eV dvHeap),
      hAssign dvTmp1 (eV dvHeap),
      hAssign dvHeap (eAdd (eV dvHeap) (eC 12)),
      packPlanHWriteItems dvTmp1
        [.inl 0, .inl 0, .inl 0, .inl bS, .inl bE, .inl s1Sz, .inl maxDeg, .inl maxArgs,
         .inr dvHeap, .inr dvHeap, .inr dvHeap, .inr dvHeap] ]

lemma packPlanHInitEmpty_wf {K s1Sz bS bE maxDeg maxArgs : ℕ}
    (h12 : 12 ≤ K) (hs1 : s1Sz ≤ K) (hbS : bS ≤ K) (hbE : bE ≤ K)
    (hmD : maxDeg ≤ K) (hmA : maxArgs ≤ K) :
    packPlanWF K (packPlanHInitEmpty s1Sz bS bE maxDeg maxArgs) := by
  dsimp only [packPlanHInitEmpty, mSeqList]
  refine packPlanWF_seq
    (packPlanWF_assign (by decide) (by decide) (by decide) (Nat.zero_le K)) ?_
  refine packPlanWF_seq
    (packPlanWF_assign (by decide) (by decide) (by decide) (Nat.zero_le K)) ?_
  refine packPlanWF_seq
    (packPlanWF_assign (by decide) (by decide) (by decide) (by simpa [HExpr.maxConst] using h12)) ?_
  refine packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.zero_le K
  · exact Nat.zero_le K
  · exact Nat.zero_le K
  · exact hbS
  · exact hbE
  · exact hs1
  · exact hmD
  · exact hmA
  all_goals exact (by decide : 32 ≤ dvHeap ∧ dvHeap < 300)

lemma packPlan_initEmpty {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) {hp0 s1Sz bS bE maxDeg maxArgs : ℕ}
    (h300 : 300 ≤ hp0) (hend : hp0 + 12 < 2 ^ w) (hHp : wm dvHeap = hp0)
    (hs1 : s1Sz < 2 ^ w) (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w)
    (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w) :
    packPlanRuns w R A u Dc (packPlanHInitEmpty s1Sz bS bE maxDeg maxArgs) wm om 2620
      (fun w' => w' dvPlanPtr = hp0 ∧ w' dvHeap = hp0 + 12 ∧
        PackPlanHdrMem w' hp0 0 0 bS bE s1Sz maxDeg maxArgs
          (hp0 + 12) (hp0 + 12) (hp0 + 12) ∧
        packPlanFr [dvHeap, dvPlanPtr, dvTmp1] hp0 (hp0 + 12) wm w') := by
  dsimp only [packPlanHInitEmpty, mSeqList]
  refine packPlan_cost (c1 := 50 + (50 + (120 + 200 * 12))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aV hw hwm dvPlanPtr dvHeap (by decide) hHp) fun w1 hw1 ⟨hp1, hf1⟩ => ?_
  have hH1 : w1 dvHeap = hp0 := packPlan_keep hf1 (by decide) (by decide) hHp
  refine packPlan_seq (by omega) hw1
    (packPlan_aV hw hw1 dvTmp1 dvHeap (by decide) hH1) fun w2 hw2 ⟨ht2, hf2⟩ => ?_
  have hH2 : w2 dvHeap = hp0 := packPlan_keep hf2 (by decide) (by decide) hH1
  refine packPlan_seq (by omega) hw2
    (packPlan_aAddC hw hw2 dvHeap dvHeap 12 (by decide) hH2 hend) fun w3 hw3 ⟨hH3, hf3⟩ => ?_
  have ht3 : w3 dvTmp1 = hp0 := packPlan_keep hf3 (by decide) (by decide) ht2
  have hok : ∀ it ∈ ([.inl 0, .inl 0, .inl 0, .inl bS, .inl bE, .inl s1Sz, .inl maxDeg,
      .inl maxArgs, .inr dvHeap, .inr dvHeap, .inr dvHeap, .inr dvHeap] : List (ℕ ⊕ ℕ)),
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvTmp1) it := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.two_pow_pos w
    · exact Nat.two_pow_pos w
    · exact Nat.two_pow_pos w
    · exact hbS
    · exact hbE
    · exact hs1
    · exact hmD
    · exact hmA
    all_goals exact (by decide : 32 ≤ dvHeap ∧ dvHeap < 300 ∧ dvHeap ≠ dvTmp1)
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw dvTmp1 (by decide) _ hw3 hok ht3 h300 hend)
    fun w4 _ ⟨_, hg, hf4⟩ => ?_
  have hP3 : w3 dvPlanPtr = hp0 :=
    packPlan_keep hf3 (by decide) (by decide) (packPlan_keep hf2 (by decide) (by decide) hp1)
  have hP4 : w4 dvPlanPtr = hp0 :=
    (packPlanFr_reg hf4 (Or.inr h300) (by decide) rfl).trans hP3
  have hH4 : w4 dvHeap = hp0 + 12 :=
    (packPlanFr_reg hf4 (Or.inr h300) (by decide) rfl).trans hH3
  have hfr : packPlanFr [dvHeap, dvPlanPtr, dvTmp1] hp0 (hp0 + 12) wm w4 :=
    packPlanFr_trans
      (packPlan_fr_cons_reg (packPlan_fr_cons_reg
        (packPlanFr_of_reg rfl hf1) rfl hf2) rfl hf3)
      (packPlanFr_widen rfl le_rfl le_rfl hf4)
  have hgi : ∀ (k : ℕ) (hk : k < 12),
      w4 (hp0 + k) = packPlanItemVal w3
        (([.inl 0, .inl 0, .inl 0, .inl bS, .inl bE, .inl s1Sz, .inl maxDeg,
          .inl maxArgs, .inr dvHeap, .inr dvHeap, .inr dvHeap, .inr dvHeap] :
          List (ℕ ⊕ ℕ))[k]'hk) := fun k hk => hg ⟨k, hk⟩
  refine ⟨hP4, hH4, ⟨hgi 0 (by decide), hgi 1 (by decide), hgi 2 (by decide),
    hgi 3 (by decide), hgi 4 (by decide), hgi 5 (by decide), hgi 6 (by decide),
    hgi 7 (by decide), (hgi 8 (by decide)).trans hH3, (hgi 9 (by decide)).trans hH3,
    (hgi 10 (by decide)).trans hH3, (hgi 11 (by decide)).trans hH3⟩, hfr⟩

/-- Phase 0a1: `rLp, rTwoL, rTwoLp, rNumA0`. -/
def packPlanHInit0a1 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign packPlanRLp (eSub (eV dvCurL) (eC (lanePackBits m))),
      hAssign packPlanRTwoL (eShl (eC 1) (eV dvCurL)),
      hAssign packPlanRTwoLp (eShl (eC 1) (eV packPlanRLp)),
      hAssign packPlanRNumA0 (eShl (eV dvCurNumPos) (eC m)) ]

/-- Phase 0a2: `rNumNP, rNumB, rNumG, rNpPos, rNumV`. -/
def packPlanHInit0a2 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign packPlanRNumNP (eShl (eV dvCurNX) (eC (Nat.log 2 (lanePackJ (2 ^ m))))),
      hAssign packPlanRNumNP (eShl (eV packPlanRNumNP) (eV packPlanRLp)),
      hAssign packPlanRNumB (eShl (eV packPlanRNumNP) (eC m)),
      hAssign packPlanRNumG (eMul (eV packPlanRNumB) (eC (lanePackQ (2 ^ m)))),
      hAssign packPlanRNpPos (eAdd (eV packPlanRNumNP) (eV dvCurNumPos)),
      hAssign packPlanRNumV (eAdd (eV packPlanRNpPos) (eMul (eV packPlanRNumG) (eC 2))) ]

/-- Phase 0b: `dvPlanPtr, rVTbl, rATbl, rSlotInv`. -/
def packPlanHInit0b (slotInvOff : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvPlanPtr (eV dvHeap),
      hAssign packPlanRVTbl (eLoad (eAdd (eV dvCurFg) (eC 2))),
      hAssign packPlanRATbl (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign packPlanRSlotInv (eLoad (eAdd (eV dvEqTblPtr) (eC slotInvOff))) ]

/-- Phase 0c1: `rDotTbl, rCdTbl, rOldToNtt, rAArr, rSupArcs` (uses `dvTmp1`). -/
def packPlanHInit0c1 (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign packPlanRDotTbl (eAdd (eV dvPlanPtr) (eC 12)),
      hAssign dvTmp1 (eShl (eV dvCurNX) (eC (m + 2))),
      hAssign packPlanRCdTbl (eAdd (eV packPlanRDotTbl) (eV dvTmp1)),
      hAssign dvTmp1 (eMul (eV dvCurNX) (eC (lanePackQ (2 ^ m)))),
      hAssign packPlanROldToNtt (eAdd (eV packPlanRCdTbl) (eMul (eV dvTmp1) (eC 3))),
      hAssign packPlanRAArr (eAdd (eV packPlanROldToNtt) (eV packPlanRNumA0)),
      hAssign packPlanRSupArcs (eAdd (eV packPlanRAArr) (eMul (eV packPlanRNumG) (eC 2))) ]

/-- Phase 0c2: `rOldToGam, rNttToGam, rGamToCd, rVertHdr, rURel, rWRel, dvHeap`. -/
def packPlanHInit0c2 : MemStmt :=
  mSeqList
    [ hAssign packPlanROldToGam (eAdd (eV packPlanRSupArcs) (eMul (eV packPlanRNumG) (eC 16))),
      hAssign packPlanRNttToGam (eAdd (eV packPlanROldToGam) (eV packPlanRNumA0)),
      hAssign packPlanRGamToCd (eAdd (eV packPlanRNttToGam) (eV packPlanRNumG)),
      hAssign packPlanRVertHdr (eAdd (eV packPlanRGamToCd) (eV packPlanRNumG)),
      hAssign packPlanRURel (eAdd (eV packPlanRVertHdr) (eMul (eV packPlanRNumV) (eC 9))),
      hAssign packPlanRWRel (eAdd (eV packPlanRURel) (eMul (eV packPlanRNumG) (eC 2))),
      hAssign dvHeap (eAdd (eV packPlanRWRel) (eMul (eV packPlanRNumG) (eC 2))) ]

/-- Phase 0d: writes the 12-word `SubstPlanMem` header at `dvPlanPtr` (uses `dvTmp1`). -/
def packPlanHInitHdr (s1Sz bS bE maxDeg maxArgs : ℕ) : MemStmt :=
  .seq (hAssign dvTmp1 (eV dvPlanPtr))
    (packPlanHWriteItems dvTmp1
      [.inr packPlanRNumV, .inr packPlanRNumG, .inl 0, .inl bS, .inl bE, .inl s1Sz,
       .inl maxDeg, .inl maxArgs, .inr packPlanRAArr, .inr packPlanRSupArcs,
       .inr packPlanRSupArcs, .inr packPlanRVertHdr])

/-- Full Phase 0 (nonempty `nX ≥ 1`). -/
def packPlanHPhase0 (m slotInvOff s1Sz bS bE maxDeg maxArgs : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHInit0a1 m,
      packPlanHInit0a2 m,
      packPlanHInit0b slotInvOff,
      packPlanHInit0c1 m,
      packPlanHInit0c2,
      packPlanHInitHdr s1Sz bS bE maxDeg maxArgs ]

def packPlanPhase0Cost (w : ℕ) : ℕ := 600 * w + 6500

lemma packPlanHPhase0_wf {K m slotInvOff s1Sz bS bE maxDeg maxArgs : ℕ}
    (hJ : lanePackJ (2 ^ m) ≤ K) (hsi : slotInvOff ≤ K) (hs1 : s1Sz ≤ K)
    (hbS : bS ≤ K) (hbE : bE ≤ K) (hmD : maxDeg ≤ K) (hmA : maxArgs ≤ K) :
    packPlanWF K (packPlanHPhase0 m slotInvOff s1Sz bS bE maxDeg maxArgs) := by
  obtain ⟨h16, _, _, hQ, hbits, hsh, hjl⟩ := packPlan_param_lt_J m
  have ha : ∀ (d : ℕ) (e : HExpr), d < 300 → e.depth ≤ 32 → packPlanVarsInB e = true →
      e.maxConst ≤ K → packPlanWF K (hAssign d e) := fun _ _ => packPlanWF_assign
  dsimp only [packPlanHPhase0, packPlanHInit0a1, packPlanHInit0a2, packPlanHInit0b,
    packPlanHInit0c1, packPlanHInit0c2, packPlanHInitHdr, mSeqList]
  refine packPlanWF_seq ?_ (packPlanWF_seq ?_ (packPlanWF_seq ?_
    (packPlanWF_seq ?_ (packPlanWF_seq ?_ ?_))))
  · exact packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega))))
  · exact packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega))))))
  · exact packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst, hsi]))))
  · exact packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega)))))))
  · exact packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]; omega)))))))
  · refine packPlanWF_seq (ha _ _ (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K)) ?_
    refine packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 32 ≤ 227 ∧ 227 < 300)
    · exact (by decide : 32 ≤ 226 ∧ 226 < 300)
    · exact Nat.zero_le K
    · exact hbS
    · exact hbE
    · exact hs1
    · exact hmD
    · exact hmA
    · exact (by decide : 32 ≤ 232 ∧ 232 < 300)
    · exact (by decide : 32 ≤ 233 ∧ 233 < 300)
    · exact (by decide : 32 ≤ 233 ∧ 233 < 300)
    · exact (by decide : 32 ≤ 234 ∧ 234 < 300)

private lemma ppl_init0a1 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    (hLw : lanePackBits pt.m + pt.Lp < w) (hmw : pt.m < w)
    (hA0w : packPlanNumA0 pt.nX pt.Lp pt.m < 2 ^ w)
    (hL : wm dvCurL = lanePackBits pt.m + pt.Lp)
    (hNP : wm dvCurNumPos = packPlanNumPos pt.nX pt.Lp pt.m) :
    packPlanRuns w R A u Dc (packPlanHInit0a1 pt.m) wm om 480
      (fun w' => w' 220 = pt.Lp ∧ w' 221 = 2 ^ (lanePackBits pt.m + pt.Lp) ∧
        w' 222 = 2 ^ pt.Lp ∧ w' 223 = packPlanNumA0 pt.nX pt.Lp pt.m ∧
        packPlanFr [220, 221, 222, 223] 0 0 wm w') := by
  dsimp only [packPlanHInit0a1, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + (120 + 120))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aSubC hw hwm 220 dvCurL (lanePackBits pt.m) (by decide) hL (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [Nat.add_sub_cancel_left] at v1
  refine packPlan_seq (by omega) hw1
    (packPlan_aPow2V hw hw1 221 dvCurL (by decide)
      (packPlan_keep f1 (by decide) (by decide) hL) hLw) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aPow2V hw hw2 222 220 (by decide)
      (packPlan_keep f2 (by decide) (by decide) v1) (by omega)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hfr3 : packPlanFr [220, 221, 222, 223] 0 0 wm w3 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2) rfl f3
  refine packPlan_mono le_rfl
    (packPlan_aShlC hw hw3 223 dvCurNumPos pt.m (by decide)
      ((packPlanFr_reg hfr3 (Or.inl rfl) (by decide) rfl).trans hNP) hmw hA0w)
    fun w4 _ ⟨v4, f4⟩ =>
      ⟨packPlan_keep f4 (by decide) (by decide)
          (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) v1)),
       packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) v2),
       packPlan_keep f4 (by decide) (by decide) v3, v4,
       packPlan_fr_cons_reg hfr3 rfl f4⟩

private lemma ppl_init0a2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    (hLpw : pt.Lp < w) (hjlw : Nat.log 2 (lanePackJ (2 ^ pt.m)) < w) (hmw : pt.m < w)
    (hQh : lanePackQ (2 ^ pt.m) < 2 ^ (w - 1))
    (hVw : packPlanNumV pt.nX pt.Lp pt.m < 2 ^ w)
    (hNX : wm dvCurNX = pt.nX) (hPos : wm dvCurNumPos = packPlanNumPos pt.nX pt.Lp pt.m)
    (hLp : wm 220 = pt.Lp) :
    packPlanRuns w R A u Dc (packPlanHInit0a2 pt.m) wm om (132 * w + 840)
      (fun w' => w' 224 = packPlanNumNP pt.nX pt.Lp pt.m ∧
        w' 225 = packPlanNumB pt.nX pt.Lp pt.m ∧
        w' 226 = packPlanNumG pt.nX pt.Lp pt.m ∧
        w' 228 = packPlanNumNP pt.nX pt.Lp pt.m + packPlanNumPos pt.nX pt.Lp pt.m ∧
        w' 227 = packPlanNumV pt.nX pt.Lp pt.m ∧
        packPlanFr [224, 225, 226, 227, 228] 0 0 wm w') := by
  have hJp := (packColor_lanePackJ_eq_pow (2 ^ pt.m)).symm
  have hVdef : packPlanNumV pt.nX pt.Lp pt.m = packPlanNumNP pt.nX pt.Lp pt.m +
      (packPlanNumPos pt.nX pt.Lp pt.m + packPlanNumG pt.nX pt.Lp pt.m * 2) := rfl
  have hQpos : 1 ≤ lanePackQ (2 ^ pt.m) := by
    rw [lanePackQ_eq]; have : 1 ≤ (2 ^ pt.m) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow; omega
  have hB_le : packPlanNumB pt.nX pt.Lp pt.m ≤ packPlanNumG pt.nX pt.Lp pt.m :=
    Nat.le_mul_of_pos_right _ hQpos
  have hB_eq : packPlanNumNP pt.nX pt.Lp pt.m * 2 ^ pt.m = packPlanNumB pt.nX pt.Lp pt.m := by
    dsimp only [packPlanNumNP, packPlanNumB]; ring
  have hnJ_le : pt.nX * lanePackJ (2 ^ pt.m) ≤ packPlanNumNP pt.nX pt.Lp pt.m :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos pt.Lp)
  dsimp only [packPlanHInit0a2, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + (120 + ((66 * w + 150) + (120 + (66 * w + 210))))))
    (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aShlC hw hwm 224 dvCurNX (Nat.log 2 (lanePackJ (2 ^ pt.m))) (by decide) hNX hjlw
      (by rw [hJp]; omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [hJp] at v1
  refine packPlan_seq (by omega) hw1
    (packPlan_aShlV hw hw1 224 224 220 (by decide) (by decide) v1
      (packPlan_keep f1 (by decide) (by decide) hLp) hLpw
      (by change packPlanNumNP pt.nX pt.Lp pt.m < 2 ^ w; omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  change w2 224 = packPlanNumNP pt.nX pt.Lp pt.m at v2
  refine packPlan_seq (by omega) hw2
    (packPlan_aShlC hw hw2 225 224 pt.m (by decide) v2 hmw (by rw [hB_eq]; omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  rw [hB_eq] at v3
  refine packPlan_seq (by omega) hw3
    (packPlan_aMulC hw hw3 226 225 (lanePackQ (2 ^ pt.m)) (by decide) v3 hQh
      (by change packPlanNumG pt.nX pt.Lp pt.m < 2 ^ w; omega)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  change w4 226 = packPlanNumG pt.nX pt.Lp pt.m at v4
  have hfr4 : packPlanFr [224, 225, 226, 227, 228] 0 0 wm w4 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlanFr_of_reg rfl f1) rfl f2) rfl f3) rfl f4
  have v2_4 : w4 224 = packPlanNumNP pt.nX pt.Lp pt.m :=
    packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) v2)
  refine packPlan_seq (by omega) hw4
    (packPlan_aAddV hw hw4 228 224 dvCurNumPos (by decide) (by decide) v2_4
      ((packPlanFr_reg hfr4 (Or.inl rfl) (by decide) rfl).trans hPos) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have v4_5 : w5 226 = packPlanNumG pt.nX pt.Lp pt.m :=
    packPlan_keep f5 (by decide) (by decide) v4
  refine packPlan_mono le_rfl
    (packPlan_aAddMulC hw hw5 227 228 226 2 (by decide) (by decide) v5 v4_5 (by decide)
      (by omega)) fun w6 _ ⟨v6, f6⟩ => ?_
  refine ⟨packPlan_keep f6 (by decide) (by decide)
      (packPlan_keep f5 (by decide) (by decide) v2_4),
    packPlan_keep f6 (by decide) (by decide)
      (packPlan_keep f5 (by decide) (by decide) (packPlan_keep f4 (by decide) (by decide) v3)),
    packPlan_keep f6 (by decide) (by decide) v4_5,
    packPlan_keep f6 (by decide) (by decide) v5,
    by omega,
    packPlan_fr_cons_reg (packPlan_fr_cons_reg hfr4 rfl f5) rfl f6⟩

private lemma ppl_init0b {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    {hp0 fgPtr eqPtr slotInvOff vTblP aTblP slotInvP : ℕ}
    (hfg300 : 300 ≤ fgPtr) (hfgw : fgPtr + 4 < 2 ^ w)
    (heq300 : 300 ≤ eqPtr) (heqw : eqPtr + slotInvOff < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hFg : wm dvCurFg = fgPtr) (hEq : wm dvEqTblPtr = eqPtr)
    (hmV : wm (fgPtr + 2) = vTblP) (hmA : wm (fgPtr + 3) = aTblP)
    (hmS : wm (eqPtr + slotInvOff) = slotInvP) :
    packPlanRuns w R A u Dc (packPlanHInit0b slotInvOff) wm om 470
      (fun w' => w' dvPlanPtr = hp0 ∧ w' 229 = vTblP ∧ w' 230 = aTblP ∧ w' 231 = slotInvP ∧
        packPlanFr [274, 229, 230, 231] 0 0 wm w') := by
  dsimp only [packPlanHInit0b, mSeqList]
  refine packPlan_cost (c1 := 50 + (140 + (140 + 140))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aV hw hwm dvPlanPtr dvHeap (by decide) hHp) fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aLoadAddC hw hw1 229 dvCurFg 2 (by decide)
      (packPlan_keep f1 (by decide) (by decide) hFg) (by omega) (by omega)
      (packPlan_keepH f1 (by decide) (by omega) hmV)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aLoadAddC hw hw2 230 dvCurFg 3 (by decide)
      (packPlan_keep f2 (by decide) (by decide) (packPlan_keep f1 (by decide) (by decide) hFg))
      (by omega) (by omega)
      (packPlan_keepH f2 (by decide) (by omega) (packPlan_keepH f1 (by decide) (by omega) hmA)))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hfr3 : packPlanFr [274, 229, 230, 231] 0 0 wm w3 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2) rfl f3
  refine packPlan_mono le_rfl
    (packPlan_aLoadAddC hw hw3 231 dvEqTblPtr slotInvOff (by decide)
      ((packPlanFr_reg hfr3 (Or.inl rfl) (by decide) rfl).trans hEq) (by omega) heqw
      ((packPlanFr_heap hfr3 rfl (by omega) (Or.inr (Nat.zero_le _))).trans hmS))
    fun w4 _ ⟨v4, f4⟩ =>
      ⟨packPlan_keep f4 (by decide) (by decide)
          (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) v1)),
       packPlan_keep f4 (by decide) (by decide) (packPlan_keep f3 (by decide) (by decide) v2),
       packPlan_keep f4 (by decide) (by decide) v3, v4,
       packPlan_fr_cons_reg hfr3 rfl f4⟩

private lemma ppl_init0c1 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    (hm2w : pt.m + 2 < w) (hQh : lanePackQ (2 ^ pt.m) < 2 ^ (w - 1))
    (hpoolw : pt.pool < 2 ^ w)
    (hPl : wm dvPlanPtr = pt.hp0) (hNX : wm dvCurNX = pt.nX)
    (hA0 : wm 223 = packPlanNumA0 pt.nX pt.Lp pt.m)
    (hG : wm 226 = packPlanNumG pt.nX pt.Lp pt.m) :
    packPlanRuns w R A u Dc (packPlanHInit0c1 pt.m) wm om (198 * w + 1050)
      (fun w' => w' 235 = pt.dotTbl ∧ w' 236 = pt.cdTbl ∧ w' 237 = pt.oldToNtt ∧
        w' 232 = pt.aArr ∧ w' 233 = pt.supArcs ∧
        packPlanFr [88, 232, 233, 235, 236, 237] 0 0 wm w') := by
  have hc := pt.chain
  dsimp only [packPlanHInit0c1, mSeqList]
  refine packPlan_cost
    (c1 := 120 + (120 + (120 + ((66 * w + 150) + ((66 * w + 210) + (120 + (66 * w + 210)))))))
    (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aAddC hw hwm 235 dvPlanPtr 12 (by decide) hPl (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  change w1 235 = pt.dotTbl at v1
  refine packPlan_seq (by omega) hw1
    (packPlan_aShlC hw hw1 88 dvCurNX (pt.m + 2) (by decide)
      (packPlan_keep f1 (by decide) (by decide) hNX) hm2w (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have v1_2 : w2 235 = pt.dotTbl := packPlan_keep f2 (by decide) (by decide) v1
  refine packPlan_seq (by omega) hw2
    (packPlan_aAddV hw hw2 236 235 88 (by decide) (by decide) v1_2 v2 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  change w3 236 = pt.cdTbl at v3
  have hfr3 : packPlanFr [88, 232, 233, 235, 236, 237] 0 0 wm w3 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f1) rfl f2) rfl f3
  refine packPlan_seq (by omega) hw3
    (packPlan_aMulC hw hw3 88 dvCurNX (lanePackQ (2 ^ pt.m)) (by decide)
      ((packPlanFr_reg hfr3 (Or.inl rfl) (by decide) rfl).trans hNX) hQh (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have v3_4 : w4 236 = pt.cdTbl := packPlan_keep f4 (by decide) (by decide) v3
  refine packPlan_seq (by omega) hw4
    (packPlan_aAddMulC hw hw4 237 236 88 3 (by decide) (by decide) v3_4 v4 (by decide) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  change w5 237 = pt.oldToNtt at v5
  have hfr5 := packPlan_fr_cons_reg (packPlan_fr_cons_reg hfr3 rfl f4) rfl f5
  refine packPlan_seq (by omega) hw5
    (packPlan_aAddV hw hw5 232 237 223 (by decide) (by decide) v5
      ((packPlanFr_reg hfr5 (Or.inl rfl) (by decide) rfl).trans hA0) (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  change w6 232 = pt.aArr at v6
  have hfr6 := packPlan_fr_cons_reg hfr5 rfl f6
  refine packPlan_mono le_rfl
    (packPlan_aAddMulC hw hw6 233 232 226 2 (by decide) (by decide) v6
      ((packPlanFr_reg hfr6 (Or.inl rfl) (by decide) rfl).trans hG) (by decide) (by omega))
    fun w7 _ ⟨v7, f7⟩ => ?_
  have h27 : packPlanFr [88, 232, 233, 236, 237] 0 0 w2 w7 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f3) rfl f4) rfl f5) rfl f6) rfl f7
  refine ⟨(packPlanFr_reg h27 (Or.inl rfl) (by decide) rfl).trans v1_2,
    packPlan_keep f7 (by decide) (by decide)
      (packPlan_keep f6 (by decide) (by decide) (packPlan_keep f5 (by decide) (by decide) v3_4)),
    packPlan_keep f7 (by decide) (by decide) (packPlan_keep f6 (by decide) (by decide) v5),
    packPlan_keep f7 (by decide) (by decide) v6, v7,
    packPlan_fr_cons_reg hfr6 rfl f7⟩

private lemma ppl_init0c2 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    (hpoolw : pt.pool < 2 ^ w)
    (hS : wm 233 = pt.supArcs) (hA0 : wm 223 = packPlanNumA0 pt.nX pt.Lp pt.m)
    (hG : wm 226 = packPlanNumG pt.nX pt.Lp pt.m)
    (hV : wm 227 = packPlanNumV pt.nX pt.Lp pt.m) :
    packPlanRuns w R A u Dc packPlanHInit0c2 wm om (264 * w + 1200)
      (fun w' => w' 238 = pt.oldToGam ∧ w' 239 = pt.nttToGam ∧ w' 240 = pt.gamToCd ∧
        w' 234 = pt.vertHdr ∧ w' 241 = pt.uRel ∧ w' 242 = pt.wRel ∧ w' dvHeap = pt.pool ∧
        packPlanFr [49, 234, 238, 239, 240, 241, 242] 0 0 wm w') := by
  have hc := pt.chain
  dsimp only [packPlanHInit0c2, mSeqList]
  refine packPlan_cost
    (c1 := (66 * w + 210) + (120 + (120 + (120 +
      ((66 * w + 210) + ((66 * w + 210) + (66 * w + 210))))))) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aAddMulC hw hwm 238 233 226 16 (by decide) (by decide) hS hG (by decide) (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  change w1 238 = pt.oldToGam at v1
  have r1 : packPlanFr [49, 234, 238, 239, 240, 241, 242] 0 0 wm w1 := packPlanFr_of_reg rfl f1
  refine packPlan_seq (by omega) hw1
    (packPlan_aAddV hw hw1 239 238 223 (by decide) (by decide) v1
      ((packPlanFr_reg r1 (Or.inl rfl) (by decide) rfl).trans hA0) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  change w2 239 = pt.nttToGam at v2
  have r2 := packPlan_fr_cons_reg r1 rfl f2
  refine packPlan_seq (by omega) hw2
    (packPlan_aAddV hw hw2 240 239 226 (by decide) (by decide) v2
      ((packPlanFr_reg r2 (Or.inl rfl) (by decide) rfl).trans hG) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  change w3 240 = pt.gamToCd at v3
  have r3 := packPlan_fr_cons_reg r2 rfl f3
  refine packPlan_seq (by omega) hw3
    (packPlan_aAddV hw hw3 234 240 226 (by decide) (by decide) v3
      ((packPlanFr_reg r3 (Or.inl rfl) (by decide) rfl).trans hG) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  change w4 234 = pt.vertHdr at v4
  have r4 := packPlan_fr_cons_reg r3 rfl f4
  refine packPlan_seq (by omega) hw4
    (packPlan_aAddMulC hw hw4 241 234 227 9 (by decide) (by decide) v4
      ((packPlanFr_reg r4 (Or.inl rfl) (by decide) rfl).trans hV) (by decide) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  change w5 241 = pt.uRel at v5
  have r5 := packPlan_fr_cons_reg r4 rfl f5
  refine packPlan_seq (by omega) hw5
    (packPlan_aAddMulC hw hw5 242 241 226 2 (by decide) (by decide) v5
      ((packPlanFr_reg r5 (Or.inl rfl) (by decide) rfl).trans hG) (by decide) (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  change w6 242 = pt.wRel at v6
  have r6 := packPlan_fr_cons_reg r5 rfl f6
  refine packPlan_mono le_rfl
    (packPlan_aAddMulC hw hw6 dvHeap 242 226 2 (by decide) (by decide) v6
      ((packPlanFr_reg r6 (Or.inl rfl) (by decide) rfl).trans hG) (by decide) (by omega))
    fun w7 _ ⟨v7, f7⟩ => ?_
  have s47 : packPlanFr [49, 241, 242] 0 0 w4 w7 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f5) rfl f6) rfl f7
  have s37 : packPlanFr [49, 234, 241, 242] 0 0 w3 w7 :=
    packPlanFr_trans (packPlanFr_of_reg rfl f4) (packPlanFr_widen_empty rfl s47)
  have s27 : packPlanFr [49, 234, 240, 241, 242] 0 0 w2 w7 :=
    packPlanFr_trans (packPlanFr_of_reg rfl f3) (packPlanFr_widen_empty rfl s37)
  have s17 : packPlanFr [49, 234, 239, 240, 241, 242] 0 0 w1 w7 :=
    packPlanFr_trans (packPlanFr_of_reg rfl f2) (packPlanFr_widen_empty rfl s27)
  exact ⟨(packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans v1,
    (packPlanFr_reg s27 (Or.inl rfl) (by decide) rfl).trans v2,
    (packPlanFr_reg s37 (Or.inl rfl) (by decide) rfl).trans v3,
    (packPlanFr_reg s47 (Or.inl rfl) (by decide) rfl).trans v4,
    packPlan_keep f7 (by decide) (by decide) (packPlan_keep f6 (by decide) (by decide) v5),
    packPlan_keep f7 (by decide) (by decide) v6, v7,
    packPlan_fr_cons_reg r6 rfl f7⟩

private lemma ppl_initHdr {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    {s1Sz bS bE maxDeg maxArgs : ℕ}
    (h300 : 300 ≤ pt.hp0) (hend : pt.hp0 + 12 < 2 ^ w)
    (hs1 : s1Sz < 2 ^ w) (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w)
    (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w)
    (hPl : wm dvPlanPtr = pt.hp0) (hV : wm 227 = packPlanNumV pt.nX pt.Lp pt.m)
    (hG : wm 226 = packPlanNumG pt.nX pt.Lp pt.m)
    (hA : wm 232 = pt.aArr) (hS : wm 233 = pt.supArcs) (hVH : wm 234 = pt.vertHdr) :
    packPlanRuns w R A u Dc (packPlanHInitHdr s1Sz bS bE maxDeg maxArgs) wm om 2450
      (fun w' => PackPlanHdrMem w' pt.hp0 (packPlanNumV pt.nX pt.Lp pt.m)
          (packPlanNumG pt.nX pt.Lp pt.m) bS bE s1Sz maxDeg maxArgs
          pt.aArr pt.supArcs pt.vertHdr ∧
        packPlanFr [88] pt.hp0 (pt.hp0 + 12) wm w') := by
  dsimp only [packPlanHInitHdr]
  refine packPlan_cost (c1 := 50 + 200 * 12) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aV hw hwm dvTmp1 dvPlanPtr (by decide) hPl) fun w1 hw1 ⟨ht1, hf1⟩ => ?_
  have hok : ∀ it ∈ ([.inr 227, .inr 226, .inl 0, .inl bS, .inl bE, .inl s1Sz,
      .inl maxDeg, .inl maxArgs, .inr 232, .inr 233, .inr 233, .inr 234] : List (ℕ ⊕ ℕ)),
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvTmp1) it := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : 32 ≤ 227 ∧ 227 < 300 ∧ 227 ≠ dvTmp1)
    · exact (by decide : 32 ≤ 226 ∧ 226 < 300 ∧ 226 ≠ dvTmp1)
    · exact Nat.two_pow_pos w
    · exact hbS
    · exact hbE
    · exact hs1
    · exact hmD
    · exact hmA
    · exact (by decide : 32 ≤ 232 ∧ 232 < 300 ∧ 232 ≠ dvTmp1)
    · exact (by decide : 32 ≤ 233 ∧ 233 < 300 ∧ 233 ≠ dvTmp1)
    · exact (by decide : 32 ≤ 233 ∧ 233 < 300 ∧ 233 ≠ dvTmp1)
    · exact (by decide : 32 ≤ 234 ∧ 234 < 300 ∧ 234 ≠ dvTmp1)
  refine packPlan_mono le_rfl
    (packPlan_writeItems hw dvTmp1 (by decide) _ hw1 hok ht1 h300 hend)
    fun w2 _ ⟨_, hg, hf2⟩ => ?_
  have hk : ∀ s v, 32 ≤ s → s ≠ dvTmp1 → wm s = v → w1 s = v :=
    fun _ _ h1 h2 hv => packPlan_keep hf1 h1 h2 hv
  have hgi : ∀ (k : ℕ) (hk : k < 12),
      w2 (pt.hp0 + k) = packPlanItemVal w1
        (([.inr 227, .inr 226, .inl 0, .inl bS, .inl bE, .inl s1Sz,
          .inl maxDeg, .inl maxArgs, .inr 232, .inr 233, .inr 233, .inr 234] :
          List (ℕ ⊕ ℕ))[k]'hk) := fun k hk => hg ⟨k, hk⟩
  exact ⟨⟨(hgi 0 (by decide)).trans (hk 227 _ (by decide) (by decide) hV),
    (hgi 1 (by decide)).trans (hk 226 _ (by decide) (by decide) hG),
    hgi 2 (by decide), hgi 3 (by decide), hgi 4 (by decide), hgi 5 (by decide),
    hgi 6 (by decide), hgi 7 (by decide),
    (hgi 8 (by decide)).trans (hk 232 _ (by decide) (by decide) hA),
    (hgi 9 (by decide)).trans (hk 233 _ (by decide) (by decide) hS),
    (hgi 10 (by decide)).trans (hk 233 _ (by decide) (by decide) hS),
    (hgi 11 (by decide)).trans (hk 234 _ (by decide) (by decide) hVH)⟩,
    packPlanFr_trans (packPlanFr_of_reg rfl hf1) hf2⟩

private lemma ppl_phase0_cost_le (w : ℕ) :
    480 + ((132 * w + 840) + (470 + ((198 * w + 1050) + ((264 * w + 1200) + 2450)))) ≤
      packPlanPhase0Cost w := by
  dsimp only [packPlanPhase0Cost]; omega

private lemma ppl_pt_basic_lt (pt : PackPlanPtrs) {B : ℕ}
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < B) :
    pt.pool < B ∧ pt.hp0 + 12 < B ∧
    packPlanNumA0 pt.nX pt.Lp pt.m < B ∧ packPlanNumV pt.nX pt.Lp pt.m < B := by
  have hp : pt.pool < B := by
    rw [pt.pool_eq]
    have : packPlanStaticSz pt.nX pt.Lp pt.m ≤ packPlanHeapSz pt.nX pt.Lp pt.m :=
      Nat.le_add_right _ _
    omega
  have hc := pt.chain
  exact ⟨hp, by omega, by omega, by omega⟩

/-- Correctness of Phase 0 (nonempty `nX ≥ 1`). -/
lemma packPlan_phase0 {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (pt : PackPlanPtrs)
    {graphP colP phiP fgPtr eqPtr slotInvOff vTblP aTblP slotInvP
      s1Sz bS bE maxDeg maxArgs : ℕ}
    (hnX : 1 ≤ pt.nX) (h300 : 300 ≤ pt.hp0)
    (hEnd : pt.hp0 + packPlanHeapSz pt.nX pt.Lp pt.m < 2 ^ w)
    (hfg300 : 300 ≤ fgPtr) (hfgw : fgPtr + 4 < 2 ^ w)
    (heq300 : 300 ≤ eqPtr) (heqw : eqPtr + slotInvOff < 2 ^ w)
    (hs1 : s1Sz < 2 ^ w) (hbS : bS < 2 ^ w) (hbE : bE < 2 ^ w)
    (hmD : maxDeg < 2 ^ w) (hmA : maxArgs < 2 ^ w)
    (hNX : wm dvCurNX = pt.nX) (hL : wm dvCurL = lanePackBits pt.m + pt.Lp)
    (hPos : wm dvCurNumPos = packPlanNumPos pt.nX pt.Lp pt.m)
    (hGr : wm dvCurGraph = graphP) (hCol : wm dvColArrPtr = colP) (hPhi : wm dvPhiArrPtr = phiP)
    (hFg : wm dvCurFg = fgPtr) (hEq : wm dvEqTblPtr = eqPtr) (hHp : wm dvHeap = pt.hp0)
    (hmV : wm (fgPtr + 2) = vTblP) (hmA' : wm (fgPtr + 3) = aTblP)
    (hmS : wm (eqPtr + slotInvOff) = slotInvP) :
    packPlanRuns w R A u Dc
      (packPlanHPhase0 pt.m slotInvOff s1Sz bS bE maxDeg maxArgs) wm om (packPlanPhase0Cost w)
      (fun w' => PackPlanEnv w' pt graphP colP phiP fgPtr vTblP aTblP slotInvP ∧
        w' dvHeap = pt.pool ∧
        PackPlanHdrMem w' pt.hp0 (packPlanNumV pt.nX pt.Lp pt.m)
          (packPlanNumG pt.nX pt.Lp pt.m) bS bE s1Sz maxDeg maxArgs
          pt.aArr pt.supArcs pt.vertHdr ∧
        packPlanFr packPlanClobs pt.hp0 pt.dotTbl wm w') := by
  obtain ⟨hLw, hLpw, _, hjlw, _, hm2w, hmw, _, hQh, _, _, _⟩ :=
    packPlan_bounds_of_heap hw hnX hEnd
  obtain ⟨hpoolw, hhp12w, hA0w, hVw⟩ := ppl_pt_basic_lt pt hEnd
  have hw1_le : 1 ≤ w := le_trans (by decide) hw
  dsimp only [packPlanHPhase0, mSeqList]
  refine packPlan_cost (ppl_phase0_cost_le w) ?_
  refine packPlan_seq hw1_le hwm
    (ppl_init0a1 hw hwm pt hLw hmw hA0w hL hPos)
    fun w1 hw1 ⟨a0, a1, a2, a3, f1⟩ => ?_
  refine packPlan_seq hw1_le hw1
    (ppl_init0a2 hw hw1 pt hLpw hjlw hmw hQh hVw
      ((packPlanFr_reg f1 (Or.inl rfl) (by decide) rfl).trans hNX)
      ((packPlanFr_reg f1 (Or.inl rfl) (by decide) rfl).trans hPos) a0)
    fun w2 hw2 ⟨b0, b1, b2, b3, b4, f2⟩ => ?_
  have g2 : packPlanFr [220, 221, 222, 223, 224, 225, 226, 227, 228] 0 0 wm w2 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl f1) (packPlanFr_widen_empty rfl f2)
  refine packPlan_seq hw1_le hw2
    (ppl_init0b hw hw2 hfg300 hfgw heq300 heqw
      ((packPlanFr_reg g2 (Or.inl rfl) (by decide) rfl).trans hHp)
      ((packPlanFr_reg g2 (Or.inl rfl) (by decide) rfl).trans hFg)
      ((packPlanFr_reg g2 (Or.inl rfl) (by decide) rfl).trans hEq)
      ((packPlanFr_heap g2 rfl (le_trans hfg300 (Nat.le_add_right _ _))
        (Or.inr (Nat.zero_le _))).trans hmV)
      ((packPlanFr_heap g2 rfl (le_trans hfg300 (Nat.le_add_right _ _))
        (Or.inr (Nat.zero_le _))).trans hmA')
      ((packPlanFr_heap g2 rfl (le_trans heq300 (Nat.le_add_right _ _))
        (Or.inr (Nat.zero_le _))).trans hmS))
    fun w3 hw3 ⟨c0, c1, c2, c3, f3⟩ => ?_
  have g3 : packPlanFr packPlanClobs 0 0 wm w3 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl g2) (packPlanFr_widen_empty rfl f3)
  have a3_3 : w3 223 = packPlanNumA0 pt.nX pt.Lp pt.m :=
    (packPlanFr_reg f3 (Or.inl rfl) (by decide) rfl).trans
      ((packPlanFr_reg f2 (Or.inl rfl) (by decide) rfl).trans a3)
  have b2_3 : w3 226 = packPlanNumG pt.nX pt.Lp pt.m :=
    (packPlanFr_reg f3 (Or.inl rfl) (by decide) rfl).trans b2
  refine packPlan_seq hw1_le hw3
    (ppl_init0c1 hw hw3 pt hm2w hQh hpoolw c0
      ((packPlanFr_reg g3 (Or.inl rfl) (by decide) rfl).trans hNX) a3_3 b2_3)
    fun w4 hw4 ⟨d0, d1, d2, d3, d4, f4⟩ => ?_
  have a3_4 := (packPlanFr_reg f4 (Or.inl rfl) (by decide) rfl).trans a3_3
  have b2_4 := (packPlanFr_reg f4 (Or.inl rfl) (by decide) rfl).trans b2_3
  have b4_4 := (packPlanFr_reg f4 (Or.inl rfl) (by decide) rfl).trans
    ((packPlanFr_reg f3 (Or.inl rfl) (by decide) rfl).trans b4)
  refine packPlan_seq hw1_le hw4
    (ppl_init0c2 hw hw4 pt hpoolw d4 a3_4 b2_4 b4_4)
    fun w5 hw5 ⟨e0, e1, e2, e3, e4, e5, e6, f5⟩ => ?_
  have c0_5 := (packPlanFr_reg f5 (Or.inl rfl) (by decide) rfl).trans
    ((packPlanFr_reg f4 (Or.inl rfl) (by decide) rfl).trans c0)
  have b4_5 := (packPlanFr_reg f5 (Or.inl rfl) (by decide) rfl).trans b4_4
  have b2_5 := (packPlanFr_reg f5 (Or.inl rfl) (by decide) rfl).trans b2_4
  have d3_5 := (packPlanFr_reg f5 (Or.inl rfl) (by decide) rfl).trans d3
  have d4_5 := (packPlanFr_reg f5 (Or.inl rfl) (by decide) rfl).trans d4
  refine packPlan_mono le_rfl
    (ppl_initHdr hw hw5 pt h300 hhp12w hs1 hbS hbE hmD hmA c0_5 b4_5 b2_5 d3_5 d4_5 e3)
    fun w6 _ ⟨hhdr, f6⟩ => ?_
  have g5 : packPlanFr packPlanClobs 0 0 wm w5 :=
    packPlanFr_trans (packPlanFr_trans g3 (packPlanFr_widen_empty rfl f4))
      (packPlanFr_widen_empty rfl f5)
  have g6 : packPlanFr packPlanClobs pt.hp0 pt.dotTbl wm w6 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl g5)
      (packPlanFr_widen rfl le_rfl le_rfl f6)
  have k6 : ∀ s, 32 ≤ s ∧ s < 300 → packPlanNotInB s [88] = true → w6 s = w5 s :=
    fun s hs hn => packPlanFr_reg f6 (Or.inr h300) hs hn
  have k46 : ∀ s, 32 ≤ s ∧ s < 300 →
      packPlanNotInB s [49, 88, 234, 238, 239, 240, 241, 242] = true → w6 s = w4 s := by
    have fr : packPlanFr [49, 88, 234, 238, 239, 240, 241, 242] pt.hp0 (pt.hp0 + 12) w4 w6 :=
      packPlanFr_trans (packPlanFr_widen_empty rfl f5) (packPlanFr_widen rfl le_rfl le_rfl f6)
    exact fun s hs hn => packPlanFr_reg fr (Or.inr h300) hs hn
  have k36 : ∀ s, 32 ≤ s ∧ s < 300 →
      packPlanNotInB s [49, 88, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242] = true →
      w6 s = w3 s := by
    have fr : packPlanFr [49, 88, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242]
        pt.hp0 (pt.hp0 + 12) w3 w6 :=
      packPlanFr_trans (packPlanFr_widen_empty rfl f4)
        (packPlanFr_trans (packPlanFr_widen_empty rfl f5) (packPlanFr_widen rfl le_rfl le_rfl f6))
    exact fun s hs hn => packPlanFr_reg fr (Or.inr h300) hs hn
  have k26 : ∀ s, 32 ≤ s ∧ s < 300 →
      packPlanNotInB s [49, 88, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241,
        242, 274] = true → w6 s = w2 s := fun s hs hn =>
    (k36 s hs (packPlan_notInB_sub rfl hn)).trans
      (packPlanFr_reg f3 (Or.inl rfl) hs (packPlan_notInB_sub rfl hn))
  have k16 : ∀ s, 32 ≤ s ∧ s < 300 →
      packPlanNotInB s [49, 88, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236,
        237, 238, 239, 240, 241, 242, 274] = true → w6 s = w1 s := fun s hs hn =>
    (k26 s hs (packPlan_notInB_sub rfl hn)).trans
      (packPlanFr_reg f2 (Or.inl rfl) hs (packPlan_notInB_sub rfl hn))
  have k06 : ∀ s, 32 ≤ s ∧ s < 300 → packPlanNotInB s packPlanClobs = true → w6 s = wm s :=
    fun s hs hn => packPlanFr_reg g6 (Or.inr h300) hs hn
  refine ⟨⟨(k06 _ (by decide) rfl).trans hNX,
    (k06 _ (by decide) rfl).trans hL,
    (k06 _ (by decide) rfl).trans hPos,
    (k06 _ (by decide) rfl).trans hGr,
    (k06 _ (by decide) rfl).trans hCol,
    (k06 _ (by decide) rfl).trans hPhi,
    (k06 _ (by decide) rfl).trans hFg,
    (k6 _ (by decide) rfl).trans c0_5,
    (k16 _ (by decide) rfl).trans a0,
    (k16 _ (by decide) rfl).trans a1,
    (k16 _ (by decide) rfl).trans a2,
    (k16 _ (by decide) rfl).trans a3,
    (k26 _ (by decide) rfl).trans b0,
    (k26 _ (by decide) rfl).trans b1,
    (k6 _ (by decide) rfl).trans b2_5,
    (k6 _ (by decide) rfl).trans b4_5,
    (k26 _ (by decide) rfl).trans b3,
    (k36 _ (by decide) rfl).trans c1,
    (k36 _ (by decide) rfl).trans c2,
    (k36 _ (by decide) rfl).trans c3,
    (k6 _ (by decide) rfl).trans d3_5,
    (k6 _ (by decide) rfl).trans d4_5,
    (k6 _ (by decide) rfl).trans e3,
    (k46 _ (by decide) rfl).trans d0,
    (k46 _ (by decide) rfl).trans d1,
    (k46 _ (by decide) rfl).trans d2,
    (k6 _ (by decide) rfl).trans e0,
    (k6 _ (by decide) rfl).trans e1,
    (k6 _ (by decide) rfl).trans e2,
    (k6 _ (by decide) rfl).trans e4,
    (k6 _ (by decide) rfl).trans e5⟩,
    (k6 _ (by decide) rfl).trans e6, hhdr, g6⟩

/-! ##### Phase 1a: Precomputing `dotTbl` -/

def packPlanHParityBody : MemStmt :=
  mSeqList
    [ hAssign dvTmp5 (eAnd (eV dvTmp3) (eC 1)),
      hAssign dvTmp4 (eXor (eV dvTmp4) (eV dvTmp5)),
      hAssign dvTmp3 (eShr (eV dvTmp3) (eC 1)) ]

def packPlanHDotUBody (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp3 (eAnd (eV dvTmp1) (eV dvJ)),
      hAssign dvTmp4 (eC 0),
      hForRange dvQ dvQBnd (eC 0) (eC (m + 2)) packPlanHParityBody,
      hStore (eAdd (eV dvTmp2) (eV dvJ)) (eV dvTmp4) ]

def packPlanHDotXBody (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eLoad (eAdd (eV dvColArrPtr) (eV dvI))),
      hAssign dvTmp2 (eShl (eV dvI) (eC (m + 2))),
      hAssign dvTmp2 (eAdd (eV packPlanRDotTbl) (eV dvTmp2)),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (m + 2))) (packPlanHDotUBody m) ]

/-- Phase 1a: fills `dotTbl[0 .. nX * 2^(m+2))`. -/
def packPlanHPhase1a (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packPlanHDotXBody m)

def packPlanDotUCost (m : ℕ) : ℕ := (m + 2) * 534 + 446
def packPlanDotXCost (m : ℕ) : ℕ := 2 ^ (m + 2) * (packPlanDotUCost m + 174) + 516
def packPlanPhase1aCost (nX m : ℕ) : ℕ := nX * (packPlanDotXCost m + 174) + 126

lemma packPlanHPhase1a_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase1a m) := by
  obtain ⟨h16, _, h2m2, _, _, hsh, _⟩ := packPlan_param_lt_J m
  have hP : packPlanWF K packPlanHParityBody :=
    packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega)))
  have hU : packPlanWF K (packPlanHDotUBody m) :=
    packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
      (packPlanWF_seq (packPlanWF_for (by omega) (by decide) (by decide)
        (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K)
        (by simp [HExpr.maxConst]; omega) hP)
      (packPlanWF_store (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl
        (by simp [HExpr.maxConst]) (Nat.zero_le K))))
  have hX : packPlanWF K (packPlanHDotXBody m) :=
    packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
      (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
      (packPlanWF_for (by omega) (by decide) (by decide)
        (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K)
        (by simp [HExpr.maxConst]; omega) hU)))
  exact packPlanWF_for (by omega) (by decide) (by decide)
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K) hX

private lemma ppl_parityLoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (K t0 : ℕ) (hKw : K < 2 ^ w)
    (ht : wm dvTmp3 = t0) (ha : wm dvTmp4 = 0) :
    packPlanRuns w R A u Dc (hForRange dvQ dvQBnd (eC 0) (eC K) packPlanHParityBody) wm om
      (K * 534 + 126)
      (fun w' => w' dvTmp4 = packPlanParity K t0 ∧
        packPlanFr [82, 83, 90, 91, 92] 0 0 wm w') := by
  have hns : packPlanHParityBody.NoStoreOut = true := by
    simp [packPlanHParityBody, mSeqList, MemStmt.NoStoreOut, hAssign_noStoreOut]
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  refine packPlan_mono (c1 := K * (360 + 174) + 126) (by omega)
    (packPlan_for0C hw dvQ dvQBnd (by decide) (by decide) (by decide) K packPlanHParityBody 360
      hns hwm hKw
      (fun k w' => w' 90 = t0 >>> k ∧ w' 91 = packPlanParity k t0 ∧
        packPlanFr [82, 83, 90, 91, 92] 0 0 wm w')
      (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
        ⟨(heq 90 (by decide) (by decide) (by decide)).symm.trans h1,
         (heq 91 (by decide) (by decide) (by decide)).symm.trans h2,
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨by rw [Nat.shiftRight_zero]; exact ht,
       ha, packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 _ hw1 hq hqb ⟨h1, h2, hfr⟩ => ?_))
    (fun _ _ ⟨_, h2, h3⟩ => ⟨h2, h3⟩)
  dsimp only [packPlanHParityBody, mSeqList]
  refine packPlan_cost (c1 := 120 + (120 + 120)) (by omega) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aAndC hw hw1 92 90 1 (by decide) h1 h1w) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aXorV hw hw2 91 91 92 (by decide) (by decide)
      (packPlan_keep f2 (by decide) (by decide) h2) v2) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_mono le_rfl
    (packPlan_aShrC hw hw3 90 90 1 (by decide)
      (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) h1))
      (by omega)) fun w4 _ ⟨v4, f4⟩ => ?_
  refine ⟨packPlan_keep f4 (by decide) (by decide)
      (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) hq)),
    packPlan_keep f4 (by decide) (by decide)
      (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) hqb)),
    by rw [v4, Nat.shiftRight_add],
    packPlan_keep f4 (by decide) (by decide) v3,
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg hfr rfl f2) rfl f3) rfl f4⟩

private lemma ppl_dotULoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m col base : ℕ)
    (h2m2w : 2 ^ (m + 2) < 2 ^ w) (hb300 : 300 ≤ base) (hbw : base + 2 ^ (m + 2) < 2 ^ w)
    (hcol : wm dvTmp1 = col) (hbase : wm dvTmp2 = base) :
    packPlanRuns w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (m + 2))) (packPlanHDotUBody m)) wm om
      (2 ^ (m + 2) * (packPlanDotUCost m + 174) + 126)
      (fun w' => (∀ uv < 2 ^ (m + 2), w' (base + uv) = packPlanParity (m + 2) (col &&& uv)) ∧
        packPlanFr [80, 81, 82, 83, 90, 91, 92] base (base + 2 ^ (m + 2)) wm w') := by
  have hns : (packPlanHDotUBody m).NoStoreOut = true := by
    simp [packPlanHDotUBody, packPlanHParityBody, mSeqList, MemStmt.NoStoreOut,
      hAssign_noStoreOut, hStore_noStoreOut, hForRange_noStoreOut]
  have hm2w : m + 2 < 2 ^ w := lt_trans Nat.lt_two_pow_self h2m2w
  refine packPlan_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ (m + 2))
    (packPlanHDotUBody m) (packPlanDotUCost m) hns hwm h2m2w
    (fun k w' => (∀ uv < k, w' (base + uv) = packPlanParity (m + 2) (col &&& uv)) ∧
      packPlanFr [80, 81, 82, 83, 90, 91, 92] base (base + k) wm w')
    (fun k w1 w2 heq ⟨h1, h2⟩ =>
      ⟨fun uv huv => (heq _ (by omega) (packPlan_ne_reg (by omega) (by decide))
          (packPlan_ne_reg (by omega) (by decide))).symm.trans (h1 uv huv),
       packPlan_fr_idx_bnd rfl rfl heq h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPlanFr_refl _ _ _ _⟩
    (fun k w1 om1 hk hw1 hj hjb ⟨hprev, hfr⟩ => ?_)
  dsimp only [packPlanHDotUBody, mSeqList, packPlanDotUCost]
  have hc1 : w1 88 = col := (packPlanFr_reg hfr (Or.inr hb300) (by decide) rfl).trans hcol
  have hb1 : w1 89 = base := (packPlanFr_reg hfr (Or.inr hb300) (by decide) rfl).trans hbase
  refine packPlan_cost (c1 := 120 + (50 + (((m + 2) * 534 + 126) + 150)))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aAndV hw hw1 90 88 80 (by decide) (by decide) hc1 hj) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aC hw hw2 91 0 (Nat.two_pow_pos w)) fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_seq (by omega) hw3
    (ppl_parityLoop hw hw3 (m + 2) (col &&& k) hm2w
      (packPlan_keep f3 (by decide) (by decide) v2) v3) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s14 : packPlanFr [82, 83, 90, 91, 92] 0 0 w1 w4 :=
    packPlanFr_trans (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f2) rfl f3) f4
  have hb4 := (packPlanFr_reg s14 (Or.inl rfl) (by decide) rfl).trans hb1
  have hj4 := (packPlanFr_reg s14 (Or.inl rfl) (by decide) rfl).trans hj
  have hjb4 := (packPlanFr_reg s14 (Or.inl rfl) (by decide) rfl).trans hjb
  refine packPlan_mono le_rfl
    (packPlan_sAddVV hw hw4 89 80 91 (by decide) (by decide) (by decide) hb4 hj4 (by omega) v4)
    fun w5 _ ⟨v5, f5⟩ => ?_
  refine ⟨packPlan_keep f5 (by decide) (packPlan_ne_reg (by omega) (by decide)).symm hj4,
    packPlan_keep f5 (by decide) (packPlan_ne_reg (by omega) (by decide)).symm hjb4,
    fun uv huv => ?_, ?_⟩
  · by_cases heq : uv = k
    · subst heq; exact v5
    · exact (f5 _ (by omega) (by omega)).trans
        ((packPlanFr_heap s14 rfl (by omega) (Or.inr (Nat.zero_le _))).trans (hprev uv (by omega)))
  · exact packPlan_fr_cons_addr
      (packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
        (packPlanFr_widen_empty rfl s14)) (by omega) (by omega) f5

/-- Correctness of Phase 1a (`dotTbl`). -/
lemma packPlan_phase1a {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    {colP phiP dotP : ℕ}
    (hm2w : m + 2 < w) (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hcol300 : 300 ≤ colP) (hcolEnd : colP + cf.nX ≤ dotP)
    (hdotw : dotP + cf.nX * 2 ^ (m + 2) < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hCol : wm dvColArrPtr = colP)
    (hDot : wm packPlanRDotTbl = dotP)
    (hPC : PackColorMem wm colP phiP cf hd hL) :
    packPlanRuns w R A u Dc (packPlanHPhase1a m) wm om (packPlanPhase1aCost cf.nX m)
      (fun w' => PackPlanDotMem w' dotP cf (canonPackSetup cf.G hd hL cf.eX) ∧
        packPlanFr packPlanWorkClobs dotP (dotP + cf.nX * 2 ^ (m + 2)) wm w') := by
  have hns : (packPlanHDotXBody m).NoStoreOut = true := by
    simp [packPlanHDotXBody, packPlanHDotUBody, packPlanHParityBody, mSeqList,
      MemStmt.NoStoreOut, hAssign_noStoreOut, hStore_noStoreOut, hForRange_noStoreOut]
  have hdot300 : 300 ≤ dotP := by omega
  let P := canonPackSetup cf.G hd hL cf.eX
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvI dvIBnd dvCurNX (by decide) (by decide) (by decide)
      (by decide) (by decide) cf.nX (packPlanHDotXBody m) (packPlanDotXCost m) hns hwm hNX
      (fun k w' =>
        (∀ (ix : Fin cf.nX), ix.val < k → ∀ uv < 2 ^ (m + 2),
          w' (dotP + (ix.val * 2 ^ (m + 2) + uv)) =
            if LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (m + 2) uv) = 1 then 1 else 0) ∧
        packPlanFr packPlanWorkClobs dotP (dotP + k * 2 ^ (m + 2)) wm w')
      (fun k w1 w2 heq ⟨h1, h2⟩ =>
        ⟨fun ix hix uv huv => (heq _ (by omega) (packPlan_ne_reg (by omega) (by decide))
            (packPlan_ne_reg (by omega) (by decide))).symm.trans (h1 ix hix uv huv),
         packPlan_fr_idx_bnd rfl rfl heq h2⟩)
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simpa using packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hi hib ⟨hprev, hfr⟩ => ?_))
    (fun _ _ ⟨h1, h2⟩ => ⟨fun ix uv huv => h1 ix ix.isLt uv huv, h2⟩)
  have hstep_le : (k + 1) * 2 ^ (m + 2) ≤ cf.nX * 2 ^ (m + 2) := Nat.mul_le_mul_right _ hk
  have hk_le : k * 2 ^ (m + 2) ≤ (k + 1) * 2 ^ (m + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hmul_eq : (k + 1) * 2 ^ (m + 2) = k * 2 ^ (m + 2) + 2 ^ (m + 2) := by ring
  have hbase_w : dotP + k * 2 ^ (m + 2) + 2 ^ (m + 2) < 2 ^ w := by
    rw [Nat.add_assoc, ← hmul_eq]
    exact lt_of_le_of_lt (Nat.add_le_add_left hstep_le dotP) hdotw
  have hCol1 := (packPlanFr_reg hfr (Or.inr hdot300) (by decide) rfl).trans hCol
  have hDot1 := (packPlanFr_reg hfr (Or.inr hdot300) (by decide) rfl).trans hDot
  have hcm : w1 (colP + k) = wm (colP + k) :=
    packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))
  dsimp only [packPlanHDotXBody, mSeqList, packPlanDotXCost]
  refine packPlan_cost
    (c1 := 150 + (120 + (120 + (2 ^ (m + 2) * (packPlanDotUCost m + 174) + 126))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aLoadAddV hw hw1 88 dvColArrPtr 78 (by decide) (by decide) hCol1 hi
      (by omega) (by omega) hcm) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aShlC hw hw2 89 78 (m + 2) (by decide)
      (packPlan_keep f2 (by decide) (by decide) hi) hm2w
      (lt_of_le_of_lt (le_trans (Nat.le_add_left _ dotP) (Nat.le_add_right _ _)) hbase_w))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_seq (by omega) hw3
    (packPlan_aAddV hw hw3 89 packPlanRDotTbl 89 (by decide) (by decide)
      (packPlan_keep f3 (by decide) (by decide) (packPlan_keep f2 (by decide) (by decide) hDot1))
      v3 (lt_of_le_of_lt (Nat.le_add_right _ _) hbase_w)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have v2_4 := packPlan_keep f4 (by decide) (by decide)
    (packPlan_keep f3 (by decide) (by decide) v2)
  refine packPlan_mono le_rfl
    (ppl_dotULoop hw hw4 m (wm (colP + k)) (dotP + k * 2 ^ (m + 2)) h2m2w
      (by omega) hbase_w v2_4 v4) fun w5 _ ⟨hrow, f5⟩ => ?_
  have s15 : packPlanFr [80, 81, 82, 83, 88, 89, 90, 91, 92]
      (dotP + k * 2 ^ (m + 2)) (dotP + k * 2 ^ (m + 2) + 2 ^ (m + 2)) w1 w5 :=
    packPlanFr_trans
      (packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f2) rfl f3) rfl f4)
      (packPlanFr_widen rfl le_rfl le_rfl f5)
  refine ⟨(packPlanFr_reg s15 (Or.inr (by omega)) (by decide) rfl).trans hi,
    (packPlanFr_reg s15 (Or.inr (by omega)) (by decide) rfl).trans hib,
    fun ix hix uv huv => ?_, ?_⟩
  · by_cases heq : ix.val = k
    · have hfe : ix = ⟨k, hk⟩ := Fin.ext heq
      subst hfe
      rw [← Nat.add_assoc, hrow uv huv, packPlanParity_eq_dot, ← packColorMem_col_eq hPC ⟨k, hk⟩]
      rfl
    · have hlt : ix.val * 2 ^ (m + 2) + uv < k * 2 ^ (m + 2) :=
        packPlan_mulAdd_lt (by omega) huv
      exact (packPlanFr_heap s15 rfl (by omega) (Or.inl (by omega))).trans
        (hprev ix (by omega) uv huv)
  · exact packPlanFr_trans
      (packPlanFr_widen rfl le_rfl (Nat.add_le_add_left hk_le dotP) hfr)
      (packPlanFr_widen rfl (Nat.le_add_right _ _) (by rw [Nat.add_assoc, ← hmul_eq]) s15)

end PackPlanPhase01a

/-! ### §5: Phase 1b (`cdTbl`) -/

section PackPlanPhase1b

/-- Contiguous list of `ℕ × ℕ × ℕ` triples stored at `base`. -/
def PackPlanTriplesMem (wm : ℕ → ℕ) (base : ℕ) (ls : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (hk : k < ls.length),
    wm (base + 3 * k) = (ls[k]'hk).1 ∧
    wm (base + 3 * k + 1) = (ls[k]'hk).2.1 ∧
    wm (base + 3 * k + 2) = (ls[k]'hk).2.2

lemma packPlanTriplesMem_frame {w1 w2 : ℕ → ℕ} {base : ℕ} {ls : List (ℕ × ℕ × ℕ)}
    (h : PackPlanTriplesMem w1 base ls)
    (hf : ∀ x, base ≤ x → x < base + 3 * ls.length → w2 x = w1 x) :
    PackPlanTriplesMem w2 base ls := fun k hk => by
  obtain ⟨a, b, c⟩ := h k hk
  exact ⟨(hf _ (by omega) (by omega)).trans a,
    (hf _ (by omega) (by omega)).trans b,
    (hf _ (by omega) (by omega)).trans c⟩

lemma packPlanTriplesMem_snoc {wm : ℕ → ℕ} {base : ℕ} {ls : List (ℕ × ℕ × ℕ)}
    {t : ℕ × ℕ × ℕ} (h : PackPlanTriplesMem wm base ls)
    (h0 : wm (base + 3 * ls.length) = t.1)
    (h1 : wm (base + 3 * ls.length + 1) = t.2.1)
    (h2 : wm (base + 3 * ls.length + 2) = t.2.2) :
    PackPlanTriplesMem wm base (ls ++ [t]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < ls.length
  · simp only [List.getElem_append_left hlt]; exact h k hlt
  · have heq : k = ls.length := by omega
    subst heq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨h0, h1, h2⟩

/-- Appends `(tag, wm uS, wm hS)` at `wm rP0 + 3 * wm rP1` and increments `rP1`. -/
def packPlanHPushCd (tag uS hS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 (eAdd (eV packPlanRP0) (eMul (eV packPlanRP1) (eC 3))),
      packPlanHWriteItems dvTmp8 [.inl tag, .inr uS, .inr hS],
      hAssign packPlanRP1 (eAdd (eV packPlanRP1) (eC 1)) ]

lemma packPlanHPushCd_wf {K tag uS hS : ℕ} (h3 : 3 ≤ K) (ht : tag ≤ K)
    (hu : 32 ≤ uS ∧ uS < 300) (hh : 32 ≤ hS ∧ hS < 300) :
    packPlanWF K (packPlanHPushCd tag uS hS) := by
  dsimp only [packPlanHPushCd, mSeqList]
  refine packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst, h3])) ?_
  refine packPlanWF_seq (packPlanHWriteItems_wf (by omega) (by decide) _ fun it hit => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact ht
    · exact hu
    · exact hh
  · exact packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega)

private lemma ppl_pushCd {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (tag uS hS : ℕ) {base cnt uv hv : ℕ}
    (hu : 32 ≤ uS ∧ uS < 300 ∧ uS ≠ 95) (hh : 32 ≤ hS ∧ hS < 300 ∧ hS ≠ 95)
    (htw : tag < 2 ^ w) (hb300 : 300 ≤ base) (hend : base + 3 * (cnt + 1) < 2 ^ w)
    (hB : wm 243 = base) (hC : wm 244 = cnt) (hU : wm uS = uv) (hH : wm hS = hv) :
    packPlanRuns w R A u Dc (packPlanHPushCd tag uS hS) wm om (66 * w + 930)
      (fun w' => w' 244 = cnt + 1 ∧
        w' (base + 3 * cnt) = tag ∧
        w' (base + 3 * cnt + 1) = uv ∧
        w' (base + 3 * cnt + 2) = hv ∧
        packPlanFr [95, 244] (base + 3 * cnt) (base + 3 * (cnt + 1)) wm w') := by
  dsimp only [packPlanHPushCd, mSeqList]
  refine packPlan_cost (c1 := (66 * w + 210) + (200 * 3 + 120)) (by omega) ?_
  refine packPlan_seq (by omega) hwm
    (packPlan_aAddMulC hw hwm 95 243 244 3 (by decide) (by decide) hB hC (by decide) (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have hok : ∀ it ∈ ([.inl tag, .inr uS, .inr hS] : List (ℕ ⊕ ℕ)),
      Sum.elim (· < 2 ^ w) (fun r => 32 ≤ r ∧ r < 300 ∧ r ≠ dvTmp8) it := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact htw
    · exact hu
    · exact hh
  refine packPlan_seq (by omega) hw1
    (packPlan_writeItems hw dvTmp8 (by decide) _ hw1 hok v1 (by omega) (by simp; omega))
    fun w2 hw2 ⟨_, hg, f2⟩ => ?_
  have hC2 : w2 244 = cnt :=
    (packPlanFr_reg f2 (Or.inr (by omega)) (by decide) rfl).trans
      (packPlan_keep f1 (by decide) (by decide) hC)
  refine packPlan_mono le_rfl
    (packPlan_aAddC hw hw2 244 244 1 (by decide) hC2 (by omega)) fun w3 _ ⟨v3, f3⟩ => ?_
  have hgi : ∀ (k : ℕ) (hk : k < 3), w2 (base + 3 * cnt + k) =
      packPlanItemVal w1 (([.inl tag, .inr uS, .inr hS] : List (ℕ ⊕ ℕ))[k]'hk) :=
    fun k hk => hg ⟨k, hk⟩
  have hU1 : w1 uS = uv := packPlan_keep f1 hu.1 hu.2.2 hU
  have hH1 : w1 hS = hv := packPlan_keep f1 hh.1 hh.2.2 hH
  refine ⟨v3,
    packPlan_keepH f3 (by decide) (by omega) (hgi 0 (by decide)),
    packPlan_keepH f3 (by decide) (by omega) ((hgi 1 (by decide)).trans hU1),
    packPlan_keepH f3 (by decide) (by omega) ((hgi 2 (by decide)).trans hH1), ?_⟩
  exact packPlan_fr_cons_reg
    (packPlanFr_trans (packPlanFr_of_reg rfl f1)
      (packPlanFr_widen rfl le_rfl (by simp; omega) f2)) rfl f3

def packPlanHCdOutUBody (m : ℕ) : MemStmt :=
  .seq (hAssign dvTmp1 (eLoad (eAdd (eV packPlanRP2) (eV dvJ))))
    (hIfZero (eV dvTmp1)
      (hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m)) (packPlanHPushCd 0 dvJ dvQ))
      .nop)

def packPlanHCdInUBody : MemStmt :=
  .seq (hAssign dvTmp1 (eLoad (eAdd (eV packPlanRP2) (eV dvQ))))
    (hIfZero (eV dvTmp1)
      (mSeqList
        [ hAssign dvTmp2 (eXor (eV dvQ) (eV packPlanRP4)),
          hAssign dvTmp2 (eLoad (eAdd (eV packPlanRP3) (eV dvTmp2))),
          hIfZero (eV dvTmp2) .nop (packPlanHPushCd 1 dvQ dvJ) ])
      .nop)

def packPlanHCdInHBody (m : ℕ) : MemStmt :=
  mSeqList
    [ packPlanHSetEntry m dvTmp1 dvI dvJ,
      hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 5))),
      hAssign packPlanRP3 (eShl (eV dvTmp2) (eC (m + 2))),
      hAssign packPlanRP3 (eAdd (eV packPlanRDotTbl) (eV packPlanRP3)),
      hAssign packPlanRP4 (eAnd (eV dvTmp3) (eC (2 ^ (m + 2) - 1))),
      hForRange dvQ dvQBnd (eC 0) (eC (2 ^ (m + 2))) packPlanHCdInUBody ]

def packPlanHCdXBody (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eMul (eV dvI) (eC (lanePackQ (2 ^ m)))),
      hAssign packPlanRP0 (eAdd (eV packPlanRCdTbl) (eMul (eV dvTmp1) (eC 3))),
      hAssign packPlanRP1 (eC 0),
      hAssign packPlanRP2 (eShl (eV dvI) (eC (m + 2))),
      hAssign packPlanRP2 (eAdd (eV packPlanRDotTbl) (eV packPlanRP2)),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (m + 2))) (packPlanHCdOutUBody m),
      hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) (packPlanHCdInHBody m) ]

/-- Phase 1b: fills `cdTbl[0 .. 3 * nX * Q)`. -/
def packPlanHPhase1b (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (packPlanHCdXBody m)

def packPlanCdOutUCost (m w : ℕ) : ℕ := 2 ^ m * (66 * w + 1104) + 326
def packPlanCdInUCost (w : ℕ) : ℕ := 66 * w + 1450
def packPlanCdInHCost (m w : ℕ) : ℕ :=
  66 * w + 1216 + 2 ^ (m + 2) * (packPlanCdInUCost w + 174)
def packPlanCdXCost (m w : ℕ) : ℕ :=
  132 * w + 902 + 2 ^ (m + 2) * (packPlanCdOutUCost m w + 174) +
    2 ^ m * (packPlanCdInHCost m w + 174)
def packPlanPhase1bCost (nX m w : ℕ) : ℕ := nX * (packPlanCdXCost m w + 174) + 126

lemma packPlanHCdOutUBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHCdOutUBody m) := by
  obtain ⟨h16, h2m, _, _, _, _, _⟩ := packPlan_param_lt_J m
  exact packPlanWF_seq
    (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K)
      (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
        (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
        (packPlanHPushCd_wf (by omega) (Nat.zero_le K) (by decide) (by decide)))
      (packPlanWF_nop K))

lemma packPlanHCdInUBody_wf {K : ℕ} (h3 : 3 ≤ K) : packPlanWF K packPlanHCdInUBody :=
  packPlanWF_seq
    (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
    (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K)
      (packPlanWF_seq
        (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
        (packPlanWF_seq
          (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (by simp [HExpr.maxConst]))
          (packPlanWF_ifZero (by simp [HExpr.depth]) rfl (Nat.zero_le K) (packPlanWF_nop K)
            (packPlanHPushCd_wf h3 (by omega) (by decide) (by decide)))))
      (packPlanWF_nop K))

lemma packPlanHCdInHBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHCdInHBody m) := by
  obtain ⟨h16, _, h2m2, _, _, hsh, _⟩ := packPlan_param_lt_J m
  dsimp only [packPlanHCdInHBody, mSeqList]
  exact packPlanWF_seq
    (packPlanHSetEntry_wf (by omega) (by omega) (by decide) (by decide) (by decide))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
        (by simp [HExpr.maxConst]; omega))
    (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
      (packPlanHCdInUBody_wf (by omega))))))))

lemma packPlanHCdXBody_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHCdXBody m) := by
  obtain ⟨h16, h2m, h2m2, hQ, _, hsh, _⟩ := packPlan_param_lt_J m
  dsimp only [packPlanHCdXBody, mSeqList]
  exact packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl (Nat.zero_le K))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]; omega))
    (packPlanWF_seq (packPlanWF_assign (by decide) (by simp [HExpr.depth]) rfl
      (by simp [HExpr.maxConst]))
    (packPlanWF_seq (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
      (packPlanHCdOutUBody_wf hJ))
    (packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (by simp [HExpr.maxConst]; omega)
      (packPlanHCdInHBody_wf hJ)))))))

lemma packPlanHPhase1b_wf {K m : ℕ} (hJ : lanePackJ (2 ^ m) ≤ K) :
    packPlanWF K (packPlanHPhase1b m) := by
  have h16 := (packPlan_param_lt_J m).1
  exact packPlanWF_for (by omega) (by decide) (by decide) (by simp [HExpr.depth])
    (by simp [HExpr.depth]) rfl rfl (Nat.zero_le K) (Nat.zero_le K) (packPlanHCdXBody_wf hJ)

private lemma ppl_cdOutHLoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w) (m base uv : ℕ) (pref : List (ℕ × ℕ × ℕ))
    (hb300 : 300 ≤ base) (hend : base + 3 * (pref.length + 2 ^ m) < 2 ^ w)
    (hB : wm 243 = base) (hC : wm 244 = pref.length) (hJ : wm 80 = uv)
    (hT : PackPlanTriplesMem wm base pref) :
    packPlanRuns w R A u Dc
      (hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m)) (packPlanHPushCd 0 dvJ dvQ)) wm om
      (2 ^ m * (66 * w + 1104) + 126)
      (fun w' =>
        let ls := pref ++ (List.finRange (2 ^ m)).map fun h' => (0, uv, h'.val)
        w' 244 = ls.length ∧ PackPlanTriplesMem w' base ls ∧
        packPlanFr [82, 83, 95, 244] (base + 3 * pref.length)
          (base + 3 * (pref.length + 2 ^ m)) wm w') := by
  have hns := (packPlanHPushCd_wf (K := 3) (tag := 0) (uS := dvJ) (hS := dvQ)
    le_rfl (Nat.zero_le 3) (by decide) (by decide)).2.2
  refine packPlan_mono (c1 := 2 ^ m * ((66 * w + 930) + 174) + 126) (le_of_eq (by ring))
    (packPlan_for0C hw dvQ dvQBnd (by decide) (by decide) (by decide) (2 ^ m)
      (packPlanHPushCd 0 dvJ dvQ) (66 * w + 930) hns hwm (by omega)
      (fun k w' =>
        let ls := pref ++ ((List.finRange (2 ^ m)).take k).map fun h' => (0, uv, h'.val)
        w' 244 = ls.length ∧ PackPlanTriplesMem w' base ls ∧
        packPlanFr [82, 83, 95, 244] (base + 3 * pref.length)
          (base + 3 * (pref.length + k)) wm w')
      (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
        ⟨(heq 244 (by decide) (by decide) (by decide)).symm.trans h1,
         packPlanTriplesMem_frame h2 fun x hx _ =>
           (heq x (by omega) (packPlan_ne_reg (by omega) (by decide))
             (packPlan_ne_reg (by omega) (by decide))).symm,
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨by simpa using hC, by simpa using hT, by simpa using packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hq hqb ⟨hc1, ht1, hfr⟩ => ?_))
    (fun w' _ ⟨h1, h2, h3⟩ => by
      have ht : (List.finRange (2 ^ m)).take (2 ^ m) = List.finRange (2 ^ m) :=
        List.take_of_length_le (by simp)
      rw [ht] at h1 h2
      exact ⟨h1, h2, h3⟩)
  set ls := pref ++ ((List.finRange (2 ^ m)).take k).map fun h' => (0, uv, h'.val)
  have hlen : ls.length = pref.length + k := by
    simp [ls, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hB1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hB
  have hJ1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hJ
  refine packPlan_mono le_rfl
    (ppl_pushCd hw hw1 0 80 82 (by decide) (by decide) (Nat.two_pow_pos w) hb300
      (by omega) hB1 hc1 hJ1 hq)
    fun w2 _ ⟨hc2, s0, s1, s2, f2⟩ => ?_
  have hstep : pref ++ ((List.finRange (2 ^ m)).take (k + 1)).map (fun h' => (0, uv, h'.val)) =
      ls ++ [(0, uv, k)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk),
      List.getElem_finRange, Option.toList_some, List.map_append, List.append_assoc]
    rfl
  refine ⟨(packPlanFr_reg f2 (Or.inr (by omega)) (by decide) rfl).trans hq,
    (packPlanFr_reg f2 (Or.inr (by omega)) (by decide) rfl).trans hqb, ?_, ?_, ?_⟩
  · rw [hstep, List.length_append, List.length_singleton]; exact hc2
  · rw [hstep]
    exact packPlanTriplesMem_snoc
      (packPlanTriplesMem_frame ht1 fun x hx1 hx2 =>
        packPlanFr_heap f2 rfl (by omega) (Or.inl hx2)) s0 s1 s2
  · exact packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
      (packPlanFr_widen rfl (by omega) (by omega) f2)

private lemma ppl_cdOutPref_succ {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    {k : ℕ} (hk : k < 2 ^ (P.m + 2)) :
    packPlanCdOutPref P x (k + 1) = packPlanCdOutPref P x k ++
      (if LanePackSetup.dot (P.col x) (natToVec (P.m + 2) k) = 0 then
        (List.finRange G.d).map fun h' => (0, k, h'.val) else []) := by
  unfold packPlanCdOutPref
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk),
    List.getElem_finRange, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
  rfl

private lemma ppl_cdInUPref_succ {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (h' : Fin G.d) {k : ℕ} (hk : k < 2 ^ (P.m + 2)) :
    packPlanCdInUPref P x h' (k + 1) = packPlanCdInUPref P x h' k ++
      (if LanePackSetup.dot (P.col x) (natToVec (P.m + 2) k) = 0 ∧
          LanePackSetup.dot (P.col (G.inBase x h').1)
            (natToVec (P.m + 2) k + (P.displParts (G.inBase x h')).1) = 1 then
        [(1, k, h'.val)] else []) := by
  unfold packPlanCdInUPref
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk),
    List.getElem_finRange, Option.toList_some, List.filterMap_append]
  congr 1
  by_cases hc : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) k) = 0 ∧
      LanePackSetup.dot (P.col (G.inBase x h').1)
        (natToVec (P.m + 2) k + (P.displParts (G.inBase x h')).1) = 1 <;>
    simp [hc]

private lemma ppl_cdOutLoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (ix : Fin cf.nX) {dotP base : ℕ}
    (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hdot300 : 300 ≤ dotP) (hdotEnd : dotP + cf.nX * 2 ^ (m + 2) ≤ base)
    (hend : base + 3 * lanePackQ (2 ^ m) < 2 ^ w)
    (hB : wm 243 = base) (hC : wm 244 = 0) (hDX : wm 245 = dotP + ix.val * 2 ^ (m + 2))
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX)) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let outL := packPlanCdOutPref P (cf.eX ix) (2 ^ (m + 2))
    packPlanRuns w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (m + 2))) (packPlanHCdOutUBody m)) wm om
      (2 ^ (m + 2) * (packPlanCdOutUCost m w + 174) + 126)
      (fun w' => w' 244 = outL.length ∧ PackPlanTriplesMem w' base outL ∧
        packPlanFr [80, 81, 82, 83, 88, 95, 244] base (base + 3 * outL.length) wm w') := by
  intro P outL
  have hns := (packPlanHCdOutUBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  have hb300 : 300 ≤ base := by omega
  have hout_le_Q : outL.length ≤ lanePackQ (2 ^ m) := by
    have := congrArg List.length (packPlan_cdList_map P (cf.eX ix))
    simp only [List.length_map, List.length_append, canonCDList_length] at this
    change (packPlanCdOutPref P (cf.eX ix) (2 ^ (P.m + 2))).length ≤ lanePackQ (2 ^ P.m)
    omega
  refine packPlan_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ (m + 2))
    (packPlanHCdOutUBody m) (packPlanCdOutUCost m w) hns hwm h2m2w
    (fun k w' =>
      let ls := packPlanCdOutPref P (cf.eX ix) k
      w' 244 = ls.length ∧ PackPlanTriplesMem w' base ls ∧
      packPlanFr [80, 81, 82, 83, 88, 95, 244] base (base + 3 * ls.length) wm w')
    (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
      ⟨(heq 244 (by decide) (by decide) (by decide)).symm.trans h1,
       packPlanTriplesMem_frame h2 fun x hx _ =>
         (heq x (by omega) (packPlan_ne_reg (by omega) (by decide))
           (packPlan_ne_reg (by omega) (by decide))).symm,
       packPlan_fr_idx_bnd rfl rfl heq h3⟩)
    ⟨hC, fun _ h => absurd h (Nat.not_lt_zero _), by simpa using packPlanFr_refl _ _ _ _⟩
    (fun k w1 om1 hk hw1 hj hjb ⟨hc1, ht1, hfr⟩ => ?_)
  have hDX1 := (packPlanFr_reg hfr (Or.inr hb300) (by decide) rfl).trans hDX
  have hB1 := (packPlanFr_reg hfr (Or.inr hb300) (by decide) rfl).trans hB
  have hidx_lt : ix.val * 2 ^ (m + 2) + k < cf.nX * 2 ^ (m + 2) :=
    packPlan_mulAdd_lt ix.isLt hk
  have hdm : w1 (dotP + ix.val * 2 ^ (m + 2) + k) =
      if LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) k) = 1 then 1 else 0 := by
    rw [Nat.add_assoc]
    exact (packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))).trans (hDot ix k hk)
  have hstep := ppl_cdOutPref_succ P (cf.eX ix) hk
  have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  dsimp only [packPlanHCdOutUBody, packPlanCdOutUCost]
  refine packPlan_cost (c1 := 150 + (50 + (2 ^ m * (66 * w + 1104) + 126)))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aLoadAddV hw hw1 88 245 80 (by decide) (by decide) hDX1 hj
      (by omega) (by omega) hdm) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_ifV hw hw2 (by decide) v2 (fun h0 w3 hw3 g3 => ?_) (fun hn0 w3 hw3 g3 => ?_)
  · have hd0 : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) k) = 0 := by
      rcases hz01 (LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) k)) with h | h
      · exact h
      · rw [if_pos h] at h0; omega
    have hmap_eq : (List.finRange (2 ^ m)).map (fun h' => (0, k, h'.val)) =
        (List.finRange cf.G.d).map (fun h' => (0, k, h'.val)) := by
      apply List.ext_getElem (by simp [hd])
      intro i _ _; simp [List.getElem_finRange]
    have hstep' : packPlanCdOutPref P (cf.eX ix) (k + 1) =
        packPlanCdOutPref P (cf.eX ix) k ++
          (List.finRange (2 ^ m)).map fun h' => (0, k, h'.val) := by
      rw [hstep, if_pos hd0, hmap_eq]
    have hle_out : (packPlanCdOutPref P (cf.eX ix) k).length + 2 ^ m ≤ outL.length := by
      have h1 := packPlan_cdOutPref_len_le P (cf.eX ix) (k + 1)
      rw [hstep', List.length_append, List.length_map, List.length_finRange] at h1
      exact h1
    have s13 : packPlanFr [88] 0 0 w1 w3 :=
      packPlanFr_trans (packPlanFr_of_reg rfl f2) (packPlanFr_of_ge32 g3)
    have ht3 : PackPlanTriplesMem w3 base (packPlanCdOutPref P (cf.eX ix) k) :=
      packPlanTriplesMem_frame ht1 fun x hx _ =>
        packPlanFr_heap s13 rfl (by omega) (Or.inr (Nat.zero_le _))
    refine packPlan_mono le_rfl
      (ppl_cdOutHLoop hw hw3 m base k (packPlanCdOutPref P (cf.eX ix) k) hb300 (by omega)
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hB1)
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hc1)
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hj) ht3)
      fun w4 _ ⟨hc4, ht4, f4⟩ => ?_
    have hlen_eq : (packPlanCdOutPref P (cf.eX ix) (k + 1)).length =
        (packPlanCdOutPref P (cf.eX ix) k).length + 2 ^ m := by
      rw [hstep', List.length_append, List.length_map, List.length_finRange]
    refine ⟨(packPlanFr_reg f4 (Or.inr (by omega)) (by decide) rfl).trans
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hj),
      (packPlanFr_reg f4 (Or.inr (by omega)) (by decide) rfl).trans
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hjb),
      by rwa [hstep'], by rwa [hstep'], ?_⟩
    rw [hlen_eq]
    exact packPlanFr_trans
      (packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
        (packPlanFr_widen_empty rfl s13))
      (packPlanFr_widen rfl (by omega) le_rfl f4)
  · have hnd0 : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) k) ≠ 0 := by
      intro h0'; rw [if_neg (by rw [h0']; decide)] at hn0; exact hn0 rfl
    have hstep' : packPlanCdOutPref P (cf.eX ix) (k + 1) = packPlanCdOutPref P (cf.eX ix) k := by
      rw [hstep, if_neg hnd0, List.append_nil]
    have s13 : packPlanFr [88] 0 0 w1 w3 :=
      packPlanFr_trans (packPlanFr_of_reg rfl f2) (packPlanFr_of_ge32 g3)
    refine packPlan_cost (Nat.zero_le _) (packPlan_nop hw3 ?_)
    refine ⟨(packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hj,
      (packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hjb,
      by rw [hstep']; exact (packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hc1,
      by rw [hstep']
         exact packPlanTriplesMem_frame ht1 fun x hx _ =>
           packPlanFr_heap s13 rfl (by omega) (Or.inr (Nat.zero_le _)),
      by rw [hstep']
         exact packPlanFr_trans hfr (packPlanFr_widen_empty rfl s13)⟩

private lemma ppl_cdInULoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (ix : Fin cf.nX) (h' : Fin cf.G.d) {dotP base : ℕ} (pref : List (ℕ × ℕ × ℕ))
    (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hdot300 : 300 ≤ dotP) (hdotEnd : dotP + cf.nX * 2 ^ (m + 2) ≤ base)
    (hend : base + 3 * lanePackQ (2 ^ m) < 2 ^ w)
    (hlen_le : pref.length +
      (packPlanCdInUPref (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix) h' (2 ^ (m + 2))).length ≤
      lanePackQ (2 ^ m))
    (hB : wm 243 = base) (hC : wm 244 = pref.length)
    (hDX : wm 245 = dotP + ix.val * 2 ^ (m + 2))
    (hDI : wm 246 = dotP + (cf.eX.symm (cf.G.inBase (cf.eX ix) h').1).val * 2 ^ (m + 2))
    (hDU : wm 247 = vecToNat (cf.G.displ (cf.G.inBase (cf.eX ix) h')) &&& (2 ^ (m + 2) - 1))
    (hJ : wm 80 = h'.val)
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX))
    (hT : PackPlanTriplesMem wm base pref) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let inU := packPlanCdInUPref P (cf.eX ix) h' (2 ^ (m + 2))
    packPlanRuns w R A u Dc
      (hForRange dvQ dvQBnd (eC 0) (eC (2 ^ (m + 2))) packPlanHCdInUBody) wm om
      (2 ^ (m + 2) * (packPlanCdInUCost w + 174) + 126)
      (fun w' => w' 244 = (pref ++ inU).length ∧ PackPlanTriplesMem w' base (pref ++ inU) ∧
        packPlanFr [82, 83, 88, 89, 95, 244] (base + 3 * pref.length)
          (base + 3 * (pref ++ inU).length) wm w') := by
  intro P inU
  have hns := (packPlanHCdInUBody_wf (K := 3) le_rfl).2.2
  have hb300 : 300 ≤ base := by omega
  have h1w : 1 < 2 ^ w := lt_of_lt_of_le (by decide) (packPlan_512 hw)
  set inX := cf.eX.symm (cf.G.inBase (cf.eX ix) h').1
  set dispU := vecToNat (cf.G.displ (cf.G.inBase (cf.eX ix) h')) &&& (2 ^ (m + 2) - 1)
  have hdispU_eq : dispU = vecToNat (P.displParts (cf.G.inBase (cf.eX ix) h')).1 :=
    (packPlan_laneEquiv_u P _).symm
  have hdispU_lt : dispU < 2 ^ (m + 2) := by
    rw [hdispU_eq]; exact vecToNat_lt _
  have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine packPlan_for0C hw dvQ dvQBnd (by decide) (by decide) (by decide) (2 ^ (m + 2))
    packPlanHCdInUBody (packPlanCdInUCost w) hns hwm h2m2w
    (fun k w' =>
      let ls := pref ++ packPlanCdInUPref P (cf.eX ix) h' k
      w' 244 = ls.length ∧ PackPlanTriplesMem w' base ls ∧
      packPlanFr [82, 83, 88, 89, 95, 244] (base + 3 * pref.length)
        (base + 3 * ls.length) wm w')
    (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
      ⟨(heq 244 (by decide) (by decide) (by decide)).symm.trans h1,
       packPlanTriplesMem_frame h2 fun x hx _ =>
         (heq x (by omega) (packPlan_ne_reg (by omega) (by decide))
           (packPlan_ne_reg (by omega) (by decide))).symm,
       packPlan_fr_idx_bnd rfl rfl heq h3⟩)
    ⟨by simpa [packPlanCdInUPref] using hC, by simpa [packPlanCdInUPref] using hT,
     by simpa [packPlanCdInUPref] using packPlanFr_refl _ _ _ _⟩
    (fun k w1 om1 hk hw1 hq hqb ⟨hc1, ht1, hfr⟩ => ?_)
  have hDX1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hDX
  have hDI1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hDI
  have hDU1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hDU
  have hB1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hB
  have hJ1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hJ
  have hixk : ix.val * 2 ^ (m + 2) + k < cf.nX * 2 ^ (m + 2) := packPlan_mulAdd_lt ix.isLt hk
  let uk : Fin (P.m + 2) → ZMod 2 := natToVec (P.m + 2) k
  let du : Fin (P.m + 2) → ZMod 2 := (P.displParts (cf.G.inBase (cf.eX ix) h')).1
  have hdmX : w1 (dotP + ix.val * 2 ^ (m + 2) + k) =
      if LanePackSetup.dot (P.col (cf.eX ix)) uk = 1 then 1 else 0 := by
    rw [Nat.add_assoc]
    exact (packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))).trans (hDot ix k hk)
  have hstep : packPlanCdInUPref P (cf.eX ix) h' (k + 1) =
      packPlanCdInUPref P (cf.eX ix) h' k ++
        (if LanePackSetup.dot (P.col (cf.eX ix)) uk = 0 ∧
            LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1) (uk + du) = 1 then
          [(1, k, h'.val)] else []) := ppl_cdInUPref_succ P (cf.eX ix) h' hk
  have hskip : ∀ (w' : ℕ → ℕ), packPlanFr [88, 89] 0 0 w1 w' →
      ¬ (LanePackSetup.dot (P.col (cf.eX ix)) uk = 0 ∧
        LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1) (uk + du) = 1) →
      w' dvQ = k ∧ w' dvQBnd = 2 ^ (m + 2) ∧
        w' 244 = (pref ++ packPlanCdInUPref P (cf.eX ix) h' (k + 1)).length ∧
        PackPlanTriplesMem w' base (pref ++ packPlanCdInUPref P (cf.eX ix) h' (k + 1)) ∧
        packPlanFr [82, 83, 88, 89, 95, 244] (base + 3 * pref.length)
          (base + 3 * (pref ++ packPlanCdInUPref P (cf.eX ix) h' (k + 1)).length) wm w' := by
    intro w' sf hnc
    rw [hstep, if_neg hnc, List.append_nil]
    exact ⟨(packPlanFr_reg sf (Or.inl rfl) (by decide) rfl).trans hq,
      (packPlanFr_reg sf (Or.inl rfl) (by decide) rfl).trans hqb,
      (packPlanFr_reg sf (Or.inl rfl) (by decide) rfl).trans hc1,
      packPlanTriplesMem_frame ht1 fun x hx _ =>
        packPlanFr_heap sf rfl (by omega) (Or.inr (Nat.zero_le _)),
      packPlanFr_trans hfr (packPlanFr_widen_empty rfl sf)⟩
  dsimp only [packPlanHCdInUBody, mSeqList, packPlanCdInUCost]
  refine packPlan_cost (c1 := 150 + (50 + (120 + (150 + (50 + (66 * w + 930))))))
    (le_of_eq (by ring)) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aLoadAddV hw hw1 88 245 82 (by decide) (by decide) hDX1 hq
      (by omega) (by omega) hdmX) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_ifV hw hw2 (by decide) v2 (fun h0 w3 hw3 g3 => ?_) (fun hn0 w3 hw3 g3 => ?_)
  · have hd0 : LanePackSetup.dot (P.col (cf.eX ix)) uk = 0 := by
      rcases hz01 (LanePackSetup.dot (P.col (cf.eX ix)) uk) with h | h
      · exact h
      · rw [if_pos h] at h0; omega
    have s13 : packPlanFr [88, 89] 0 0 w1 w3 :=
      packPlanFr_trans (packPlanFr_of_reg rfl f2) (packPlanFr_of_ge32 g3)
    have hxor_lt : k ^^^ dispU < 2 ^ (m + 2) := Nat.xor_lt_two_pow hk hdispU_lt
    have hink : inX.val * 2 ^ (m + 2) + (k ^^^ dispU) < cf.nX * 2 ^ (m + 2) :=
      packPlan_mulAdd_lt inX.isLt hxor_lt
    have hvec : natToVec (P.m + 2) (k ^^^ dispU) = uk + du := by
      have ha := finVecEquiv_add uk du
      change vecToNat (uk + du) = vecToNat uk ^^^ vecToNat du at ha
      have hdu : dispU = vecToNat du := hdispU_eq
      rw [show vecToNat uk = k from vecToNat_natToVec_of_lt (show k < 2 ^ (P.m + 2) from hk),
        ← hdu] at ha
      rw [← ha, natToVec_vecToNat]
    refine packPlan_seq (by omega) hw3
      (packPlan_aXorV hw hw3 89 82 247 (by decide) (by decide)
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hq)
        ((packPlanFr_reg s13 (Or.inl rfl) (by decide) rfl).trans hDU1)) fun w4 hw4 ⟨v4, f4⟩ => ?_
    have s14 := packPlan_fr_cons_reg s13 rfl f4
    have hdmI : w4 (dotP + inX.val * 2 ^ (m + 2) + (k ^^^ dispU)) =
        if LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1) (uk + du) = 1
        then 1 else 0 := by
      rw [Nat.add_assoc]
      have h0d : wm (dotP + (inX.val * 2 ^ (m + 2) + (k ^^^ dispU))) =
          if LanePackSetup.dot (P.col (cf.eX inX)) (natToVec (P.m + 2) (k ^^^ dispU)) = 1
          then 1 else 0 := hDot inX (k ^^^ dispU) hxor_lt
      have h1 := (packPlanFr_heap s14 rfl (by omega) (Or.inr (Nat.zero_le _))).trans
        ((packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))).trans h0d)
      simpa only [inX, cf.eX.apply_symm_apply, hvec] using h1
    refine packPlan_seq (by omega) hw4
      (packPlan_aLoadAddV hw hw4 89 246 89 (by decide) (by decide)
        ((packPlanFr_reg s14 (Or.inl rfl) (by decide) rfl).trans hDI1) v4
        (by omega) (by omega) hdmI) fun w5 hw5 ⟨v5, f5⟩ => ?_
    have s15 := packPlan_fr_cons_reg s14 rfl f5
    refine packPlan_ifV hw hw5 (by decide) v5 (fun hi0 w6 hw6 g6 => ?_) (fun hin0 w6 hw6 g6 => ?_)
    · have hnd1 : LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1) (uk + du) ≠ 1 :=
        fun h1 => by rw [if_pos h1] at hi0; omega
      exact packPlan_cost (Nat.zero_le _)
        (packPlan_nop hw6 (hskip w6 (packPlanFr_trans s15 (packPlanFr_of_ge32 g6))
          (fun hc => hnd1 hc.2)))
    · have hd1 : LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1) (uk + du) = 1 := by
        by_contra hne; rw [if_neg hne] at hin0; exact hin0 rfl
      have hstep' : packPlanCdInUPref P (cf.eX ix) h' (k + 1) =
          packPlanCdInUPref P (cf.eX ix) h' k ++ [(1, k, h'.val)] := by
        rw [hstep, if_pos ⟨hd0, hd1⟩]
      have hle_inU : (packPlanCdInUPref P (cf.eX ix) h' (k + 1)).length ≤ inU.length := by
        dsimp only [inU, packPlanCdInUPref]
        have hsp : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (m + 2)) =
            (List.finRange (2 ^ (P.m + 2))).take (k + 1) ++
              (List.finRange (2 ^ (P.m + 2))).drop (k + 1) := by
          rw [List.take_of_length_le (by rw [List.length_finRange]; exact le_rfl),
            List.take_append_drop]
        conv_rhs => rw [hsp, List.filterMap_append, List.length_append]
        exact Nat.le_add_right _ _
      have hls_lt : (pref ++ packPlanCdInUPref P (cf.eX ix) h' k).length + 1 ≤
          lanePackQ (2 ^ m) := by
        rw [hstep', List.length_append, List.length_singleton] at hle_inU
        have hlen_le' : pref.length + inU.length ≤ lanePackQ (2 ^ m) := hlen_le
        rw [List.length_append]; omega
      have s16 := packPlanFr_trans s15 (packPlanFr_of_ge32 g6)
      refine packPlan_mono le_rfl
        (ppl_pushCd hw hw6 1 82 80 (by decide) (by decide) h1w hb300 (by omega)
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hB1)
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hc1)
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hq)
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hJ1))
        fun w7 _ ⟨hc7, t0, t1, t2, f7⟩ => ?_
      have hls_eq : pref ++ packPlanCdInUPref P (cf.eX ix) h' (k + 1) =
          (pref ++ packPlanCdInUPref P (cf.eX ix) h' k) ++ [(1, k, h'.val)] := by
        rw [hstep', List.append_assoc]
      have hplen : pref.length ≤ (pref ++ packPlanCdInUPref P (cf.eX ix) h' k).length := by
        rw [List.length_append]; exact Nat.le_add_right _ _
      refine ⟨(packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hq),
        (packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans
          ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hqb),
        by rw [hls_eq, List.length_append, List.length_singleton]; exact hc7,
        by rw [hls_eq]
           exact packPlanTriplesMem_snoc
             (packPlanTriplesMem_frame ht1 fun x hx1 hx2 =>
               (packPlanFr_heap f7 rfl (by omega) (Or.inl hx2)).trans
                 (packPlanFr_heap s16 rfl (by omega) (Or.inr (Nat.zero_le _)))) t0 t1 t2,
        by rw [hls_eq, List.length_append, List.length_singleton]
           exact packPlanFr_trans
             (packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
               (packPlanFr_widen_empty rfl s16))
             (packPlanFr_widen rfl (by omega) le_rfl f7)⟩
  · have hnd0 : LanePackSetup.dot (P.col (cf.eX ix)) uk ≠ 0 := fun h0' => by
      rw [if_neg (by rw [h0']; decide)] at hn0; exact hn0 rfl
    exact packPlan_cost (Nat.zero_le _)
      (packPlan_nop hw3 (hskip w3
        (packPlanFr_trans (packPlanFr_of_reg rfl f2) (packPlanFr_of_ge32 g3))
        (fun hc => hnd0 hc.1)))

private lemma ppl_cdInLoop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    (ix : Fin cf.nX) {graphP dotP base : ℕ}
    (hmw : m < w) (hm2w : m + 2 < w) (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hg300 : 300 ≤ graphP) (hgEnd : graphP + 6 * (cf.nX * 2 ^ m) ≤ dotP)
    (hdotEnd : dotP + cf.nX * 2 ^ (m + 2) ≤ base)
    (hend : base + 3 * lanePackQ (2 ^ m) < 2 ^ w)
    (hGr : wm dvCurGraph = graphP) (hDotR : wm packPlanRDotTbl = dotP)
    (hI : wm 78 = ix.val) (hB : wm 243 = base)
    (hDX : wm 245 = dotP + ix.val * 2 ^ (m + 2))
    (hC : wm 244 = (packPlanCdOutPref (canonPackSetup cf.G hd hL cf.eX)
      (cf.eX ix) (2 ^ (m + 2))).length)
    (hGT : PackGraphTblMem wm graphP cf)
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX))
    (hT : PackPlanTriplesMem wm base
      (packPlanCdOutPref (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix) (2 ^ (m + 2)))) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let outL := packPlanCdOutPref P (cf.eX ix) (2 ^ (m + 2))
    let full := outL ++ packPlanCdInPref P (cf.eX ix) cf.G.d
    packPlanRuns w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m)) (packPlanHCdInHBody m)) wm om
      (2 ^ m * (packPlanCdInHCost m w + 174) + 126)
      (fun w' => PackPlanTriplesMem w' base full ∧
        packPlanFr [80, 81, 82, 83, 88, 89, 90, 95, 244, 246, 247]
          (base + 3 * outL.length) (base + 3 * full.length) wm w') := by
  intro P outL full
  have hns := (packPlanHCdInHBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  have hdot300 : 300 ≤ dotP := by omega
  have hb300 : 300 ≤ base := by omega
  have h2mw : 2 ^ m < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : m ≤ m + 2)) h2m2w
  refine packPlan_mono le_rfl
    (packPlan_for0C hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m)
      (packPlanHCdInHBody m) (packPlanCdInHCost m w) hns hwm h2mw
      (fun k w' =>
        let ls := outL ++ packPlanCdInPref P (cf.eX ix) k
        w' 244 = ls.length ∧ PackPlanTriplesMem w' base ls ∧
        packPlanFr [80, 81, 82, 83, 88, 89, 90, 95, 244, 246, 247]
          (base + 3 * outL.length) (base + 3 * ls.length) wm w')
      (fun k w1 w2 heq ⟨h1, h2, h3⟩ =>
        ⟨(heq 244 (by decide) (by decide) (by decide)).symm.trans h1,
         packPlanTriplesMem_frame h2 fun x hx _ =>
           (heq x (by omega) (packPlan_ne_reg (by omega) (by decide))
             (packPlan_ne_reg (by omega) (by decide))).symm,
         packPlan_fr_idx_bnd rfl rfl heq h3⟩)
      ⟨by simpa [packPlanCdInPref] using hC, by simpa [packPlanCdInPref] using hT,
       by simpa [packPlanCdInPref] using packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hj hjb ⟨hc1, ht1, hfr⟩ => ?_))
    (fun _ _ ⟨_, h2, h3⟩ => by rw [← hd] at h2 h3; exact ⟨h2, h3⟩)
  let hFin : Fin cf.G.d := ⟨k, hk.trans_eq hd.symm⟩
  obtain ⟨_, _, _, hg3, _, hg5⟩ := hGT ix hFin
  have hent_lt : ix.val * 2 ^ m + k < cf.nX * 2 ^ m := packPlan_mulAdd_lt ix.isLt hk
  set ent := graphP + 6 * (ix.val * 2 ^ m + k)
  have hent_eq : graphP + 6 * (ix.val * cf.G.d + hFin.val) = ent := by
    dsimp only [ent, hFin]; rw [hd]
  rw [hent_eq] at hg3 hg5
  have hGr1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hGr
  have hI1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hI
  have hDotR1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hDotR
  have hB1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hB
  have hDX1 := (packPlanFr_reg hfr (Or.inr (by omega)) (by decide) rfl).trans hDX
  have hinX_lt : (cf.eX.symm (cf.G.inBase (cf.eX ix) hFin).1).val * 2 ^ (m + 2) ≤
      cf.nX * 2 ^ (m + 2) := Nat.mul_le_mul_right _ (Nat.le_of_lt (Fin.isLt _))
  dsimp only [packPlanHCdInHBody, mSeqList, packPlanCdInHCost]
  refine packPlan_cost
    (c1 := (66 * w + 450) + (140 + (140 + (120 + (120 + (120 +
      (2 ^ (m + 2) * (packPlanCdInUCost w + 174) + 126))))))) (by omega) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_setEntry hw hw1 m 88 78 80 (by decide) (by decide) (by decide)
      (by decide) (by decide) hmw ix.isLt hk (by omega) hGr1 hI1 hj)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have hm3 : w2 (ent + 3) = (cf.eX.symm (cf.G.inBase (cf.eX ix) hFin).1).val :=
    packPlan_keepH f2 (by decide) (by omega)
      ((packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))).trans hg3)
  refine packPlan_seq (by omega) hw2
    (packPlan_aLoadAddC hw hw2 89 88 3 (by decide) v2 (by omega) (by omega) hm3)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have hm5 : w3 (ent + 5) = vecToNat (cf.G.displ (cf.G.inBase (cf.eX ix) hFin)) :=
    packPlan_keepH f3 (by decide) (by omega)
      (packPlan_keepH f2 (by decide) (by omega)
        ((packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))).trans hg5))
  refine packPlan_seq (by omega) hw3
    (packPlan_aLoadAddC hw hw3 90 88 5 (by decide)
      (packPlan_keep f3 (by decide) (by decide) v2) (by omega) (by omega) hm5)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPlan_seq (by omega) hw4
    (packPlan_aShlC hw hw4 246 89 (m + 2) (by decide)
      (packPlan_keep f4 (by decide) (by decide) v3) hm2w (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s15 : packPlanFr [88, 89, 90, 246, 247] 0 0 w1 w5 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlan_fr_cons_reg
      (packPlanFr_of_reg rfl f2) rfl f3) rfl f4) rfl f5
  refine packPlan_seq (by omega) hw5
    (packPlan_aAddV hw hw5 246 packPlanRDotTbl 246 (by decide) (by decide)
      ((packPlanFr_reg s15 (Or.inl rfl) (by decide) rfl).trans hDotR1) v5 (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have v4_6 := packPlan_keep f6 (by decide) (by decide)
    (packPlan_keep f5 (by decide) (by decide) v4)
  refine packPlan_seq (by omega) hw6
    (packPlan_aAndC hw hw6 247 90 (2 ^ (m + 2) - 1) (by decide) v4_6 (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have s17 := packPlan_fr_cons_reg (packPlan_fr_cons_reg s15 rfl f6) rfl f7
  have hDot7 : PackPlanDotMem w7 dotP cf P :=
    packPlanDotMem_frame hDot fun x hx1 hx2 =>
      (packPlanFr_heap s17 rfl (by omega) (Or.inr (Nat.zero_le _))).trans
        (packPlanFr_heap hfr rfl (by omega)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans hdotEnd (Nat.le_add_right _ _)))))
  have ht7 := packPlanTriplesMem_frame ht1 fun x hx _ =>
    packPlanFr_heap s17 rfl (by omega) (Or.inr (Nat.zero_le _))
  have hlen_le : (outL ++ packPlanCdInPref P (cf.eX ix) k).length +
      (packPlanCdInUPref P (cf.eX ix) hFin (2 ^ (m + 2))).length ≤ lanePackQ (2 ^ m) := by
    rw [List.length_append]
    exact packPlan_cdInPref_len_le P (cf.eX ix) k hFin.isLt (2 ^ (m + 2))
  refine packPlan_mono le_rfl
    (ppl_cdInULoop hw hw7 cf hd hL ix hFin (outL ++ packPlanCdInPref P (cf.eX ix) k)
      h2m2w hdot300 hdotEnd hend hlen_le
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hB1)
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hc1)
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hDX1)
      (packPlan_keep f7 (by decide) (by decide) v6) v7
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hj) hDot7 ht7)
    fun w8 _ ⟨hc8, ht8, f8⟩ => ?_
  have hstep : outL ++ packPlanCdInPref P (cf.eX ix) (k + 1) =
      (outL ++ packPlanCdInPref P (cf.eX ix) k) ++
        packPlanCdInUPref P (cf.eX ix) hFin (2 ^ (m + 2)) := by
    rw [List.append_assoc]; congr 1
    unfold packPlanCdInPref
    rw [List.take_add_one,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hFin.isLt),
      List.getElem_finRange, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
    rfl
  have hl1 : outL.length ≤ (outL ++ packPlanCdInPref P (cf.eX ix) k).length := by
    rw [List.length_append]; exact Nat.le_add_right _ _
  have hl2 : (outL ++ packPlanCdInPref P (cf.eX ix) k).length ≤
      ((outL ++ packPlanCdInPref P (cf.eX ix) k) ++
        packPlanCdInUPref P (cf.eX ix) hFin (2 ^ (m + 2))).length := by
    simp only [List.length_append]; omega
  refine ⟨(packPlanFr_reg f8 (Or.inr (by omega)) (by decide) rfl).trans
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hj),
    (packPlanFr_reg f8 (Or.inr (by omega)) (by decide) rfl).trans
      ((packPlanFr_reg s17 (Or.inl rfl) (by decide) rfl).trans hjb),
    by rwa [hstep], by rwa [hstep],
    by rw [hstep]
       exact packPlanFr_trans
         (packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
           (packPlanFr_widen_empty rfl s17))
         (packPlanFr_widen rfl (by omega) le_rfl f8)⟩

/-- Correctness of Phase 1b (`cdTbl`). -/
lemma packPlan_phase1b {w R A u : ℕ} {Dc : ℕ → ℕ} {wm om : ℕ → ℕ}
    (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (cf : CanonCfg) {m Lp : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + Lp)
    {graphP dotP cdP : ℕ}
    (hmw : m < w) (hm2w : m + 2 < w) (h2m2w : 2 ^ (m + 2) < 2 ^ w)
    (hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1))
    (hg300 : 300 ≤ graphP) (hgEnd : graphP + 6 * (cf.nX * 2 ^ m) ≤ dotP)
    (hdotEnd : dotP + cf.nX * 2 ^ (m + 2) ≤ cdP)
    (hcdw : cdP + 3 * (cf.nX * lanePackQ (2 ^ m)) < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hGr : wm dvCurGraph = graphP)
    (hDotR : wm packPlanRDotTbl = dotP) (hCdR : wm packPlanRCdTbl = cdP)
    (hGT : PackGraphTblMem wm graphP cf)
    (hDot : PackPlanDotMem wm dotP cf (canonPackSetup cf.G hd hL cf.eX)) :
    packPlanRuns w R A u Dc (packPlanHPhase1b m) wm om (packPlanPhase1bCost cf.nX m w)
      (fun w' => PackPlanCdMem w' cdP cf (canonPackSetup cf.G hd hL cf.eX) ∧
        packPlanFr packPlanWorkClobs cdP (cdP + 3 * (cf.nX * lanePackQ (2 ^ m))) wm w') := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let Q := lanePackQ (2 ^ m)
  have hns := (packPlanHCdXBody_wf (K := lanePackJ (2 ^ m)) le_rfl).2.2
  have hcd300 : 300 ≤ cdP := by omega
  have hdot300 : 300 ≤ dotP := by omega
  refine packPlan_mono le_rfl
    (packPlan_for0V hw dvI dvIBnd dvCurNX (by decide) (by decide) (by decide)
      (by decide) (by decide) cf.nX (packPlanHCdXBody m) (packPlanCdXCost m w) hns hwm hNX
      (fun k w' =>
        (∀ ix : Fin cf.nX, ix.val < k →
          PackPlanTriplesMem w' (cdP + 3 * (ix.val * Q))
            ((canonCDList P (cf.eX ix)).map (packPlanCdTriple P))) ∧
        packPlanFr packPlanWorkClobs cdP (cdP + 3 * (k * Q)) wm w')
      (fun k w1 w2 heq ⟨h1, h2⟩ =>
        ⟨fun ix hix => packPlanTriplesMem_frame (h1 ix hix) fun x hx _ =>
            (heq x (by omega) (packPlan_ne_reg (by omega) (by decide))
              (packPlan_ne_reg (by omega) (by decide))).symm,
         packPlan_fr_idx_bnd rfl rfl heq h2⟩)
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simpa using packPlanFr_refl _ _ _ _⟩
      (fun k w1 om1 hk hw1 hi hib ⟨hprev, hfr⟩ => ?_))
    (fun w' _ ⟨h1, h2⟩ => ⟨fun ix q => by
      have hq : q.val < ((canonCDList P (cf.eX ix)).map (packPlanCdTriple P)).length := by
        rw [List.length_map, canonCDList_length]; exact q.isLt
      have ht := h1 ix ix.isLt q.val hq
      simp only [List.getElem_map] at ht
      exact ht, h2⟩)
  have hcdw' : cdP + 3 * (cf.nX * Q) < 2 ^ w := hcdw
  have hQ_eq : lanePackQ (2 ^ m) = Q := rfl
  have hkQ_le : (k + 1) * Q ≤ cf.nX * Q := Nat.mul_le_mul_right Q hk
  have hkQ_eq : (k + 1) * Q = k * Q + Q := by ring
  have hkD_le : k * 2 ^ (m + 2) ≤ cf.nX * 2 ^ (m + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
  have hGr1 := (packPlanFr_reg hfr (Or.inr hcd300) (by decide) rfl).trans hGr
  have hDotR1 := (packPlanFr_reg hfr (Or.inr hcd300) (by decide) rfl).trans hDotR
  have hCdR1 := (packPlanFr_reg hfr (Or.inr hcd300) (by decide) rfl).trans hCdR
  dsimp only [packPlanHCdXBody, mSeqList, packPlanCdXCost]
  refine packPlan_cost
    (c1 := (66 * w + 150) + ((66 * w + 210) + (50 + (120 + (120 +
      ((2 ^ (m + 2) * (packPlanCdOutUCost m w + 174) + 126) +
        (2 ^ m * (packPlanCdInHCost m w + 174) + 126))))))) (by omega) ?_
  refine packPlan_seq (by omega) hw1
    (packPlan_aMulC hw hw1 88 78 Q (by decide) hi hQh (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPlan_seq (by omega) hw2
    (packPlan_aAddMulC hw hw2 243 packPlanRCdTbl 88 3 (by decide) (by decide)
      (packPlan_keep f2 (by decide) (by decide) hCdR1) v2 (by decide) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPlan_seq (by omega) hw3
    (packPlan_aC hw hw3 244 0 (Nat.two_pow_pos w)) fun w4 hw4 ⟨v4, f4⟩ => ?_
  have s14 : packPlanFr [88, 243, 244, 245] 0 0 w1 w4 :=
    packPlan_fr_cons_reg (packPlan_fr_cons_reg (packPlanFr_of_reg rfl f2) rfl f3) rfl f4
  refine packPlan_seq (by omega) hw4
    (packPlan_aShlC hw hw4 245 78 (m + 2) (by decide)
      ((packPlanFr_reg s14 (Or.inl rfl) (by decide) rfl).trans hi) hm2w (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have s15 := packPlan_fr_cons_reg s14 rfl f5
  refine packPlan_seq (by omega) hw5
    (packPlan_aAddV hw hw5 245 packPlanRDotTbl 245 (by decide) (by decide)
      ((packPlanFr_reg s15 (Or.inl rfl) (by decide) rfl).trans hDotR1) v5 (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have s16 := packPlan_fr_cons_reg s15 rfl f6
  have v3_6 := packPlan_keep f6 (by decide) (by decide)
    (packPlan_keep f5 (by decide) (by decide) (packPlan_keep f4 (by decide) (by decide) v3))
  have v4_6 := packPlan_keep f6 (by decide) (by decide)
    (packPlan_keep f5 (by decide) (by decide) v4)
  have hDot6 : PackPlanDotMem w6 dotP cf P :=
    packPlanDotMem_frame hDot fun x hx1 hx2 =>
      (packPlanFr_heap s16 rfl (by omega) (Or.inr (Nat.zero_le _))).trans
        (packPlanFr_heap hfr rfl (by omega) (Or.inl (lt_of_lt_of_le hx2 hdotEnd)))
  set base := cdP + 3 * (k * Q)
  refine packPlan_seq (by omega) hw6
    (ppl_cdOutLoop hw hw6 cf hd hL ⟨k, hk⟩ h2m2w hdot300 (by omega) (by omega)
      v3_6 v4_6 v6 hDot6) fun w7 hw7 ⟨hc7, ht7, f7⟩ => ?_
  have hGT7 : PackGraphTblMem w7 graphP cf :=
    packGraphTblMem_frame hGT fun x hx1 hx2 => by
      rw [hd] at hx2
      exact (packPlanFr_heap f7 rfl (by omega) (Or.inl (by omega))).trans
        ((packPlanFr_heap s16 rfl (by omega) (Or.inr (Nat.zero_le _))).trans
          (packPlanFr_heap hfr rfl (by omega) (Or.inl (by omega))))
  have hDot7 : PackPlanDotMem w7 dotP cf P :=
    packPlanDotMem_frame hDot6 fun x hx1 hx2 =>
      packPlanFr_heap f7 rfl (by omega)
        (Or.inl (lt_of_lt_of_le hx2 (le_trans hdotEnd (Nat.le_add_right _ _))))
  refine packPlan_mono le_rfl
    (ppl_cdInLoop hw hw7 cf hd hL ⟨k, hk⟩ hmw hm2w h2m2w hg300 hgEnd (by omega) (by omega)
      ((packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans
        ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hGr1))
      ((packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans
        ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hDotR1))
      ((packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans
        ((packPlanFr_reg s16 (Or.inl rfl) (by decide) rfl).trans hi))
      ((packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans v3_6)
      ((packPlanFr_reg f7 (Or.inr (by omega)) (by decide) rfl).trans v6)
      hc7 hGT7 hDot7 ht7) fun w8 _ ⟨ht8, f8⟩ => ?_
  have hmap := packPlan_cdList_map P (cf.eX ⟨k, hk⟩)
  have hfull_len : (packPlanCdOutPref P (cf.eX ⟨k, hk⟩) (2 ^ (m + 2)) ++
      packPlanCdInPref P (cf.eX ⟨k, hk⟩) cf.G.d).length = Q := by
    have := congrArg List.length hmap
    simp only [List.length_map, canonCDList_length] at this
    exact this.symm
  have hout_le : (packPlanCdOutPref P (cf.eX ⟨k, hk⟩) (2 ^ (m + 2))).length ≤ Q := by
    rw [← hfull_len, List.length_append]; exact Nat.le_add_right _ _
  have s18 : packPlanFr [80, 81, 82, 83, 88, 89, 90, 95, 243, 244, 245, 246, 247]
      base (base + 3 * Q) w1 w8 :=
    packPlanFr_trans (packPlanFr_widen_empty rfl s16)
      (packPlanFr_trans
        (packPlanFr_widen rfl le_rfl
          (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hout_le) base) f7)
        (packPlanFr_widen rfl (by omega)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (le_of_eq hfull_len)) base) f8))
  refine ⟨(packPlanFr_reg s18 (Or.inr (by omega)) (by decide) rfl).trans hi,
    (packPlanFr_reg s18 (Or.inr (by omega)) (by decide) rfl).trans hib,
    fun ix hix => ?_, ?_⟩
  · by_cases heq : ix.val = k
    · have hfe : ix = ⟨k, hk⟩ := Fin.ext heq; subst hfe
      rw [hmap]; exact ht8
    · have hlt : (ix.val + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q (by omega)
      have hlen_ix : ((canonCDList P (cf.eX ix)).map (packPlanCdTriple P)).length = Q := by
        rw [List.length_map, canonCDList_length]; rfl
      exact packPlanTriplesMem_frame (hprev ix (by omega)) fun x hx1 hx2 =>
        packPlanFr_heap s18 rfl (by omega) (Or.inl (by
          rw [hlen_ix] at hx2
          have : (ix.val + 1) * Q = ix.val * Q + Q := by ring
          omega))
  · exact packPlanFr_trans (packPlanFr_widen rfl le_rfl (by omega) hfr)
      (packPlanFr_widen rfl (by omega) (by omega) s18)

end PackPlanPhase1b

end Superlinear.CompressionBridge
