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
# Compression-to-Diag RAM Builders for `canonPack` Moves 8 and 9 (Part A: Shared Role/Rank)

Shared pure packing formulas, bundled `MemStmt` well-formedness/Hoare helpers, and
`packPost2HBuildRoleTbl`, which precomputes the three distinct role-host triples
`(A, B, D^*)` for each `(ix, h₀, q)`.

Because `finFunctionFinEquiv (m := 2) (n := m)` agrees with little-endian `vecToNat`,
`LanePackSetup.slotEquiv` reduces directly to bitwise XOR, so `CanonEquivMemOK` is not
needed.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Compile-Time Constants, Parameter Bounds, and Pure Packing Formulas -/

section PackPost2Pure

/-- Exponent `log₂ (lanePackJ (2 ^ m))` of the tag-space size `J`. -/
def packPost2JLog (m : ℕ) : ℕ := Nat.log 2 (lanePackJ (2 ^ m))

/-- Exponent `log₂ (lanePackDPrime m)` of the packed degree `d'`. -/
def packPost2DpLog (m : ℕ) : ℕ := Nat.clog 2 (992 * lanePackBigK (2 ^ m) * 2 ^ m)

/-- Raw (pre-dedup) length `1 + 2d + d²` of `canonRoleCandX`. -/
def packPost2CandLen (m : ℕ) : ℕ := 1 + 2 * 2 ^ m + 2 ^ m * 2 ^ m

/-- Maps each six-site role `s : Fin 6` in layout `ℓ` to `0` (`A`), `1` (`B`), or `2` (`D^*`). -/
def packPost2RoleKind (ℓ : Bool) : Fin 6 → Fin 3 :=
  ![0, 1, if ℓ then 1 else 0, 2, if ℓ then 2 else 0, if ℓ then 1 else 2]

lemma packPost2_two_pow_jlog (m : ℕ) : 2 ^ packPost2JLog m = lanePackJ (2 ^ m) :=
  (packColor_lanePackJ_eq_pow (2 ^ m)).symm

lemma packPost2_two_pow_dplog (m : ℕ) : 2 ^ packPost2DpLog m = lanePackDPrime m := rfl

lemma packPost2_jlog_pos (m : ℕ) : 0 < packPost2JLog m := by
  have h := packColor_twelve_lt_lanePackJ m
  exact Nat.log_pos (by decide) (by omega)

lemma packPost2_dp_ge (m : ℕ) : 3968 * (2 ^ m) ^ 3 ≤ lanePackDPrime m := by
  have h := lanePackDPrime_ge m
  rw [lanePackBigK_eq] at h
  calc 3968 * (2 ^ m) ^ 3 = 992 * (4 * (2 ^ m) ^ 2) * 2 ^ m := by ring
    _ ≤ lanePackDPrime m := h

private lemma pp2_J_le (m : ℕ) : lanePackJ (2 ^ m) ≤ 16 * (2 ^ m) ^ 3 := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlt : lanePackTagBound (2 ^ m) < 2 ^ (3 * m + 4) := by
    have hp : (2 : ℕ) ^ (3 * m + 4) = 16 * (2 ^ m) ^ 3 := by
      rw [pow_add, pow_mul']; ring
    rw [hp]
    unfold lanePackTagBound
    have hd2 : 2 ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
    have hd3 : (2 ^ m) ^ 2 ≤ (2 ^ m) ^ 3 := by nlinarith
    nlinarith
  have hle := lanePackJ_least (2 ^ m) (3 * m + 4) hlt
  have hp : (2 : ℕ) ^ (3 * m + 4) = 16 * (2 ^ m) ^ 3 := by
    rw [pow_add, pow_mul']; ring
  rwa [hp] at hle

lemma packPost2_param_bounds (m : ℕ) :
    3968 ≤ lanePackDPrime m ∧
    2 ^ m < lanePackDPrime m ∧
    2 ^ (m + 2) < lanePackDPrime m ∧
    lanePackJ (2 ^ m) < lanePackDPrime m ∧
    lanePackQ (2 ^ m) < lanePackDPrime m ∧
    2 ^ m * lanePackQ (2 ^ m) < lanePackDPrime m ∧
    packPost2CandLen m < lanePackDPrime m ∧
    lanePackBits m < lanePackDPrime m ∧
    packPost2DpLog m < lanePackDPrime m ∧
    packPost2JLog m < lanePackDPrime m ∧
    2 * lanePackQ (2 ^ m) < lanePackDPrime m ∧
    2 * (2 ^ m * lanePackQ (2 ^ m)) < lanePackDPrime m ∧
    2 * lanePackJ (2 ^ m) < lanePackDPrime m ∧
    2 * packPost2CandLen m < lanePackDPrime m := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hd2 : 2 ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
  have hd3 : (2 ^ m) ^ 2 ≤ (2 ^ m) ^ 3 := by nlinarith
  have hdp := packPost2_dp_ge m
  have hJ := pp2_J_le m
  have hQ := lanePackQ_eq m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hj_lt : packPost2JLog m < lanePackJ (2 ^ m) := by
    rw [← packPost2_two_pow_jlog m]; exact Nat.lt_two_pow_self
  have hdl_lt : packPost2DpLog m < lanePackDPrime m := by
    rw [← packPost2_two_pow_dplog m]; exact Nat.lt_two_pow_self
  have hbits : lanePackBits m = 2 * m + 2 + packPost2JLog m := by
    dsimp only [lanePackBits, packPost2JLog]; omega
  have hcand : packPost2CandLen m = 1 + 2 * 2 ^ m + (2 ^ m) ^ 2 := by
    dsimp only [packPost2CandLen]; ring
  have hdQ : 2 ^ m * lanePackQ (2 ^ m) = 3 * (2 ^ m) ^ 3 := by rw [hQ]; ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by omega, hdl_lt, by omega, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith⟩

lemma packPost2_base_sz_le (m nX : ℕ) (hnX : 0 < nX) :
    9 * (nX * (2 ^ m * lanePackQ (2 ^ m))) +
      3 * (nX * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m))) +
      (2 * lanePackQ (2 ^ m) + 2 * packPost2CandLen m + lanePackJ (2 ^ m)) ≤
      nX * lanePackJ (2 ^ m) * lanePackDPrime m := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hd2 : 2 ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
  have hd3 : (2 ^ m) ^ 2 ≤ (2 ^ m) ^ 3 := by nlinarith
  have hdp := packPost2_dp_ge m
  have hJ := pp2_J_le m
  have hJ1 : 1 ≤ lanePackJ (2 ^ m) := by have := packColor_twelve_lt_lanePackJ m; omega
  have hQ := lanePackQ_eq m
  have hcand : packPost2CandLen m = 1 + 2 * 2 ^ m + (2 ^ m) ^ 2 := by
    dsimp only [packPost2CandLen]; ring
  have hscr : 2 * lanePackQ (2 ^ m) + 2 * packPost2CandLen m + lanePackJ (2 ^ m) ≤
      30 * (2 ^ m) ^ 3 := by nlinarith
  have hper : 9 * (2 ^ m * lanePackQ (2 ^ m)) +
      3 * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m)) + 30 * (2 ^ m) ^ 3 ≤
      lanePackJ (2 ^ m) * lanePackDPrime m := by
    have h1 : 9 * (2 ^ m * lanePackQ (2 ^ m)) = 27 * (2 ^ m) ^ 3 := by rw [hQ]; ring
    have h2 : 3 * (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m)) =
        9 * (2 ^ m) ^ 3 * lanePackJ (2 ^ m) := by rw [hQ]; ring
    rw [h1, h2]
    have h3 : 57 * (2 ^ m) ^ 3 ≤ 57 * (2 ^ m) ^ 3 * lanePackJ (2 ^ m) :=
      Nat.le_mul_of_pos_right _ hJ1
    have h4 : 66 * (2 ^ m) ^ 3 * lanePackJ (2 ^ m) ≤
        lanePackDPrime m * lanePackJ (2 ^ m) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hmul := Nat.mul_le_mul_left nX hper
  have hscr' : 2 * lanePackQ (2 ^ m) + 2 * packPost2CandLen m + lanePackJ (2 ^ m) ≤
      nX * (30 * (2 ^ m) ^ 3) :=
    hscr.trans (Nat.le_mul_of_pos_left _ hnX)
  nlinarith

/-! #### §1.1: Bit-Slice, `slotEquiv`, and `F₂` Parity Lemmas -/

private lemma pp2_vecToNat_add {L : ℕ} (a b : Fin L → ZMod 2) :
    vecToNat (a + b) = vecToNat a ^^^ vecToNat b :=
  finVecEquiv_add a b

lemma packPost2_vecToNat_zero (L : ℕ) : vecToNat (0 : Fin L → ZMod 2) = 0 := by
  induction L with
  | zero => rfl
  | succ n ih =>
    have h0 : (0 : ZMod 2) ≠ 1 := by decide
    change (if (0 : ZMod 2) = 1 then 1 else 0) + 2 * vecToNat (0 : Fin n → ZMod 2) = 0
    rw [if_neg h0, ih]

private lemma pp2_finFunctionFinEquiv_eq_vecToNat :
    ∀ (m : ℕ) (f : Fin m → ZMod 2),
      (finFunctionFinEquiv (m := 2) (n := m) f).val = vecToNat f
  | 0, _ => by simp [vecToNat]
  | m + 1, f => by
    let g : Fin (m + 1) → Fin 2 := f
    change (finFunctionFinEquiv g).val = vecToNat f
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ]
    dsimp only [vecToNat]
    have h0 : (g 0).val = if f 0 = 1 then 1 else 0 := by
      have hz : ∀ z : ZMod 2, (z : Fin 2).val = if z = 1 then 1 else 0 := by decide
      exact hz (f 0)
    let gs : Fin m → Fin 2 := fun i => f i.succ
    have hih : (finFunctionFinEquiv gs).val = vecToNat (fun i => f i.succ) :=
      pp2_finFunctionFinEquiv_eq_vecToNat m (fun i => f i.succ)
    have htail : ∑ i : Fin m, (g i.succ).val * 2 ^ i.succ.val =
        2 * vecToNat (fun i => f i.succ) := by
      rw [← hih, finFunctionFinEquiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (gs i).val * 2 ^ (i.val + 1) = 2 * ((gs i).val * 2 ^ i.val)
      rw [pow_succ']; ring
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [h0, htail]

private lemma pp2_slotEquiv_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (s : Fin P.m → ZMod 2) : (P.slotEquiv s).val = vecToNat s := by
  rw [pack_slotEquiv_val]
  exact pp2_finFunctionFinEquiv_eq_vecToNat P.m s

private lemma pp2_slotEquiv_symm_add_val {G : LaneBaseGraph} (P : LanePackSetup G)
    (h₀ : Fin G.d) (s : Fin P.m → ZMod 2) :
    (P.slotEquiv (P.slotEquiv.symm h₀ + s)).val = h₀.val ^^^ vecToNat s := by
  rw [pp2_slotEquiv_val, pp2_vecToNat_add, ← pp2_slotEquiv_val P (P.slotEquiv.symm h₀),
    P.slotEquiv.apply_symm_apply]

private lemma pp2_laneEquiv_u {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).1 = vecToNat v &&& (2 ^ (P.m + 2) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m + 2
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : k < G.L := by have := P.hL; omega
    rw [vecToNat_testBit _ ⟨k, hk⟩, vecToNat_testBit v ⟨k, hidx⟩]
    have hbit : (P.laneEquiv v).1 ⟨k, hk⟩ = v ⟨k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.castAdd P.L' (Fin.castAdd _ (Fin.castAdd P.m ⟨k, hk⟩)))) = _
      congr 1
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

private lemma pp2_laneEquiv_s {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).2.1 = (vecToNat v >>> (P.m + 2)) &&& (2 ^ P.m - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < P.m
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : P.m + 2 + k < G.L := by have := P.hL; omega
    rw [vecToNat_testBit _ ⟨k, hk⟩, vecToNat_testBit v ⟨P.m + 2 + k, hidx⟩]
    have hbit : (P.laneEquiv v).2.1 ⟨k, hk⟩ = v ⟨P.m + 2 + k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
        (Fin.castAdd _ (Fin.natAdd (P.m + 2) ⟨k, hk⟩)))) = _
      congr 1
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

private lemma pp2_laneEquiv_tag {G : LaneBaseGraph} (P : LanePackSetup G) (a : G.BaseArc) :
    ((canonTagEquiv P.m).symm (P.displParts a).2.2.1).val =
      packTagOfDispl P.m (finVecEquiv G.L (G.displ a)).val :=
  canonTagEquiv_symm_phiTag P a

private lemma pp2_laneEquiv_g {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    vecToNat (P.laneEquiv v).2.2.2 = vecToNat v >>> lanePackBits P.m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight]
  by_cases hk : k < P.L'
  · have hidx : lanePackBits P.m + k < G.L := by
      have := P.hL; dsimp only [lanePackBits]; omega
    rw [vecToNat_testBit _ ⟨k, hk⟩, vecToNat_testBit v ⟨lanePackBits P.m + k, hidx⟩]
    have hbit : (P.laneEquiv v).2.2.2 ⟨k, hk⟩ = v ⟨lanePackBits P.m + k, hidx⟩ := by
      change v (Fin.cast P.hL.symm (Fin.natAdd (lanePackBits P.m) ⟨k, hk⟩)) = _
      congr 1
    rw [hbit]
  · rw [vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)]
    exact (vecToNat_testBit_ge v (by have := P.hL; dsimp only [lanePackBits]; omega)).symm

lemma packPost2_xor_lt_J {m a b : ℕ}
    (ha : a < lanePackJ (2 ^ m)) (hb : b < lanePackJ (2 ^ m)) :
    a ^^^ b < lanePackJ (2 ^ m) := by
  rw [← packPost2_two_pow_jlog m] at ha hb ⊢
  exact Nat.xor_lt_two_pow ha hb

private def pp2_parity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => pp2_parity k x ^^^ ((x >>> k) &&& 1)

private lemma pp2_and_one_eq_testBit (x k : ℕ) :
    (x >>> k) &&& 1 = if x.testBit k then 1 else 0 := by
  have h : (x >>> k) &&& (2 ^ 1 - 1) = (x >>> k) % 2 ^ 1 :=
    Nat.and_two_pow_sub_one_eq_mod _ 1
  change (x >>> k) &&& (2 ^ 1 - 1) = _
  rw [h, pow_one, Nat.shiftRight_eq_div_pow]
  have ht : x.testBit k = decide (x / 2 ^ k % 2 = 1) := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  rw [ht]
  cases hb : decide (x / 2 ^ k % 2 = 1) with
  | true => simpa using hb
  | false =>
    have hne : x / 2 ^ k % 2 ≠ 1 := by simpa using hb
    have := Nat.mod_lt (x / 2 ^ k) (by decide : 0 < 2)
    simp; omega

private lemma pp2_parity_lt_two : ∀ k x, pp2_parity k x < 2
  | 0, _ => Nat.zero_lt_two
  | k + 1, x => by
    dsimp only [pp2_parity]
    have ih := pp2_parity_lt_two k x
    have hb : (x >>> k) &&& 1 < 2 := by
      rw [pp2_and_one_eq_testBit]; split_ifs <;> decide
    exact Nat.xor_lt_two_pow (n := 1) ih hb

private lemma pp2_parity_eq_dot : ∀ (k a u : ℕ),
    pp2_parity k (a &&& u) =
      if LanePackSetup.dot (natToVec k a) (natToVec k u) = 1 then 1 else 0
  | 0, _, _ => by simp [pp2_parity, LanePackSetup.dot]
  | k + 1, a, u => by
    dsimp only [pp2_parity]
    rw [pp2_parity_eq_dot k a u, pp2_and_one_eq_testBit, Nat.testBit_and]
    have hdot : LanePackSetup.dot (natToVec (k + 1) a) (natToVec (k + 1) u) =
        LanePackSetup.dot (natToVec k a) (natToVec k u) +
          (if a.testBit k && u.testBit k then 1 else 0) := by
      unfold LanePackSetup.dot
      rw [Fin.sum_univ_castSucc]
      congr 1
      dsimp only [natToVec, Fin.val_last]
      have hb : ∀ x y : Bool,
          ((if x = true then (1 : ZMod 2) else 0) * (if y = true then 1 else 0)) =
            if (x && y) = true then 1 else 0 := by decide
      exact hb (a.testBit k) (u.testBit k)
    rw [hdot]
    generalize LanePackSetup.dot (natToVec k a) (natToVec k u) = z
    fin_cases z <;> cases a.testBit k && u.testBit k <;> decide

private lemma pp2_natToVec_xor (k a b : ℕ) :
    natToVec k (a ^^^ b) = natToVec k a + natToVec k b := by
  funext i
  dsimp only [natToVec, Pi.add_apply]
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private lemma pp2_natToVec_and_mask (k a : ℕ) :
    natToVec k (a &&& (2 ^ k - 1)) = natToVec k a := by
  funext i
  dsimp only [natToVec]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt, Bool.and_true]

private lemma pp2_dot_vec_eq_parity {k : ℕ} (c u : Fin k → ZMod 2) :
    pp2_parity k (vecToNat c &&& vecToNat u) =
      if LanePackSetup.dot c u = 1 then 1 else 0 := by
  rw [pp2_parity_eq_dot, natToVec_vecToNat, natToVec_vecToNat]

private lemma pp2_dot_zero_iff_parity {k : ℕ} (c u : Fin k → ZMod 2) :
    LanePackSetup.dot c u = 0 ↔ pp2_parity k (vecToNat c &&& vecToNat u) = 0 := by
  rw [pp2_dot_vec_eq_parity]
  have hz : ∀ z : ZMod 2, z = 0 ↔ (if z = 1 then (1 : ℕ) else 0) = 0 := by decide
  exact hz _

private lemma pp2_dot_one_iff_parity {k : ℕ} (c u : Fin k → ZMod 2) :
    LanePackSetup.dot c u = 1 ↔ pp2_parity k (vecToNat c &&& vecToNat u) ≠ 0 := by
  rw [pp2_dot_vec_eq_parity]
  have hz : ∀ z : ZMod 2, z = 1 ↔ (if z = 1 then (1 : ℕ) else 0) ≠ 0 := by decide
  exact hz _

/-! #### §1.2: `canonCDList` and `canonRoleHost` Exact `ℕ` Formulas -/

private noncomputable def pp2_cdMode {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    P.CDAt x → ℕ
  | Sum.inl (U, h') =>
    if LanePackSetup.dot (P.col (G.dst (x, h'))) (U.1 + (P.displParts (x, h')).1) = 1
    then 1 else 0
  | Sum.inr _ => 2

private def pp2_cdSlot {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    P.CDAt x → ℕ
  | Sum.inl (_, h') => h'.val
  | Sum.inr ⟨h', _⟩ => h'.val

noncomputable def packPost2KindHost {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) : P.NewPos :=
  match rk with
  | ⟨0, _⟩ => P.bundleA (P.pieceOf k 0).1
  | ⟨1, _⟩ => P.bundleB (P.pieceOf k 0).1
  | ⟨2, _⟩ => canonDHost P ℓ (P.pieceOf k 0)

lemma packPost2_canonRoleHost_eq_kind {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (k : P.Key) (s : Fin 6) :
    canonRoleHost P ℓ (P.pieceOf k 0) s =
      packPost2KindHost P ℓ (packPost2RoleKind ℓ s) k := by
  cases ℓ <;> fin_cases s <;> rfl

private lemma pp2_roleKind_surj (ℓ : Bool) (rk : Fin 3) :
    ∃ s : Fin 6, packPost2RoleKind ℓ s = rk := by
  fin_cases rk
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

/-- `(baseX, tagOff, laneOff)` triple for role kind `rk` at `(x, h₀, q)` (independent of `j₀`). -/
noncomputable def packPost2RoleTriple {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (rk : Fin 3) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) : ℕ × ℕ × ℕ :=
  let p := packPost2KindHost P ℓ rk (x, h₀, 0, q)
  ((eX.symm p.1.1).val, ((canonTagEquiv P.m).symm p.1.2).val, vecToNat p.2)

private lemma pp2_canonCD_getElem {G : LaneBaseGraph} (P : LanePackSetup G) (β : P.Bundle)
    (q : Fin (lanePackQ (2 ^ P.m))) :
    canonCD P β q = (canonCDList P β.1)[q.val]'(by rw [canonCDList_length]; exact q.isLt) :=
  rfl

private lemma pp2_canonDHost_inl {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool)
    (x : G.X) (h₀ : Fin G.d) (j₀ : LaneTag (2 ^ P.m)) (q : Fin (lanePackQ (2 ^ P.m)))
    (U : P.ThinU x) (h' : Fin G.d)
    (hcd : canonCD P (x, h₀, j₀, 0) q = Sum.inl (U, h')) :
    let y := G.dst (x, h')
    let dp1 := P.displParts (x, h')
    canonDHost P ℓ ((x, h₀, j₀, 0), q) =
      if LanePackSetup.dot (P.col y) (U.1 + dp1.1) = 1 then
        ((y, j₀ + (P.phi x + dp1.2.2.1)), dp1.2.2.2)
      else if ℓ then
        let h'' := P.slotEquiv (P.slotEquiv.symm h₀ + dp1.2.1)
        let dp2 := P.displParts (y, h'')
        ((G.dst (y, h''), j₀ + (P.phi x + dp1.2.2.1 + P.phi y + dp2.2.2.1)),
          dp1.2.2.2 + dp2.2.2.2)
      else
        ((y, j₀ + (P.phi x + dp1.2.2.1 + P.phi y)), dp1.2.2.2) := by
  intro y dp1
  let γ : P.Piece := canonPieceEquiv P ((x, h₀, j₀, 0), q)
  have hpc : P.pieceCD γ.1 γ.2 = Sum.inl (U, h') := by
    change P.pieceCD (x, h₀, j₀, 0) (canonCdPerm P x q) = _
    rw [pieceCD_canonCdPerm]; exact hcd
  rw [canonDHost_eq]
  change P.dHost ℓ γ = _
  obtain ⟨h1, h2⟩ := P.dOld_inl_parts γ (U, h') hpc
  have hth : P.thick (P.dOld γ) ↔ LanePackSetup.dot (P.col y) (U.1 + dp1.1) = 1 := by
    unfold LanePackSetup.thick; rw [h1, h2]; rfl
  rw [P.dHost_eq]
  by_cases ht : LanePackSetup.dot (P.col y) (U.1 + dp1.1) = 1
  · rw [if_pos (hth.mpr ht), if_pos ht]
    dsimp only [LanePackSetup.thickHost]
    rw [h1, h2]
    dsimp only [γ, canonPieceEquiv, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, y, dp1]
    simp only [zero_add, add_assoc]
  · rw [if_neg (mt hth.mp ht), if_neg ht]
    cases ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [LanePackSetup.bundleA, LanePackSetup.thinBundle]
      rw [h1, h2]
      dsimp only [γ, canonPieceEquiv, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, y, dp1]
      simp only [zero_add, add_assoc]
    · simp only [↓reduceIte]
      dsimp only [LanePackSetup.bundleB, LanePackSetup.thinBundle]
      rw [h1, h2]
      dsimp only [γ, canonPieceEquiv, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, y, dp1]
      simp only [zero_add, add_assoc]

private lemma pp2_canonDHost_inr {G : LaneBaseGraph} (P : LanePackSetup G) (ℓ : Bool)
    (x : G.X) (h₀ : Fin G.d) (j₀ : LaneTag (2 ^ P.m)) (q : Fin (lanePackQ (2 ^ P.m)))
    (h' : Fin G.d) (U : P.InU x h')
    (hcd : canonCD P (x, h₀, j₀, 0) q = Sum.inr ⟨h', U⟩) :
    let inA := G.inBase x h'
    let dp := P.displParts inA
    canonDHost P ℓ ((x, h₀, j₀, 0), q) =
      ((inA.1, j₀ + (P.phi x + dp.2.2.1)), dp.2.2.2) := by
  intro inA dp
  let γ : P.Piece := canonPieceEquiv P ((x, h₀, j₀, 0), q)
  have hpc : P.pieceCD γ.1 γ.2 = Sum.inr ⟨h', U⟩ := by
    change P.pieceCD (x, h₀, j₀, 0) (canonCdPerm P x q) = _
    rw [pieceCD_canonCdPerm]; exact hcd
  rw [canonDHost_eq]
  change P.dHost ℓ γ = _
  have hd := P.dOld_of_inr γ ⟨h', U⟩ hpc
  have ht : P.thick (P.dOld γ) := by rw [hd]; exact P.thick_cdArc_inr γ.1 ⟨h', U⟩
  rw [P.dHost_eq, if_pos ht, hd]
  change ((inA.1, (P.laneEquiv (P.cLane (x, h₀, j₀, 0) U.1 + G.displ inA)).2.2.1),
    (P.laneEquiv (P.cLane (x, h₀, j₀, 0) U.1 + G.displ inA)).2.2.2) = _
  rw [P.laneEquiv_add, P.laneEquiv_cLane]
  simp only [Prod.fst_add, Prod.snd_add, zero_add, add_assoc, dp, LanePackSetup.displParts]

lemma packPost2_kindHost_coords {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    let tr := packPost2RoleTriple P eX ℓ rk k.1 k.2.1 k.2.2.2
    let p := packPost2KindHost P ℓ rk k
    (eX.symm p.1.1).val = tr.1 ∧
    ((canonTagEquiv P.m).symm p.1.2).val = ((canonTagEquiv P.m).symm k.2.2.1).val ^^^ tr.2.1 ∧
    vecToNat p.2 = tr.2.2 := by
  rcases k with ⟨x, h₀, j₀, q⟩
  dsimp only [packPost2RoleTriple]
  fin_cases rk
  · refine ⟨rfl, ?_, rfl⟩
    change ((canonTagEquiv P.m).symm j₀).val =
      ((canonTagEquiv P.m).symm j₀).val ^^^ ((canonTagEquiv P.m).symm 0).val
    rw [canonTagEquiv_symm_zero, Nat.xor_zero]
  · refine ⟨rfl, ?_, rfl⟩
    change ((canonTagEquiv P.m).symm (j₀ + (P.displParts (x, h₀)).2.2.1)).val =
      ((canonTagEquiv P.m).symm j₀).val ^^^
        ((canonTagEquiv P.m).symm (0 + (P.displParts (x, h₀)).2.2.1)).val
    rw [zero_add, canonTagEquiv_symm_add]
  · dsimp only [packPost2KindHost, LanePackSetup.pieceOf]
    cases hcd : canonCD P (x, h₀, 0, 0) q with
    | inl p =>
      rcases p with ⟨U, h'⟩
      have hcd' : canonCD P (x, h₀, j₀, 0) q = Sum.inl (U, h') := hcd
      rw [pp2_canonDHost_inl P ℓ x h₀ j₀ q U h' hcd',
        pp2_canonDHost_inl P ℓ x h₀ 0 q U h' hcd]
      dsimp only
      split_ifs <;>
        exact ⟨rfl, by rw [zero_add, canonTagEquiv_symm_add], rfl⟩
    | inr p =>
      rcases p with ⟨h', U⟩
      have hcd' : canonCD P (x, h₀, j₀, 0) q = Sum.inr ⟨h', U⟩ := hcd
      rw [pp2_canonDHost_inr P ℓ x h₀ j₀ q h' U hcd',
        pp2_canonDHost_inr P ℓ x h₀ 0 q h' U hcd]
      exact ⟨rfl, by rw [zero_add, canonTagEquiv_symm_add], rfl⟩

lemma packPost2_roleTriple_lt {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (rk : Fin 3) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) :
    let tr := packPost2RoleTriple P eX ℓ rk x h₀ q
    tr.1 < nX ∧ tr.2.1 < lanePackJ (2 ^ P.m) ∧ tr.2.2 < 2 ^ P.L' :=
  ⟨Fin.isLt _, Fin.isLt _, vecToNat_lt _⟩

private lemma pp2_roleTriple_zero {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) :
    packPost2RoleTriple P eX ℓ 0 x h₀ q = ((eX.symm x).val, 0, 0) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf, LanePackSetup.bundleA]
  rw [canonTagEquiv_symm_zero, packPost2_vecToNat_zero]

private lemma pp2_roleTriple_one {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) :
    let disp := (finVecEquiv G.L (G.displ (x, h₀))).val
    packPost2RoleTriple P eX ℓ 1 x h₀ q =
      ((eX.symm (G.dst (x, h₀))).val, packTagOfDispl P.m disp, disp >>> lanePackBits P.m) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf, LanePackSetup.bundleB]
  rw [zero_add, zero_add, pp2_laneEquiv_tag P (x, h₀)]
  exact Prod.ext rfl (Prod.ext rfl (pp2_laneEquiv_g P (G.displ (x, h₀))))

/-! #### §1.3: List, `dedup`, `canonKeyCand`, and `canonPack{Out,In}Num` Formulas -/

private lemma pp2_dedup_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ l : List α, (l.map f).dedup = l.dedup.map f
  | [] => rfl
  | a :: xs => by
    have hmem : f a ∈ xs.map f ↔ a ∈ xs := by
      simp only [List.mem_map]
      exact ⟨fun ⟨b, hb, hfb⟩ => hf hfb ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
    by_cases ha : a ∈ xs
    · rw [List.map_cons, List.dedup_cons_of_mem (hmem.mpr ha),
        List.dedup_cons_of_mem ha, pp2_dedup_map_inj hf xs]
    · rw [List.map_cons, List.dedup_cons_of_notMem (mt hmem.mp ha),
        List.dedup_cons_of_notMem ha, List.map_cons, pp2_dedup_map_inj hf xs]

lemma packPost2_mem_drop_iff {α : Type*} (l : List α) (i : ℕ) (a : α) :
    a ∈ l.drop i ↔ ∃ j, i ≤ j ∧ ∃ hj : j < l.length, l[j]'hj = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hget
    exact ⟨i + k, Nat.le_add_right i k, by omega, hget⟩
  · rintro ⟨j, hij, hj, hget⟩
    refine ⟨j - i, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have : i + (j - i) = j := by omega
    simpa [this] using hget

lemma packPost2_flatMap_const_length {α β : Type*} (g : α → List β) (L : ℕ)
    (hL : ∀ a, (g a).length = L) : ∀ xs : List α, (xs.flatMap g).length = xs.length * L
  | [] => by simp
  | a :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hL a,
      packPost2_flatMap_const_length g L hL xs]
    ring

lemma packPost2_flatMap_const_getElem {α β : Type*} (g : α → List β) (L : ℕ)
    (hL : ∀ a, (g a).length = L) :
    ∀ (xs : List α) (i : ℕ) (hi : i < xs.length) (j : ℕ) (hj : j < L),
      (xs.flatMap g)[i * L + j]'(by
        rw [packPost2_flatMap_const_length g L hL]
        have : (i + 1) * L ≤ xs.length * L := Nat.mul_le_mul_right L hi
        nlinarith) = (g (xs[i]'hi))[j]'(by rw [hL]; exact hj)
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, 0, _, j, hj => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    exact List.getElem_append_left (by rw [hL a]; exact hj)
  | a :: xs, i + 1, hi, j, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hge : (g a).length ≤ (i + 1) * L + j := by rw [hL a]; nlinarith
    rw [List.getElem_append_right hge]
    have hsub : (i + 1) * L + j - (g a).length = i * L + j := by
      rw [hL a, Nat.add_mul, Nat.one_mul]; omega
    simp only [hsub]
    exact packPost2_flatMap_const_getElem g L hL xs i (Nat.lt_of_succ_lt_succ hi) j hj

/-- Raw (pre-dedup) candidate base-vertex list of `canonRoleCandX`. -/
noncomputable def packPost2RawCandX {G : LaneBaseGraph} (w : G.X) : List G.X :=
  [w] ++
    (List.finRange G.d).map (fun h => (G.inBase w h).1) ++
    (List.finRange G.d).map (fun h => G.dst (w, h)) ++
    (List.finRange G.d).flatMap (fun h1 =>
      (List.finRange G.d).map fun h2 => (G.inBase (G.inBase w h1).1 h2).1)

lemma packPost2_rawCandX_length {G : LaneBaseGraph} {m : ℕ} (hd : G.d = 2 ^ m) (w : G.X) :
    (packPost2RawCandX w).length = packPost2CandLen m := by
  dsimp only [packPost2RawCandX, packPost2CandLen]
  rw [List.length_append, List.length_append, List.length_append, List.length_singleton,
    List.length_map, List.length_map, List.length_finRange,
    packPost2_flatMap_const_length _ G.d (fun _ => by simp), List.length_finRange, hd]
  ring

lemma packPost2_canonRoleCandX_map {G : LaneBaseGraph} {nX : ℕ} (eX : Fin nX ≃ G.X) (w : G.X) :
    (canonRoleCandX w).map (fun x => (eX.symm x).val) =
      ((packPost2RawCandX w).map (fun x => (eX.symm x).val)).dedup := by
  have hinj : Function.Injective (fun x : G.X => (eX.symm x).val) :=
    fun a b h => eX.symm.injective (Fin.ext h)
  exact (pp2_dedup_map_inj hinj (packPost2RawCandX w)).symm

/-- All piece keys `(x, h₀, j₀, q)` anchored at base vertex `x` in `canonKeyCand` order. -/
def packPost2SubKeyList {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) : List P.Key :=
  (List.finRange G.d).flatMap fun h₀ =>
    (allBoolZModVecs (Nat.log 2 (lanePackJ (2 ^ P.m)))).flatMap fun j₀ =>
      (List.finRange (lanePackQ (2 ^ P.m))).map fun q => (x, h₀, j₀, q)

lemma packPost2_subKeyList_length {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    (packPost2SubKeyList P x).length = G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m) := by
  dsimp only [packPost2SubKeyList]
  have hJ : (allBoolZModVecs (Nat.log 2 (lanePackJ (2 ^ P.m)))).length = lanePackJ (2 ^ P.m) := by
    simp [allBoolZModVecs, ← packColor_lanePackJ_eq_pow]
  rw [packPost2_flatMap_const_length _ (lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) (fun _ => by
    rw [packPost2_flatMap_const_length _ (lanePackQ (2 ^ P.m)) (fun _ => by simp), hJ]),
    List.length_finRange, Nat.mul_assoc]

lemma packPost2_subKeyList_getElem {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (s : ℕ) (hs : s < G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) :
    let J := lanePackJ (2 ^ P.m)
    let Q := lanePackQ (2 ^ P.m)
    have hQp : 0 < Q := P.lanePackQ_pos
    have hJp : 0 < J := packJ_pos P
    have hsq : s / Q < G.d * J := Nat.div_lt_of_lt_mul (hs.trans_eq (Nat.mul_comm _ _))
    have hh : (s / Q) / J < G.d := Nat.div_lt_of_lt_mul (hsq.trans_eq (Nat.mul_comm _ _))
    (packPost2SubKeyList P x)[s]'(by rw [packPost2_subKeyList_length]; exact hs) =
      (x, ⟨(s / Q) / J, hh⟩,
        canonTagEquiv P.m ⟨(s / Q) % J, Nat.mod_lt _ hJp⟩,
        ⟨s % Q, Nat.mod_lt _ hQp⟩) := by
  intro J Q hQp hJp hsq hh
  set h0 := (s / Q) / J
  set j0 := (s / Q) % J
  set q := s % Q
  have hj0 : j0 < J := Nat.mod_lt _ hJp
  have hq : q < Q := Nat.mod_lt _ hQp
  have hs_eq : s = h0 * (J * Q) + (j0 * Q + q) := by
    have e1 : s = (s / Q) * Q + q := (Nat.div_add_mod' s Q).symm
    have e2 : s / Q = h0 * J + j0 := (Nat.div_add_mod' (s / Q) J).symm
    rw [e1, e2]; ring
  have hJlen : (allBoolZModVecs (Nat.log 2 J)).length = J := by
    simp [allBoolZModVecs, J, ← packColor_lanePackJ_eq_pow]
  have hinner_len : ∀ h' : Fin G.d,
      ((allBoolZModVecs (Nat.log 2 J)).flatMap fun j' =>
        (List.finRange Q).map fun q' => (x, h', j', q')).length = J * Q := fun _ => by
    rw [packPost2_flatMap_const_length _ Q (fun _ => by simp), hJlen]
  have hjq : j0 * Q + q < J * Q := by
    have : (j0 + 1) * Q ≤ J * Q := Nat.mul_le_mul_right Q hj0
    nlinarith
  have g1 := packPost2_flatMap_const_getElem
    (fun h' : Fin G.d => (allBoolZModVecs (Nat.log 2 J)).flatMap fun j' =>
      (List.finRange Q).map fun q' => (x, h', j', q'))
    (J * Q) hinner_len (List.finRange G.d) h0 (by simpa using hh) (j0 * Q + q) hjq
  have g2 := packPost2_flatMap_const_getElem
    (fun j' : LaneTag (2 ^ P.m) =>
      (List.finRange Q).map fun q' => (x, (⟨h0, hh⟩ : Fin G.d), j', q'))
    Q (fun _ => by simp) (allBoolZModVecs (Nat.log 2 J)) j0 (by rw [hJlen]; exact hj0) q hq
  have hidx : (packPost2SubKeyList P x)[s]'(by rw [packPost2_subKeyList_length]; exact hs) =
      (packPost2SubKeyList P x)[h0 * (J * Q) + (j0 * Q + q)]'(by
        rw [← hs_eq, packPost2_subKeyList_length]; exact hs) := by
    congr 1
  rw [hidx]
  dsimp only [packPost2SubKeyList]
  refine g1.trans ?_
  simp only [List.getElem_finRange]
  refine g2.trans ?_
  simp only [List.getElem_map, List.getElem_finRange, allBoolZModVecs]
  rfl

def packPost2KeyIdx {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (k : P.Key) : ℕ :=
  (((eX.symm k.1).val * G.d + k.2.1.val) * lanePackJ (2 ^ P.m) +
    ((canonTagEquiv P.m).symm k.2.2.1).val) * lanePackQ (2 ^ P.m) + k.2.2.2.val

lemma packPost2_keyIdx_lt {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (k : P.Key) :
    packPost2KeyIdx P eX k < nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m) := by
  dsimp only [packPost2KeyIdx]
  have hx := (eX.symm k.1).isLt
  have hh := k.2.1.isLt
  have hj := ((canonTagEquiv P.m).symm k.2.2.1).isLt
  have hq := k.2.2.2.isLt
  have h1 : (eX.symm k.1).val * G.d + k.2.1.val < nX * G.d := by
    have := Nat.mul_le_mul_right G.d hx; nlinarith
  have h2 : ((eX.symm k.1).val * G.d + k.2.1.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm k.2.2.1).val < nX * G.d * lanePackJ (2 ^ P.m) := by
    have := Nat.mul_le_mul_right (lanePackJ (2 ^ P.m)) h1; nlinarith
  have := Nat.mul_le_mul_right (lanePackQ (2 ^ P.m)) h2
  nlinarith

lemma packPost2_keyIdx_inj {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) {k1 k2 : P.Key} (h : packPost2KeyIdx P eX k1 = packPost2KeyIdx P eX k2) :
    k1 = k2 := by
  rcases k1 with ⟨x1, h1, j1, q1⟩
  rcases k2 with ⟨x2, h2, j2, q2⟩
  dsimp only [packPost2KeyIdx] at h
  have hQp : 0 < lanePackQ (2 ^ P.m) := P.lanePackQ_pos
  have hJp : 0 < lanePackJ (2 ^ P.m) := packJ_pos P
  have hdp : 0 < G.d := packD_pos P
  have hq : q1.val = q2.val := by
    have := congrArg (· % lanePackQ (2 ^ P.m)) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q1.isLt,
      Nat.mod_eq_of_lt q2.isLt] using this
  have h' : ((eX.symm x1).val * G.d + h1.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm j1).val =
      ((eX.symm x2).val * G.d + h2.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm j2).val := by
    have := congrArg (· / lanePackQ (2 ^ P.m)) h
    rwa [Nat.mul_comm _ (lanePackQ _), Nat.mul_add_div hQp, Nat.div_eq_of_lt q1.isLt,
      Nat.add_zero, Nat.mul_comm _ (lanePackQ _), Nat.mul_add_div hQp,
      Nat.div_eq_of_lt q2.isLt, Nat.add_zero] at this
  have hj : ((canonTagEquiv P.m).symm j1).val = ((canonTagEquiv P.m).symm j2).val := by
    have := congrArg (· % lanePackJ (2 ^ P.m)) h'
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Fin.isLt _)] using this
  have h'' : (eX.symm x1).val * G.d + h1.val = (eX.symm x2).val * G.d + h2.val := by
    have := congrArg (· / lanePackJ (2 ^ P.m)) h'
    rwa [Nat.mul_comm _ (lanePackJ _), Nat.mul_add_div hJp, Nat.div_eq_of_lt (Fin.isLt _),
      Nat.add_zero, Nat.mul_comm _ (lanePackJ _), Nat.mul_add_div hJp,
      Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero] at this
  have hh : h1.val = h2.val := by
    have := congrArg (· % G.d) h''
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1.isLt,
      Nat.mod_eq_of_lt h2.isLt] using this
  have hx : (eX.symm x1).val = (eX.symm x2).val := by
    have := congrArg (· / G.d) h''
    rwa [Nat.mul_comm _ G.d, Nat.mul_add_div hdp, Nat.div_eq_of_lt h1.isLt, Nat.add_zero,
      Nat.mul_comm _ G.d, Nat.mul_add_div hdp, Nat.div_eq_of_lt h2.isLt, Nat.add_zero] at this
  exact Prod.ext (eX.symm.injective (Fin.ext hx))
    (Prod.ext (Fin.ext hh)
      (Prod.ext ((canonTagEquiv P.m).symm.injective (Fin.ext hj)) (Fin.ext hq)))

noncomputable def packPost2KindFilter {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) (l : List P.Key) : List P.Key :=
  letI := Classical.decEq P.NewBase
  l.filter fun k => decide ((packPost2KindHost P ℓ rk k).1 = v)

lemma packPost2_kindFilter_append {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) (l1 l2 : List P.Key) :
    packPost2KindFilter P ℓ rk v (l1 ++ l2) =
      packPost2KindFilter P ℓ rk v l1 ++ packPost2KindFilter P ℓ rk v l2 :=
  List.filter_append l1 l2

lemma packPost2_kindFilter_singleton_pos {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) (k : P.Key)
    (hk : (packPost2KindHost P ℓ rk k).1 = v) :
    packPost2KindFilter P ℓ rk v [k] = [k] := by
  simp [packPost2KindFilter, hk]

lemma packPost2_kindFilter_singleton_neg {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) (k : P.Key)
    (hk : (packPost2KindHost P ℓ rk k).1 ≠ v) :
    packPost2KindFilter P ℓ rk v [k] = [] := by
  simp [packPost2KindFilter, hk]

noncomputable def packPost2KindKeys {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) : List P.Key :=
  packPost2KindFilter P ℓ rk v (canonKeyCand P v.1)

private lemma pp2_canonRoleKeys_map {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (s : Fin 6) (v : P.NewBase) :
    (canonRoleKeys P ℓ s v).map Subtype.val =
      packPost2KindKeys P ℓ (packPost2RoleKind ℓ s) v := by
  have aux : ∀ l : List P.Key,
      (filterSubList l (fun k => canonRoleBase P ℓ k s) v).map Subtype.val =
        packPost2KindFilter P ℓ (packPost2RoleKind ℓ s) v l := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      have heq : canonRoleBase P ℓ k s = (packPost2KindHost P ℓ (packPost2RoleKind ℓ s) k).1 :=
        congrArg Prod.fst (packPost2_canonRoleHost_eq_kind P ℓ k s)
      have hcons : packPost2KindFilter P ℓ (packPost2RoleKind ℓ s) v (k :: ks) =
          packPost2KindFilter P ℓ (packPost2RoleKind ℓ s) v [k] ++
            packPost2KindFilter P ℓ (packPost2RoleKind ℓ s) v ks :=
        packPost2_kindFilter_append P ℓ (packPost2RoleKind ℓ s) v [k] ks
      rw [hcons]
      dsimp only [filterSubList, List.filterMap_cons]
      by_cases hk : canonRoleBase P ℓ k s = v
      · rw [dif_pos hk, packPost2_kindFilter_singleton_pos P ℓ _ v k (heq.symm.trans hk)]
        exact congrArg (k :: ·) ih
      · rw [dif_neg hk, packPost2_kindFilter_singleton_neg P ℓ _ v k (fun h => hk (heq.trans h))]
        exact ih
  exact aux (canonKeyCand P v.1)

private lemma pp2_kindKeys_nodup {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) : (packPost2KindKeys P ℓ rk v).Nodup :=
  (canonKeyCand_nodup P v.1).filter _

lemma packPost2_kindKeys_length {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) :
    (packPost2KindKeys P ℓ rk v).length = G.d * lanePackQ (2 ^ P.m) := by
  obtain ⟨s, rfl⟩ := pp2_roleKind_surj ℓ rk
  rw [← pp2_canonRoleKeys_map P ℓ s v, List.length_map, canonRoleKeys_length P hc ℓ s v]

private lemma pp2_kindKeys_mem {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    k ∈ packPost2KindKeys P ℓ rk (packPost2KindHost P ℓ rk k).1 := by
  obtain ⟨s, rfl⟩ := pp2_roleKind_surj ℓ rk
  have heq : canonRoleBase P ℓ k s = (packPost2KindHost P ℓ (packPost2RoleKind ℓ s) k).1 :=
    congrArg Prod.fst (packPost2_canonRoleHost_eq_kind P ℓ k s)
  rw [← pp2_canonRoleKeys_map P ℓ s, List.mem_map]
  exact ⟨⟨k, heq⟩, canonRoleKeys_mem P ℓ s _ ⟨k, heq⟩, rfl⟩

lemma packPost2_mem_canonKeyCand_of_kind {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    k ∈ canonKeyCand P (packPost2KindHost P ℓ rk k).1.1 :=
  List.mem_of_mem_filter (pp2_kindKeys_mem P ℓ rk k)

noncomputable def packPost2KindRank {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) : ℕ :=
  letI := Classical.decEq P.Key
  (packPost2KindKeys P ℓ rk (packPost2KindHost P ℓ rk k).1).idxOf k

private lemma pp2_kindRank_lt_len {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    packPost2KindRank P ℓ rk k <
      (packPost2KindKeys P ℓ rk (packPost2KindHost P ℓ rk k).1).length := by
  let _ : DecidableEq P.Key := Classical.decEq P.Key
  exact List.idxOf_lt_length_iff.mpr (pp2_kindKeys_mem P ℓ rk k)

lemma packPost2_kindRank_lt {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    packPost2KindRank P ℓ rk k < G.d * lanePackQ (2 ^ P.m) :=
  (pp2_kindRank_lt_len P ℓ rk k).trans_eq (packPost2_kindKeys_length P hc ℓ rk _)

private lemma pp2_kindKeys_getElem_rank {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (k : P.Key) :
    (packPost2KindKeys P ℓ rk (packPost2KindHost P ℓ rk k).1)[packPost2KindRank P ℓ rk k]'
      (pp2_kindRank_lt_len P ℓ rk k) = k := by
  let _ : DecidableEq P.Key := Classical.decEq P.Key
  exact List.getElem_idxOf (pp2_kindRank_lt_len P ℓ rk k)

lemma packPost2_kindRank_eq_of_prefix {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (rk : Fin 3) (v : P.NewBase) (pref : List P.Key) (k : P.Key)
    (hpre : pref ++ [k] <+: canonKeyCand P v.1) (hk : (packPost2KindHost P ℓ rk k).1 = v) :
    packPost2KindRank P ℓ rk k = (packPost2KindFilter P ℓ rk v pref).length ∧
      (packPost2KindFilter P ℓ rk v pref).length < (packPost2KindKeys P ℓ rk v).length := by
  obtain ⟨suf, hsuf⟩ := hpre
  have hkk : packPost2KindKeys P ℓ rk v =
      packPost2KindFilter P ℓ rk v pref ++ [k] ++ packPost2KindFilter P ℓ rk v suf := by
    dsimp only [packPost2KindKeys]
    rw [← hsuf, packPost2_kindFilter_append, packPost2_kindFilter_append,
      packPost2_kindFilter_singleton_pos P ℓ rk v k hk]
  set c := (packPost2KindFilter P ℓ rk v pref).length
  have hclt : c < (packPost2KindKeys P ℓ rk v).length := by
    rw [hkk, List.length_append, List.length_append, List.length_singleton]; omega
  have hget : (packPost2KindKeys P ℓ rk v)[c]'hclt = k := by
    simp only [hkk, List.append_assoc]
    rw [List.getElem_append_right (le_rfl : c ≤ c)]
    simp [c]
  refine ⟨?_, hclt⟩
  subst hk
  have hr := pp2_kindKeys_getElem_rank P ℓ rk k
  exact (List.Nodup.getElem_inj_iff (pp2_kindKeys_nodup P ℓ rk _)).mp (hr.trans hget.symm)

lemma packPost2_canonRoleKeys_getElem_rank {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (s : Fin 6) (k : P.Key) :
    let v := canonRoleBase P ℓ k s
    let rk := packPost2RoleKind ℓ s
    ∃ hr : packPost2KindRank P ℓ rk k < (canonRoleKeys P ℓ s v).length,
      (canonRoleKeys P ℓ s v)[packPost2KindRank P ℓ rk k]'hr = ⟨k, rfl⟩ := by
  intro v rk
  have hv : v = (packPost2KindHost P ℓ rk k).1 :=
    congrArg Prod.fst (packPost2_canonRoleHost_eq_kind P ℓ k s)
  have hmap := pp2_canonRoleKeys_map P ℓ s v
  have hlen : (canonRoleKeys P ℓ s v).length = (packPost2KindKeys P ℓ rk v).length := by
    rw [← hmap, List.length_map]
  have hr : packPost2KindRank P ℓ rk k < (canonRoleKeys P ℓ s v).length := by
    rw [hlen, hv]; exact pp2_kindRank_lt_len P ℓ rk k
  refine ⟨hr, Subtype.ext ?_⟩
  have hm : ((canonRoleKeys P ℓ s v).map Subtype.val)[packPost2KindRank P ℓ rk k]'
      (by rw [List.length_map]; exact hr) =
      ((canonRoleKeys P ℓ s v)[packPost2KindRank P ℓ rk k]'hr).1 := List.getElem_map _
  rw [← hm]
  simp only [hmap]
  have hg := pp2_kindKeys_getElem_rank P ℓ rk k
  simpa [hv] using hg

end PackPost2Pure

/-! ### §2: Bundled `MemStmt` Well-Formedness, Hoare Specs, and Atomic Helpers -/

section PackPost2MemHelpers

/-- Boolean check that all variable slots in an `HExpr` lie in `[32, 300)`. -/
def packPost2VarsIn300 : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => packPost2VarsIn300 e1 && packPost2VarsIn300 e2
  | .load e => packPost2VarsIn300 e
  | .descr e => packPost2VarsIn300 e

lemma packPost2_varsIn_of_bool {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, packPost2VarsIn300 e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [packPost2VarsIn300, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [packPost2VarsIn300, Bool.and_eq_true] at h
    exact ⟨packPost2_varsIn_of_bool h300 h.1, packPost2_varsIn_of_bool h300 h.2⟩
  | .load e, h => packPost2_varsIn_of_bool (e := e) h300 h
  | .descr e, h => packPost2_varsIn_of_bool (e := e) h300 h

/-- Bundled static well-formedness (`AllSlotsLt`, `maxConst < Bnd`, `NoStoreOut`). -/
def packPost2WF (Bnd : ℕ) (s : MemStmt) : Prop :=
  (∀ w, 32 ≤ 2 ^ w → 300 ≤ 2 ^ w → s.AllSlotsLt (2 ^ w)) ∧
  s.maxConst < Bnd ∧
  s.NoStoreOut = true

lemma packPost2WF_nop {Bnd : ℕ} (h0 : 0 < Bnd) : packPost2WF Bnd .nop :=
  ⟨fun _ _ _ => trivial, h0, rfl⟩

lemma packPost2WF_seq {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : packPost2WF Bnd s1) (h2 : packPost2WF Bnd s2) :
    packPost2WF Bnd (.seq s1 s2) :=
  ⟨fun w ha hb => ⟨h1.1 w ha hb, h2.1 w ha hb⟩,
   max_lt h1.2.1 h2.2.1,
   by simp [MemStmt.NoStoreOut, h1.2.2, h2.2.2]⟩

lemma packPost2WF_assign {Bnd dst : ℕ} {e : HExpr}
    (hd : dst < 300) (hsp : decide (e.depth ≤ 32) = true)
    (hv : packPost2VarsIn300 e = true) (hmc : e.maxConst < Bnd) :
    packPost2WF Bnd (hAssign dst e) :=
  ⟨fun w h32 h300 => hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h300) h32
      (of_decide_eq_true hsp) (packPost2_varsIn_of_bool h300 hv),
   by rwa [hAssign_maxConst],
   hAssign_noStoreOut dst e⟩

lemma packPost2WF_store {Bnd : ℕ} {a v : HExpr}
    (ha : decide (a.depth ≤ 32) = true) (hv : decide (1 + v.depth ≤ 32) = true)
    (hva : packPost2VarsIn300 a = true) (hvv : packPost2VarsIn300 v = true)
    (hma : a.maxConst < Bnd) (hmv : v.maxConst < Bnd) :
    packPost2WF Bnd (hStore a v) :=
  ⟨fun w h32 h300 => hStore_allSlotsLt w a v h32 (of_decide_eq_true ha)
      (of_decide_eq_true hv) (packPost2_varsIn_of_bool h300 hva)
      (packPost2_varsIn_of_bool h300 hvv),
   by rw [hStore_maxConst]; exact max_lt hma hmv,
   hStore_noStoreOut a v⟩

lemma packPost2WF_if0 {Bnd : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (he : decide (e.depth ≤ 32) = true) (hv : packPost2VarsIn300 e = true)
    (hme : e.maxConst < Bnd) (h1 : packPost2WF Bnd s1) (h2 : packPost2WF Bnd s2) :
    packPost2WF Bnd (hIfZero e s1 s2) :=
  ⟨fun w h32 h300 => hIfZero_allSlotsLt w e s1 s2 h32 (of_decide_eq_true he)
      (packPost2_varsIn_of_bool h300 hv) (h1.1 w h32 h300) (h2.1 w h32 h300),
   by rw [hIfZero_maxConst]; exact max_lt hme (max_lt h1.2.1 h2.2.1),
   hIfZero_noStoreOut e h1.2.2 h2.2.2⟩

lemma packPost2WF_for {Bnd idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : 32 ≤ idx ∧ idx < 300) (hb : bnd < 300)
    (dlo : decide (lo.depth ≤ 32) = true) (dhi : decide (hi.depth ≤ 32) = true)
    (vlo : packPost2VarsIn300 lo = true) (vhi : packPost2VarsIn300 hi = true)
    (h1 : 1 < Bnd) (mlo : lo.maxConst < Bnd) (mhi : hi.maxConst < Bnd)
    (hB : packPost2WF Bnd body) :
    packPost2WF Bnd (hForRange idx bnd lo hi body) :=
  ⟨fun w h32 h300 => hForRange_allSlotsLt w idx bnd lo hi body h32
      ⟨hi1.1, lt_of_lt_of_le hi1.2 h300⟩ (lt_of_lt_of_le hb h300)
      (of_decide_eq_true dlo) (of_decide_eq_true dhi)
      (packPost2_varsIn_of_bool h300 vlo) (packPost2_varsIn_of_bool h300 vhi)
      (hB.1 w h32 h300),
   by rw [hForRange_maxConst]; exact max_lt mlo (max_lt mhi (max_lt h1 hB.2.1)),
   hForRange_noStoreOut idx bnd lo hi hB.2.2⟩

lemma packPost2_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma packPost2_pow_split {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma packPost2_half_of_two_mul {w x : ℕ} (hw : 1 ≤ w) (h : 2 * x < 2 ^ w) :
    x < 2 ^ (w - 1) := by
  rw [packPost2_pow_split hw] at h; omega

lemma packPost2_notMem_300 {l : List ℕ} (hl : ∀ y ∈ l, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := hl x h; omega

lemma packPost2_notMem_sub {l1 l2 : List ℕ} (hs : l1 ⊆ l2) {x : ℕ} (hx : x ∉ l2) :
    x ∉ l1 := fun h => hx (hs h)

lemma packPost2_ne_of_notMem {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) :
    x ≠ d := fun h => hx (h ▸ hd)

lemma packPost2_fr_reg {w1 w2 : ℕ → ℕ} {p s : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ p → w2 a = w1 a) (hp : 300 ≤ p)
    (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (by omega)

lemma packPost2_fr_heap {w1 w2 : ℕ → ℕ} {d x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ d → w2 a = w1 a) (hd : d < 300) (hx : 300 ≤ x) :
    w2 x = w1 x :=
  hf x (by omega) (by omega)

lemma packPost2_fr_step {w0 w1 w2 : ℕ → ℕ} {cl : List ℕ} {d : ℕ}
    (h1 : ∀ a, 32 ≤ a → a ∉ cl → w1 a = w0 a)
    (h2 : ∀ a, 32 ≤ a → a ≠ d → w2 a = w1 a) (hd : d ∈ cl) :
    ∀ a, 32 ≤ a → a ∉ cl → w2 a = w0 a :=
  fun a ha hn => (h2 a ha (packPost2_ne_of_notMem hd hn)).trans (h1 a ha hn)

lemma packPost2_fr_step_rg {w0 w1 w2 : ℕ → ℕ} {cl : List ℕ} {P : ℕ → Prop} {d : ℕ}
    (h1 : ∀ a, 32 ≤ a → a ∉ cl → P a → w1 a = w0 a)
    (h2 : ∀ a, 32 ≤ a → a ≠ d → w2 a = w1 a) (hd : d ∈ cl) :
    ∀ a, 32 ≤ a → a ∉ cl → P a → w2 a = w0 a :=
  fun a ha hn hp => (h2 a ha (packPost2_ne_of_notMem hd hn)).trans (h1 a ha hn hp)

lemma packPost2_mul_add_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a * n + b < m * n := by
  have h : (a + 1) * n ≤ m * n := Nat.mul_le_mul_right n ha
  rw [Nat.add_mul, Nat.one_mul] at h; omega

lemma packPost2_stride_le {p s i n hi : ℕ} (hi_lt : i < n) (hend : p + s * n ≤ hi) :
    p + s * i + s ≤ hi := by
  have h : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi_lt
  rw [Nat.mul_add, Nat.mul_one] at h; omega

lemma packPost2_ge32 {p : ℕ} (h : 300 ≤ p) : 32 ≤ p := le_trans (by decide) h

lemma packPost2_ge_add {k a : ℕ} (h : k ≤ a) (b : ℕ) : k ≤ a + b :=
  le_trans h (Nat.le_add_right a b)

lemma packPost2_lt300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : s < p :=
  lt_of_lt_of_le hs hp

lemma packPost2_ne300 {s p : ℕ} (hs : s < 300) (hp : 300 ≤ p) : p ≠ s :=
  Nat.ne_of_gt (lt_of_lt_of_le hs hp)

lemma packPost2_le_of_add_le {a b c : ℕ} (h : a + b ≤ c) : a ≤ c :=
  le_trans (Nat.le_add_right a b) h

lemma packPost2_lt_of_add_lt {a b c : ℕ} (h : a + b < c) : a < c :=
  lt_of_le_of_lt (Nat.le_add_right a b) h

lemma packPost2_sub_lt {a b : ℕ} (h : a < b) (k : ℕ) : a - k < b :=
  lt_of_le_of_lt (Nat.sub_le a k) h

lemma packPost2_off_lt {p k s hi : ℕ} (hk : k < s) (h : p + s ≤ hi) : p + k < hi := by omega

lemma packPost2_off_lt_w {p k s mid hi : ℕ} (hk : k < s) (h1 : p + s ≤ mid)
    (h2 : mid < hi) : p + k < hi :=
  lt_trans (packPost2_off_lt hk h1) h2

lemma packPost2_stride_off_lt {p s i n k hi : ℕ} (hi_lt : i < n) (hk : k < s)
    (hend : p + s * n < hi) : p + s * i + k < hi :=
  packPost2_off_lt_w hk (packPost2_stride_le hi_lt le_rfl) hend

lemma packPost2_rg_sub {x lo hi a b : ℕ} (h1 : lo ≤ a) (h2 : b ≤ hi)
    (h : x < lo ∨ hi ≤ x) : x < a ∨ b ≤ x := by omega

lemma packPost2_rg_stride {x p s i n : ℕ} (hi : i < n)
    (h : x < p ∨ p + s * n ≤ x) : x < p + s * i ∨ p + s * i + s ≤ x :=
  packPost2_rg_sub (Nat.le_add_right _ _) (packPost2_stride_le hi le_rfl) h

lemma packPost2_fr_cl_heap {w1 w2 : ℕ → ℕ} {cl : List ℕ}
    (hf : ∀ a, 32 ≤ a → a ∉ cl → w2 a = w1 a) (hcl : ∀ y ∈ cl, y < 300)
    {x : ℕ} (hx : 300 ≤ x) : w2 x = w1 x :=
  hf x (packPost2_ge32 hx) (packPost2_notMem_300 hcl hx)

lemma packPost2_fr_cl_rg_heap {w1 w2 : ℕ → ℕ} {cl : List ℕ} {P : ℕ → Prop}
    (hf : ∀ a, 32 ≤ a → a ∉ cl → P a → w2 a = w1 a) (hcl : ∀ y ∈ cl, y < 300)
    {x : ℕ} (hx : 300 ≤ x) (hP : P x) : w2 x = w1 x :=
  hf x (packPost2_ge32 hx) (packPost2_notMem_300 hcl hx) hP

lemma packPost2_fr_cl_reg {w1 w2 : ℕ → ℕ} {cl : List ℕ} {lo hi : ℕ}
    (hf : ∀ a, 32 ≤ a → a ∉ cl → (a < lo ∨ hi ≤ a) → w2 a = w1 a)
    (hlo : 300 ≤ lo) {s : ℕ} (hs : 32 ≤ s ∧ s < 300) (hn : s ∉ cl) : w2 s = w1 s :=
  hf s hs.1 hn (Or.inl (lt_of_lt_of_le hs.2 hlo))

lemma packPost2_fr_rg_reg {w1 w2 : ℕ → ℕ} {lo hi s : ℕ}
    (hf : ∀ a, 32 ≤ a → (a < lo ∨ hi ≤ a) → w2 a = w1 a)
    (hlo : 300 ≤ lo) (hs : 32 ≤ s ∧ s < 300) : w2 s = w1 s :=
  hf s hs.1 (Or.inl (lt_of_lt_of_le hs.2 hlo))

lemma packPost2_fr2_heap {w1 w2 : ℕ → ℕ} {d1 d2 x : ℕ}
    (hf : ∀ a, 32 ≤ a → a ≠ d1 → a ≠ d2 → w2 a = w1 a)
    (h1 : d1 < 300) (h2 : d2 < 300) (hx : 300 ≤ x) : w2 x = w1 x :=
  hf x (packPost2_ge32 hx) (packPost2_ne300 h1 hx) (packPost2_ne300 h2 hx)

lemma packPost2_stride_disj {p s i j x : ℕ} (hne : i ≠ j)
    (h1 : p + s * i ≤ x) (h2 : x < p + s * i + s) :
    x < p + s * j ∨ p + s * j + s ≤ x := by
  rcases lt_or_gt_of_ne hne with h | h
  · left; exact lt_of_lt_of_le h2 (packPost2_stride_le h le_rfl)
  · right; exact le_trans (packPost2_stride_le h le_rfl) h1

lemma packPost2_bits_lt_w {m w : ℕ} (hbits : lanePackBits m < w) :
    m < w ∧ m + 2 < w ∧ 2 * m + 2 < w ∧ packPost2JLog m < w := by
  dsimp only [lanePackBits, packPost2JLog] at hbits ⊢; omega

/-- Output-preserving, fuel-bounded Hoare postcondition for `MemStmt`. -/
def packPost2Spec (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (cost : ℕ)
    (wm : ℕ → ℕ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∀ om rem, cost ≤ rem →
    ∃ wm' rem',
      evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ Q wm'

/-- Single-cell update relation on working-memory addresses `≥ 32`. -/
def packPost2Upd (wm wm' : ℕ → ℕ) (dst val : ℕ) : Prop :=
  wm' dst = val ∧ ∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a

lemma packPost2_spec_mono {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {c1 c2 : ℕ}
    {wm : ℕ → ℕ} {Q1 Q2 : (ℕ → ℕ) → Prop} (hc : c1 ≤ c2)
    (h : packPost2Spec w R A u Dc s c1 wm Q1) (hQ : ∀ wm', Q1 wm' → Q2 wm') :
    packPost2Spec w R A u Dc s c2 wm Q2 := by
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hlt, hq⟩ := h om rem (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hlt, hQ wm' hq⟩

lemma packPost2_spec_cost {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {c1 c2 : ℕ}
    {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop} (hc : c1 ≤ c2)
    (h : packPost2Spec w R A u Dc s c1 wm Q) :
    packPost2Spec w R A u Dc s c2 wm Q :=
  packPost2_spec_mono hc h fun _ hq => hq

lemma packPost2_evV {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma pp2_xor_eq_zero {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := congrArg (fun x => x.testBit k) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hk
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  · rintro rfl; exact Nat.xor_self a

lemma packPost2_spec_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) {c : ℕ} {Q : (ℕ → ℕ) → Prop} (hQ : Q wm) :
    packPost2Spec w R A u Dc .nop c wm Q :=
  fun _ rem _ => ⟨wm, rem, by rw [evalMemStmt], Nat.sub_le _ _, hwm, hQ⟩

lemma packPost2_spec_seq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {s1 s2 : MemStmt} {c1 c2 : ℕ} {wm : ℕ → ℕ} {Q1 Q2 : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : packPost2Spec w R A u Dc s1 c1 wm Q1)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → Q1 wm1 → packPost2Spec w R A u Dc s2 c2 wm1 Q2) :
    packPost2Spec w R A u Dc (.seq s1 s2) (c1 + c2) wm Q2 := by
  intro om rem hrem
  obtain ⟨wm1, rem1, he1, hr1, hw1, hq1⟩ := h1 om rem (by omega)
  obtain ⟨wm2, rem2, he2, hr2, hw2, hq2⟩ := h2 wm1 hw1 hq1 om rem1 (by omega)
  exact ⟨wm2, rem2, hMemStmt_seq_eq hw hwm he1 he2, by omega, hw2, hq2⟩

lemma packPost2_spec_seq_le {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {s1 s2 : MemStmt} {c1 c2 c : ℕ} {wm : ℕ → ℕ} {Q1 Q2 : (ℕ → ℕ) → Prop}
    (hc : c1 + c2 ≤ c) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : packPost2Spec w R A u Dc s1 c1 wm Q1)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → Q1 wm1 → packPost2Spec w R A u Dc s2 c2 wm1 Q2) :
    packPost2Spec w R A u Dc (.seq s1 s2) c wm Q2 :=
  packPost2_spec_cost hc (packPost2_spec_seq hw hwm h1 h2)

lemma packPost2_spec_if0 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {e : HExpr} {sT sE : MemStmt} {ce c val : ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hce : hExprCost w e + 24 ≤ ce)
    (hT : val = 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sT c wm1 Q)
    (hE : val ≠ 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sE c wm1 Q) :
    packPost2Spec w R A u Dc (hIfZero e sT sE) (ce + c) wm Q := by
  intro om rem hrem
  obtain ⟨wm1, rem1, heq, hr1, hw1, hfr1⟩ :=
    hRun_hIfZero (u := u) (sThen := sT) (sElse := sE) (om := om) (rem := rem)
      (by omega) hd hv hwm hl hev (by omega)
  by_cases hv0 : val = 0
  · obtain ⟨wm2, rem2, he2, hr2, hw2, hq2⟩ := hT hv0 wm1 hw1 hfr1 om rem1 (by omega)
    rw [if_pos hv0] at heq
    exact ⟨wm2, rem2, heq.trans he2, by omega, hw2, hq2⟩
  · obtain ⟨wm2, rem2, he2, hr2, hw2, hq2⟩ := hE hv0 wm1 hw1 hfr1 om rem1 (by omega)
    rw [if_neg hv0] at heq
    exact ⟨wm2, rem2, heq.trans he2, by omega, hw2, hq2⟩

lemma packPost2_spec_if0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s : ℕ) (hs : 32 ≤ s ∧ s < 300) {sT sE : MemStmt} {c val : ℕ}
    {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop} (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = val)
    (hT : val = 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sT c wm1 Q)
    (hE : val ≠ 0 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sE c wm1 Q) :
    packPost2Spec w R A u Dc (hIfZero (eV s) sT sE) (60 + c) wm Q := by
  have h512 := packPost2_512 hw
  exact packPost2_spec_if0 hw hwm (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ trivial
    (by rw [evalHExpr_var, hv]) (by dsimp only [hExprCost]; omega) hT hE

lemma packPost2_spec_ifEq_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s1 s2 : ℕ) (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300)
    {sT sE : MemStmt} {c v1 v2 : ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s1 = v1) (h2 : wm s2 = v2)
    (hT : v1 = v2 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sT c wm1 Q)
    (hE : v1 ≠ v2 → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sE c wm1 Q) :
    packPost2Spec w R A u Dc (hIfZero (eXor (eV s1) (eV s2)) sT sE) (150 + c) wm Q := by
  have h512 := packPost2_512 hw
  exact packPost2_spec_if0 hw hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_xor (by rw [evalHExpr_var, h1]) (by rw [evalHExpr_var, h2]))
    (by dsimp only [hExprCost]; omega)
    (fun h => hT (pp2_xor_eq_zero.mp h)) (fun h => hE (mt pp2_xor_eq_zero.mpr h))

lemma packPost2_spec_ifEq_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s k : ℕ) (hs : 32 ≤ s ∧ s < 300) (hk : k < 2 ^ w)
    {sT sE : MemStmt} {c v : ℕ} {wm : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : wm s = v)
    (hT : v = k → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sT c wm1 Q)
    (hE : v ≠ k → ∀ wm1, (∀ a, wm1 a < 2 ^ w) → (∀ a, 32 ≤ a → wm1 a = wm a) →
      packPost2Spec w R A u Dc sE c wm1 Q) :
    packPost2Spec w R A u Dc (hIfZero (eXor (eV s) (eC k)) sT sE) (150 + c) wm Q := by
  have h512 := packPost2_512 hw
  exact packPost2_spec_if0 hw hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_xor (by rw [evalHExpr_var, h1]) (evalHExpr_const hk))
    (by dsimp only [hExprCost]; omega)
    (fun h => hT (pp2_xor_eq_zero.mp h)) (fun h => hE (mt pp2_xor_eq_zero.mpr h))

private lemma pp2_while_for {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 2 ^ w) (hbnd : 32 ≤ bnd) (hne : idx ≠ bnd)
    (body : MemStmt) (stepC hi : ℕ) (hhi : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ i w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w2 a = w1 a) →
      Inv i w1 → Inv i w2)
    (hStep : ∀ i, i < hi → ∀ wi, (∀ a, wi a < 2 ^ w) → wi idx = i → wi bnd = hi →
      Inv i wi → packPost2Spec w R A u Dc body stepC wi
        (fun wi' => wi' idx = i ∧ wi' bnd = hi ∧ Inv (i + 1) wi')) :
    ∀ (n i : ℕ), i + n = hi → ∀ wm, (∀ a, wm a < 2 ^ w) →
      wm idx = i → wm bnd = hi → Inv i wm →
      packPost2Spec w R A u Dc
        (.whileLt idx bnd (.seq body (hAssign idx (.bin .add (.var idx) (.const 1)))))
        (n * (stepC + 200) + 36) wm (Inv hi)
  | 0, i, hin, wm, hwm, hwi, hwb, hI => by
    have heq : i = hi := by omega
    subst heq
    intro om rem hrem
    refine ⟨wm, rem - 36, ?_, by omega, hwm, hI⟩
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
  | n + 1, i, hin, wm, hwm, hwi, hwb, hI => by
    intro om rem hrem
    have hlt : i < hi := by omega
    have hmul : (n + 1) * (stepC + 200) = n * (stepC + 200) + (stepC + 200) := by ring
    obtain ⟨w1, r1, e1, hr1, hw1, hi1, hb1, hI1⟩ :=
      hStep i hlt wm hwm hwi hwb hI om (rem - 36) (by omega)
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have heinc : evalHExpr w R A Dc w1 (eAdd (eV idx) (eC 1)) = some (i + 1) :=
      evalHExpr_add (by rw [evalHExpr_var, hi1]) (evalHExpr_const h1w) (by omega)
    obtain ⟨w2, r2, e2, hr2, hw2, hi2, hf2⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := idx)
        (e := eAdd (eV idx) (eC 1)) (om := om) (rem := r1) hw
        (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hw1 ⟨trivial, trivial⟩ heinc
        (by dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hr2
    have hb2 : w2 bnd = hi := (hf2 bnd hbnd hne.symm).trans hb1
    have hI2 : Inv (i + 1) w2 :=
      hInv_fr (i + 1) w1 w2 (fun a ha hni _ => hf2 a ha hni) hI1
    have hr1_le := (evalMemStmt_props w R A u Dc hw (rem - 36) body wm om w1 om r1 e1 hwm).1
    have hr2_le := (evalMemStmt_props w R A u Dc hw r1 _ w1 om w2 om r2 e2 hw1).1
    have hseq := hMemStmt_seq_eq hw hwm e1 e2
    obtain ⟨w3, r3, e3, hr3, hw3, hI3⟩ :=
      pp2_while_for hw idx bnd hidx hbnd hne body stepC hi hhi Inv hInv_fr hStep
        n (i + 1) (by omega) w2 hw2 hi2 hb2 hI2 om (r2 - 30) (by omega)
    refine ⟨w3, r3, ?_, by omega, hw3, hI3⟩
    rw [evalMemStmt, dif_neg (by omega), if_pos (by omega), hseq]
    dsimp only
    rw [dif_neg (by omega), e3]

lemma packPost2_spec_for {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) {loE hiE : HExpr} {body : MemStmt} {cInit stepC lo hi : ℕ}
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_e : evalHExpr w R A Dc wm loE = some lo)
    (hhi_e : ∀ w1, (∀ a, 32 ≤ a → a ≠ idx → w1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc w1 ∧ evalHExpr w R A Dc w1 hiE = some hi)
    (hle : lo ≤ hi) (hhi : hi < 2 ^ w)
    (hcI : hExprCost w loE + hExprCost w hiE + 84 ≤ cInit)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ i w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w2 a = w1 a) →
      Inv i w1 → Inv i w2)
    (hInv0 : Inv lo wm)
    (hStep : ∀ i, lo ≤ i → i < hi → ∀ wi, (∀ a, wi a < 2 ^ w) →
      wi idx = i → wi bnd = hi → Inv i wi →
      packPost2Spec w R A u Dc body stepC wi
        (fun wi' => wi' idx = i ∧ wi' bnd = hi ∧ Inv (i + 1) wi')) :
    packPost2Spec w R A u Dc (hForRange idx bnd loE hiE body)
      (cInit + (hi - lo) * (stepC + 200)) wm (Inv hi) := by
  have h512 := packPost2_512 hw
  have hw1 : 1 ≤ w := by omega
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hw1', hv1, hf1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := idx) (e := loE)
      (om := om) (rem := rem) hw1 hlo_d hlo_v hwm hlo_l hlo_e (by omega)
  obtain ⟨hhl, hhe⟩ := hhi_e w1 hf1
  obtain ⟨w2, r2, e2, hr2, hw2', hv2, hf2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := bnd) (e := hiE)
      (om := om) (rem := r1) hw1 hhi_d hhi_v hw1' hhl hhe (by omega)
  have hi2 : w2 idx = lo := (hf2 idx hidx.1 hne).trans hv1
  have hI2 : Inv lo w2 :=
    hInv_fr lo wm w2 (fun a ha hni hnb => (hf2 a ha hnb).trans (hf1 a ha hni)) hInv0
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun i wm' => lo ≤ i ∧ Inv i wm'
  obtain ⟨w3, r3, e3, hr3, hw3', hI3⟩ :=
    pp2_while_for hw1 idx bnd ⟨hidx.1, by omega⟩ hbnd.1 hne body stepC hi hhi Inv'
      (fun i a b h ⟨hli, hIa⟩ => ⟨hli, hInv_fr i a b h hIa⟩)
      (fun i hlt wi hwi hxi hbi ⟨hli, hIi⟩ =>
        packPost2_spec_mono le_rfl (hStep i hli hlt wi hwi hxi hbi hIi)
          fun _ ⟨a, b, c⟩ => ⟨a, b, by omega, c⟩)
      (hi - lo) lo (by omega) w2 hw2' hi2 hv2 ⟨le_rfl, hI2⟩ om r2 (by omega)
  exact ⟨w3, r3, hMemStmt_seq_eq hw1 hwm e1 (hMemStmt_seq_eq hw1 hw1' e2 e3),
    by omega, hw3', hI3.2⟩

lemma packPost2_spec_for0_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hi : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hne : idx ≠ bnd) {body : MemStmt} {stepC : ℕ} {wm : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hhi : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ i w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w2 a = w1 a) →
      Inv i w1 → Inv i w2)
    (hInv0 : Inv 0 wm)
    (hStep : ∀ i, i < hi → ∀ wi, (∀ a, wi a < 2 ^ w) → wi idx = i → wi bnd = hi →
      Inv i wi → packPost2Spec w R A u Dc body stepC wi
        (fun wi' => wi' idx = i ∧ wi' bnd = hi ∧ Inv (i + 1) wi')) :
    packPost2Spec w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body)
      (150 + hi * (stepC + 200)) wm (Inv hi) := by
  simpa using packPost2_spec_for hw idx bnd hidx hbnd hne (loE := eC 0) (hiE := eC hi)
    (cInit := 150) (lo := 0) (hi := hi) hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    trivial trivial trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun _ _ => ⟨trivial, evalHExpr_const hhi⟩) (Nat.zero_le _) hhi
    (by dsimp only [hExprCost]; omega) Inv hInv_fr hInv0
    (fun i _ => hStep i)

lemma packPost2_spec_for0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) (hidx : 32 ≤ idx ∧ idx < 300) (hbnd : 32 ≤ bnd ∧ bnd < 300)
    (hhiS : 32 ≤ hiS ∧ hiS < 300) (hne : idx ≠ bnd) (hneS : hiS ≠ idx)
    {body : MemStmt} {stepC hi : ℕ} {wm : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hhi_eq : wm hiS = hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ i w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w2 a = w1 a) →
      Inv i w1 → Inv i w2)
    (hInv0 : Inv 0 wm)
    (hStep : ∀ i, i < hi → ∀ wi, (∀ a, wi a < 2 ^ w) → wi idx = i → wi bnd = hi →
      Inv i wi → packPost2Spec w R A u Dc body stepC wi
        (fun wi' => wi' idx = i ∧ wi' bnd = hi ∧ Inv (i + 1) wi')) :
    packPost2Spec w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body)
      (150 + hi * (stepC + 200)) wm (Inv hi) := by
  have h512 := packPost2_512 hw
  have hhi : hi < 2 ^ w := hhi_eq ▸ hwm hiS
  simpa using packPost2_spec_for hw idx bnd hidx hbnd hne (loE := eC 0) (hiE := eV hiS)
    (cInit := 150) (lo := 0) (hi := hi) hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    trivial ⟨hhiS.1, by omega⟩ trivial (evalHExpr_const (Nat.two_pow_pos w))
    (fun w1 hf => ⟨trivial, by rw [evalHExpr_var, hf hiS hhiS.1 hneS, hhi_eq]⟩)
    (Nat.zero_le _) hhi (by dsimp only [hExprCost]; omega) Inv hInv_fr hInv0
    (fun i _ => hStep i)

lemma packPost2_spec_assign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) (e : HExpr) (cost : ℕ) {wm : ℕ → ℕ} {val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ cost) :
    packPost2Spec w R A u Dc (hAssign dst e) cost wm (fun wm' => packPost2Upd wm wm' dst val) := by
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hlt, hval, hfr⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (by omega) hsp hv hwm hl hev (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hlt, hval, hfr⟩

lemma packPost2_spec_store {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (aE vE : HExpr) (cost : ℕ) {wm : ℕ → ℕ} {addr val : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (h1 : aE.depth ≤ 32) (h2 : 1 + vE.depth ≤ 32)
    (hv1 : aE.VarsIn 32 (2 ^ w)) (hv2 : vE.VarsIn 32 (2 ^ w))
    (hl1 : aE.LoadsGe 32 w R A Dc wm) (hl2 : vE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm aE = some addr)
    (he2 : evalHExpr w R A Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ cost) :
    packPost2Spec w R A u Dc (hStore aE vE) cost wm (fun wm' => packPost2Upd wm wm' addr val) := by
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hlt, hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := aE) (valE := vE)
      (om := om) (rem := rem) (by omega) h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hlt, hval, hfr⟩

lemma packPost2_aC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst c : ℕ) {wm : ℕ → ℕ}
    (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eC c)) 60 wm (fun w' => packPost2Upd wm w' dst c) :=
  packPost2_spec_assign hw dst (eC c) 60 hwm (by simp [HExpr.depth]) trivial trivial
    (evalHExpr_const hc) (by dsimp only [hExprCost]; omega)

lemma packPost2_aV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {v : ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = v) :
    packPost2Spec w R A u Dc (hAssign dst (eV s)) 60 wm (fun w' => packPost2Upd wm w' dst v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst (eV s) 60 hwm (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ trivial
    (by rw [evalHExpr_var, hv]) (by dsimp only [hExprCost]; omega)

lemma packPost2_aAddC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hlt : a + c < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a + c)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aAddV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a + b)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hb]) hlt)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aSubC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hle : c ≤ a) :
    packPost2Spec w R A u Dc (hAssign dst (eSub (eV s) (eC c))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a - c)) := by
  have h512 := packPost2_512 hw
  have haw : a < 2 ^ w := ha ▸ hwm s
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_sub (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) haw (by omega) hle)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aXorV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) :
    packPost2Spec w R A u Dc (hAssign dst (eXor (eV s1) (eV s2))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a ^^^ b)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_xor (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hb]))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aXorC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eXor (eV s) (eC c))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a ^^^ c)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_xor (by rw [evalHExpr_var, ha]) (evalHExpr_const hc))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aAndC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hc : c < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAnd (eV s) (eC c))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a &&& c)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_band (by rw [evalHExpr_var, ha]) (evalHExpr_const hc))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aAndV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b) :
    packPost2Spec w R A u Dc (hAssign dst (eAnd (eV s1) (eV s2))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a &&& b)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_band (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hb]))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aShlC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s k : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hk : k < w) (hlt : a * 2 ^ k < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eShl (eV s) (eC k))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a * 2 ^ k)) := by
  have h512 := packPost2_512 hw
  have hkw : k < 2 ^ w := lt_trans hk Nat.lt_two_pow_self
  have he := evalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (packPost2_evV ha) (evalHExpr_const hkw) hk
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt] at he
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ he (by dsimp only [hExprCost]; omega)

lemma packPost2_aShlV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a k : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hk0 : wm s2 = k)
    (hk : k < w) (hlt : a * 2 ^ k < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a * 2 ^ k)) := by
  have h512 := packPost2_512 hw
  have he := evalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (packPost2_evV ha) (packPost2_evV hk0) hk
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt] at he
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩ he
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aShrC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s k : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hk : k < w) :
    packPost2Spec w R A u Dc (hAssign dst (eShr (eV s) (eC k))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a >>> k)) := by
  have h512 := packPost2_512 hw
  have hkw : k < 2 ^ w := lt_trans hk Nat.lt_two_pow_self
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_shr (by rw [evalHExpr_var, ha]) (evalHExpr_const hkw) hk (ha ▸ hwm s))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aShrV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a k : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hk0 : wm s2 = k) (hk : k < w) :
    packPost2Spec w R A u Dc (hAssign dst (eShr (eV s1) (eV s2))) 150 wm
      (fun w' => packPost2Upd wm w' dst (a >>> k)) := by
  have h512 := packPost2_512 hw
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_shr (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hk0]) hk (ha ▸ hwm s1))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aShrAnd {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s k msk : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hk : k < w) (hm : msk < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAnd (eShr (eV s) (eC k)) (eC msk))) 200 wm
      (fun w' => packPost2Upd wm w' dst ((a >>> k) &&& msk)) := by
  have h512 := packPost2_512 hw
  have hkw : k < 2 ^ w := lt_trans hk Nat.lt_two_pow_self
  exact packPost2_spec_assign hw dst _ 200 hwm (by simp [HExpr.depth])
    ⟨⟨⟨hs.1, by omega⟩, trivial⟩, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (evalHExpr_band
      (evalHExpr_shr (by rw [evalHExpr_var, ha]) (evalHExpr_const hkw) hk (ha ▸ hwm s))
      (evalHExpr_const hm))
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aShlAdd {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 k s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hk : k < w) (hlt : a * 2 ^ k + b < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAdd (eShl (eV s1) (eC k)) (eV s2))) 200 wm
      (fun w' => packPost2Upd wm w' dst (a * 2 ^ k + b)) := by
  have h512 := packPost2_512 hw
  have hkw : k < 2 ^ w := lt_trans hk Nat.lt_two_pow_self
  have hsh := evalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (packPost2_evV ha) (evalHExpr_const hkw) hk
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at hsh
  exact packPost2_spec_assign hw dst _ 200 hwm (by simp [HExpr.depth])
    ⟨⟨⟨hs1.1, by omega⟩, trivial⟩, ⟨hs2.1, by omega⟩⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (evalHExpr_add hsh (by rw [evalHExpr_var, hb]) hlt)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aMulC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hch : c < 2 ^ (w - 1)) (hlt : a * c < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eMul (eV s) (eC c))) (100 * w + 200) wm
      (fun w' => packPost2Upd wm w' dst (a * c)) := by
  have h512 := packPost2_512 hw
  have hcw : c < 2 ^ w := by rw [packPost2_pow_split (by omega : 1 ≤ w)]; omega
  exact packPost2_spec_assign hw dst _ (100 * w + 200) hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mul (by rw [evalHExpr_var, ha]) (evalHExpr_const hcw) hlt hch)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aMulV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hbh : b < 2 ^ (w - 1)) (hlt : a * b < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eMul (eV s1) (eV s2))) (100 * w + 200) wm
      (fun w' => packPost2Upd wm w' dst (a * b)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ (100 * w + 200) hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_mul (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hb]) hlt hbh)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aAddMulC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst bS iS c : ℕ)
    (hbS : 32 ≤ bS ∧ bS < 300) (hiS : 32 ≤ iS ∧ iS < 300) {wm : ℕ → ℕ} {b i : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (hb : wm bS = b) (hi : wm iS = i)
    (hch : c < 2 ^ (w - 1)) (hlt : b + c * i < 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eAdd (eV bS) (eMul (eV iS) (eC c))))
      (100 * w + 300) wm (fun w' => packPost2Upd wm w' dst (b + c * i)) := by
  have h512 := packPost2_512 hw
  have hcw : c < 2 ^ w := by rw [packPost2_pow_split (by omega : 1 ≤ w)]; omega
  have hm : evalHExpr w R A Dc wm (eMul (eV iS) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (by rw [evalHExpr_var, hi]) (evalHExpr_const hcw)
      (by rw [Nat.mul_comm]; omega) hch
  exact packPost2_spec_assign hw dst _ (100 * w + 300) hwm (by simp [HExpr.depth])
    ⟨⟨hbS.1, by omega⟩, ⟨⟨hiS.1, by omega⟩, trivial⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (by rw [evalHExpr_var, hb]) hm hlt)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aDivC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hah : a < 2 ^ (w - 1)) (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eDiv (eV s) (eC c))) (100 * w + 200) wm
      (fun w' => packPost2Upd wm w' dst (a / c)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ (100 * w + 200) hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_div (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aModC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hah : a < 2 ^ (w - 1)) (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    packPost2Spec w R A u Dc (hAssign dst (eMod (eV s) (eC c))) (100 * w + 200) wm
      (fun w' => packPost2Upd wm w' dst (a % c)) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ (100 * w + 200) hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mod (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aLoadV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a v : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) :
    packPost2Spec w R A u Dc (hAssign dst (eLoad (eV s))) 100 wm
      (fun w' => packPost2Upd wm w' dst v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_assign hw dst _ 100 hwm (by simp [HExpr.depth])
    ⟨hs.1, by omega⟩ ⟨trivial, a, by rw [evalHExpr_var, ha], ha32⟩
    (by rw [evalHExpr_load (by rw [evalHExpr_var, ha]), hm])
    (by dsimp only [hExprCost]; omega)

lemma packPost2_aLoadAddC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    (hs : 32 ≤ s ∧ s < 300) {wm : ℕ → ℕ} {a v : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    packPost2Spec w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) 150 wm
      (fun w' => packPost2Upd wm w' dst v) := by
  have h512 := packPost2_512 hw
  have he := evalHExpr_add (R := R) (A := A) (Dc := Dc)
    (packPost2_evV ha) (evalHExpr_const (by omega)) hlt
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨⟨trivial, trivial⟩, a + c, he, by omega⟩
    (by rw [evalHExpr_load he, hm]) (by dsimp only [hExprCost]; omega)

lemma packPost2_aLoadAddV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    (hs1 : 32 ≤ s1 ∧ s1 < 300) (hs2 : 32 ≤ s2 ∧ s2 < 300) {wm : ℕ → ℕ} {a b v : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (ha32 : 32 ≤ a) (hlt : a + b < 2 ^ w) (hm : wm (a + b) = v) :
    packPost2Spec w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) 150 wm
      (fun w' => packPost2Upd wm w' dst v) := by
  have h512 := packPost2_512 hw
  have he := evalHExpr_add (R := R) (A := A) (Dc := Dc)
    (packPost2_evV ha) (packPost2_evV hb) hlt
  exact packPost2_spec_assign hw dst _ 150 hwm (by simp [HExpr.depth])
    ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨⟨trivial, trivial⟩, a + b, he, by omega⟩
    (by rw [evalHExpr_load he, hm]) (by dsimp only [hExprCost]; omega)

lemma packPost2_sVV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS vS : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) (hv : 32 ≤ vS ∧ vS < 300) {wm : ℕ → ℕ} {a v : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm pS = a) (hv0 : wm vS = v) :
    packPost2Spec w R A u Dc (hStore (eV pS) (eV vS)) 100 wm
      (fun w' => packPost2Upd wm w' a v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 100 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ ⟨hv.1, by omega⟩ trivial trivial
    (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hv0])
    (by dsimp only [hExprCost]; omega)

lemma packPost2_sVC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS c : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) {wm : ℕ → ℕ} {a : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm pS = a) (hc : c < 2 ^ w) :
    packPost2Spec w R A u Dc (hStore (eV pS) (eC c)) 100 wm
      (fun w' => packPost2Upd wm w' a c) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 100 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨hp.1, by omega⟩ trivial trivial trivial
    (by rw [evalHExpr_var, ha]) (evalHExpr_const hc)
    (by dsimp only [hExprCost]; omega)

lemma packPost2_sAddCV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS c vS : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) (hv : 32 ≤ vS ∧ vS < 300) {wm : ℕ → ℕ} {a v : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm pS = a) (hlt : a + c < 2 ^ w) (hv0 : wm vS = v) :
    packPost2Spec w R A u Dc (hStore (eAdd (eV pS) (eC c)) (eV vS)) 150 wm
      (fun w' => packPost2Upd wm w' (a + c) v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 150 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, trivial⟩ ⟨hv.1, by omega⟩ ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) hlt)
    (by rw [evalHExpr_var, hv0]) (by dsimp only [hExprCost]; omega)

lemma packPost2_sAddCC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS c v : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) {wm : ℕ → ℕ} {a : ℕ}
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm pS = a) (hlt : a + c < 2 ^ w) (hvw : v < 2 ^ w) :
    packPost2Spec w R A u Dc (hStore (eAdd (eV pS) (eC c)) (eC v)) 150 wm
      (fun w' => packPost2Upd wm w' (a + c) v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 150 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, trivial⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (evalHExpr_const (by omega)) hlt)
    (evalHExpr_const hvw) (by dsimp only [hExprCost]; omega)

lemma packPost2_sAddVV {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS iS vS : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) (hi : 32 ≤ iS ∧ iS < 300) (hv : 32 ≤ vS ∧ vS < 300)
    {wm : ℕ → ℕ} {a i v : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm pS = a) (hi0 : wm iS = i) (hlt : a + i < 2 ^ w) (hv0 : wm vS = v) :
    packPost2Spec w R A u Dc (hStore (eAdd (eV pS) (eV iS)) (eV vS)) 150 wm
      (fun w' => packPost2Upd wm w' (a + i) v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 150 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, ⟨hi.1, by omega⟩⟩ ⟨hv.1, by omega⟩ ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hi0]) hlt)
    (by rw [evalHExpr_var, hv0]) (by dsimp only [hExprCost]; omega)

lemma packPost2_sAddVC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (pS iS v : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) (hi : 32 ≤ iS ∧ iS < 300)
    {wm : ℕ → ℕ} {a i : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm pS = a) (hi0 : wm iS = i) (hlt : a + i < 2 ^ w) (hvw : v < 2 ^ w) :
    packPost2Spec w R A u Dc (hStore (eAdd (eV pS) (eV iS)) (eC v)) 150 wm
      (fun w' => packPost2Upd wm w' (a + i) v) :=
  have h512 := packPost2_512 hw
  packPost2_spec_store hw _ _ 150 hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨⟨hp.1, by omega⟩, ⟨hi.1, by omega⟩⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (by rw [evalHExpr_var, ha]) (by rw [evalHExpr_var, hi0]) hlt)
    (evalHExpr_const hvw) (by dsimp only [hExprCost]; omega)

/-- Computes `dst := baseS + 6 * (ixS * 2 ^ sh + hS)` using shifts and adds only. -/
def packPost2HSetEntry (baseS sh dst ixS hS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dst (eAdd (eShl (eV ixS) (eC sh)) (eV hS)),
      hAssign dst (eAdd (eV baseS) (eAdd (eShl (eV dst) (eC 2)) (eShl (eV dst) (eC 1)))) ]

lemma packPost2HSetEntry_wf {Bnd baseS sh dst ixS hS : ℕ}
    (hb : 32 ≤ baseS ∧ baseS < 300) (hd : 32 ≤ dst ∧ dst < 300)
    (hix : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300)
    (h2 : 2 < Bnd) (hsh : sh < Bnd) :
    packPost2WF Bnd (packPost2HSetEntry baseS sh dst ixS hS) := by
  refine packPost2WF_seq ?_ ?_
  · exact packPost2WF_assign hd.2 rfl (by simp [packPost2VarsIn300, hix, hh])
      (by simp only [HExpr.maxConst]; omega)
  · exact packPost2WF_assign hd.2 rfl (by simp [packPost2VarsIn300, hb, hd])
      (by simp only [HExpr.maxConst]; omega)

lemma packPost2HSetEntry_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (baseS sh dst ixS hS : ℕ)
    (hb : 32 ≤ baseS ∧ baseS < 300) (hd : 32 ≤ dst ∧ dst < 300)
    (hix : 32 ≤ ixS ∧ ixS < 300) (hh : 32 ≤ hS ∧ hS < 300) (hne : baseS ≠ dst)
    {wm : ℕ → ℕ} {base ix hv : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hbv : wm baseS = base) (hixv : wm ixS = ix) (hhv : wm hS = hv)
    (hsh : sh < w) (hlt : base + 6 * (ix * 2 ^ sh + hv) < 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HSetEntry baseS sh dst ixS hS) 550 wm
      (fun w' => packPost2Upd wm w' dst (base + 6 * (ix * 2 ^ sh + hv))) := by
  have h512 := packPost2_512 hw
  set t := ix * 2 ^ sh + hv
  refine packPost2_spec_seq_le (by omega) (show 200 + 350 ≤ 550 by omega) hwm
    (packPost2_aShlAdd hw dst ixS sh hS hix hh hwm hixv hhv hsh (by omega)) ?_
  intro w1 hw1 ⟨hv1, hf1⟩
  have hb1 : w1 baseS = base := (hf1 baseS hb.1 hne).trans hbv
  have hs2 := evalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (packPost2_evV hv1) (evalHExpr_const (show 2 < 2 ^ w by omega)) (by omega)
  have hs1 := evalHExpr_shl (R := R) (A := A) (Dc := Dc)
    (packPost2_evV hv1) (evalHExpr_const (show 1 < 2 ^ w by omega)) (by omega)
  rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ 2 = 4 by rfl, Nat.mod_eq_of_lt (by omega)] at hs2
  rw [Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt (by omega)] at hs1
  have h6 : t * 4 + t * 2 = 6 * t := by omega
  have he := evalHExpr_add (packPost2_evV hb1)
    (evalHExpr_add hs2 hs1 (by omega)) (by omega)
  rw [h6] at he
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_assign hw dst _ 350 hw1 (by simp [HExpr.depth])
      ⟨⟨hb.1, by omega⟩, ⟨⟨⟨hd.1, by omega⟩, trivial⟩, ⟨⟨hd.1, by omega⟩, trivial⟩⟩⟩
      ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩ he
      (by dsimp only [hExprCost]; omega)) ?_
  intro w2 ⟨hv2, hf2⟩
  exact ⟨hv2, fun a ha hnd => (hf2 a ha hnd).trans (hf1 a ha hnd)⟩

/-- Stores three register values at `pS + off`, `pS + off + 1`, `pS + off + 2`. -/
def packPost2HStore3Off (pS off v0 v1 v2 : ℕ) : MemStmt :=
  mSeqList
    [ hStore (eAdd (eV pS) (eC off)) (eV v0),
      hStore (eAdd (eV pS) (eC (off + 1))) (eV v1),
      hStore (eAdd (eV pS) (eC (off + 2))) (eV v2) ]

lemma packPost2HStore3Off_wf {Bnd pS off v0 v1 v2 : ℕ}
    (hp : 32 ≤ pS ∧ pS < 300) (h0 : 32 ≤ v0 ∧ v0 < 300)
    (h1 : 32 ≤ v1 ∧ v1 < 300) (h2 : 32 ≤ v2 ∧ v2 < 300) (ho : off + 2 < Bnd) :
    packPost2WF Bnd (packPost2HStore3Off pS off v0 v1 v2) :=
  packPost2WF_seq
    (packPost2WF_store rfl rfl (by simp [packPost2VarsIn300, hp])
      (by simp [packPost2VarsIn300, h0]) (by simp only [HExpr.maxConst]; omega)
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_store rfl rfl (by simp [packPost2VarsIn300, hp])
        (by simp [packPost2VarsIn300, h1]) (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_store rfl rfl (by simp [packPost2VarsIn300, hp])
        (by simp [packPost2VarsIn300, h2]) (by simp only [HExpr.maxConst]; omega)
        (by simp only [HExpr.maxConst]; omega)))

lemma packPost2HStore3Off_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (pS off v0 v1 v2 : ℕ)
    (hp : 32 ≤ pS ∧ pS < 300) (h0 : 32 ≤ v0 ∧ v0 < 300)
    (h1 : 32 ≤ v1 ∧ v1 < 300) (h2 : 32 ≤ v2 ∧ v2 < 300)
    {wm : ℕ → ℕ} {p x0 x1 x2 : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hpv : wm pS = p) (hx0 : wm v0 = x0) (hx1 : wm v1 = x1) (hx2 : wm v2 = x2)
    (hp300 : 300 ≤ p) (hlt : p + off + 2 < 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HStore3Off pS off v0 v1 v2) 450 wm
      (fun w' => w' (p + off) = x0 ∧ w' (p + off + 1) = x1 ∧ w' (p + off + 2) = x2 ∧
        ∀ a, 32 ≤ a → (a < p + off ∨ p + off + 3 ≤ a) → w' a = wm a) := by
  refine packPost2_spec_seq_le (by omega) (show 150 + (150 + 150) ≤ 450 by omega) hwm
    (packPost2_sAddCV hw pS off v0 hp h0 hwm hpv (by omega) hx0) ?_
  intro w1 hw1 ⟨hs0, hf1⟩
  refine packPost2_spec_seq (by omega) hw1
    (packPost2_sAddCV hw pS (off + 1) v1 hp h1 hw1
      ((packPost2_fr_reg hf1 (by omega) hp).trans hpv) (by omega)
      ((packPost2_fr_reg hf1 (by omega) h1).trans hx1)) ?_
  intro w2 hw2 ⟨hs1, hf2⟩
  refine packPost2_spec_mono le_rfl
    (packPost2_sAddCV hw pS (off + 2) v2 hp h2 hw2
      ((packPost2_fr_reg hf2 (by omega) hp).trans
        ((packPost2_fr_reg hf1 (by omega) hp).trans hpv)) (by omega)
      ((packPost2_fr_reg hf2 (by omega) h2).trans
        ((packPost2_fr_reg hf1 (by omega) h2).trans hx2))) ?_
  intro w3 ⟨hs2, hf3⟩
  refine ⟨?_, ?_, ?_, fun a ha hrg => ?_⟩
  · exact (hf3 _ (by omega) (by omega)).trans ((hf2 _ (by omega) (by omega)).trans hs0)
  · have := (hf3 (p + (off + 1)) (by omega) (by omega)).trans hs1
    rwa [← Nat.add_assoc] at this
  · rwa [← Nat.add_assoc] at hs2
  · exact (hf3 a ha (by omega)).trans ((hf2 a ha (by omega)).trans (hf1 a ha (by omega)))

/-- Stores `v0, v1` at `pS, pS + 1`. -/
def packPost2HStore2 (pS v0 v1 : ℕ) : MemStmt :=
  mSeqList [hStore (eV pS) (eV v0), hStore (eAdd (eV pS) (eC 1)) (eV v1)]

lemma packPost2HStore2_wf {Bnd pS v0 v1 : ℕ}
    (hp : 32 ≤ pS ∧ pS < 300) (h0 : 32 ≤ v0 ∧ v0 < 300) (h1 : 32 ≤ v1 ∧ v1 < 300)
    (h1B : 1 < Bnd) : packPost2WF Bnd (packPost2HStore2 pS v0 v1) :=
  packPost2WF_seq
    (packPost2WF_store rfl rfl (by simp [packPost2VarsIn300, hp])
      (by simp [packPost2VarsIn300, h0]) (by simp only [HExpr.maxConst]; omega)
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_store rfl rfl (by simp [packPost2VarsIn300, hp])
      (by simp [packPost2VarsIn300, h1]) (by simp only [HExpr.maxConst]; omega)
      (by simp only [HExpr.maxConst]; omega))

lemma packPost2HStore2_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (pS v0 v1 : ℕ) (hp : 32 ≤ pS ∧ pS < 300) (h0 : 32 ≤ v0 ∧ v0 < 300)
    (h1 : 32 ≤ v1 ∧ v1 < 300) {wm : ℕ → ℕ} {p x0 x1 : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hpv : wm pS = p) (hx0 : wm v0 = x0) (hx1 : wm v1 = x1)
    (hp300 : 300 ≤ p) (hlt : p + 1 < 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HStore2 pS v0 v1) 250 wm
      (fun w' => w' p = x0 ∧ w' (p + 1) = x1 ∧
        ∀ a, 32 ≤ a → (a < p ∨ p + 2 ≤ a) → w' a = wm a) := by
  refine packPost2_spec_seq_le (by omega) (show 100 + 150 ≤ 250 by omega) hwm
    (packPost2_sVV hw pS v0 hp h0 hwm hpv hx0) ?_
  intro w1 hw1 ⟨hs0, hf1⟩
  refine packPost2_spec_mono le_rfl
    (packPost2_sAddCV hw pS 1 v1 hp h1 hw1
      ((packPost2_fr_reg hf1 hp300 hp).trans hpv) hlt
      ((packPost2_fr_reg hf1 hp300 h1).trans hx1)) ?_
  intro w2 ⟨hs1, hf2⟩
  exact ⟨(hf2 p (by omega) (by omega)).trans hs0, hs1,
    fun a ha hrg => (hf2 a ha (by omega)).trans (hf1 a ha (by omega))⟩

/-- Computes `dstS := parity_k (aS &&& uS)` using scratch `dvAcc2, dvScore0, dvScore1`. -/
def packPost2HDot (k aS uS dstS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvAcc2 (eAnd (eV aS) (eV uS)),
      hAssign dstS (eC 0),
      hForRange dvScore0 dvScore1 (eC 0) (eC k)
        (mSeqList
          [ hAssign dstS (eXor (eV dstS) (eAnd (eV dvAcc2) (eC 1))),
            hAssign dvAcc2 (eShr (eV dvAcc2) (eC 1)) ]) ]

lemma packPost2HDot_wf {Bnd k aS uS dstS : ℕ}
    (ha : 32 ≤ aS ∧ aS < 300) (hu : 32 ≤ uS ∧ uS < 300) (hd : 32 ≤ dstS ∧ dstS < 300)
    (h1 : 1 < Bnd) (hk : k < Bnd) : packPost2WF Bnd (packPost2HDot k aS uS dstS) :=
  packPost2WF_seq
    (packPost2WF_assign (by decide) rfl (by simp [packPost2VarsIn300, ha, hu])
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign hd.2 rfl rfl (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
        (by simp only [HExpr.maxConst]; omega) (by simpa [HExpr.maxConst] using hk)
        (packPost2WF_seq
          (packPost2WF_assign hd.2 rfl
            (by simp [packPost2VarsIn300, hd, dvAcc2])
            (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)))))

private lemma pp2_hDot_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (k aS uS dstS : ℕ) (ha : 32 ≤ aS ∧ aS < 300) (hu : 32 ≤ uS ∧ uS < 300)
    (hd : 32 ≤ dstS ∧ dstS < 300)
    (hd_ne : dstS ∉ ([dvAcc2, dvScore0, dvScore1] : List ℕ))
    {wm : ℕ → ℕ} {av uv : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hav : wm aS = av) (huv : wm uS = uv) (hk : k < 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HDot k aS uS dstS) (400 + 600 * k) wm
      (fun w' => w' dstS = pp2_parity k (av &&& uv) ∧
        ∀ x, 32 ≤ x → x ∉ ([dstS, dvAcc2, dvScore0, dvScore1] : List ℕ) → w' x = wm x) := by
  have h512 := packPost2_512 hw
  have hda : dstS ≠ dvAcc2 := fun h => hd_ne (by simp [h])
  have hd0 : dstS ≠ dvScore0 := fun h => hd_ne (by simp [h])
  have hd1 : dstS ≠ dvScore1 := fun h => hd_ne (by simp [h])
  set x0 := av &&& uv
  let cl : List ℕ := [dstS, dvAcc2, dvScore0, dvScore1]
  refine packPost2_spec_seq_le (by omega)
    (show 150 + (60 + (150 + k * (350 + 200))) ≤ 400 + 600 * k by omega) hwm
    (packPost2_aAndV hw dvAcc2 aS uS ha hu hwm hav huv) ?_
  intro w1 hw1 ⟨hv1, hf1⟩
  refine packPost2_spec_seq (by omega) hw1
    (packPost2_aC hw dstS 0 hw1 (Nat.two_pow_pos w)) ?_
  intro w2 hw2 ⟨hv2, hf2⟩
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    wi dstS = pp2_parity i x0 ∧ wi dvAcc2 = x0 >>> i ∧
    ∀ x, 32 ≤ x → x ∉ cl → wi x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvScore0 dvScore1 k (by decide) (by decide) (by decide)
      (stepC := 350) hw2 hk Inv ?_ ?_ ?_) ?_
  · intro i a b hfr ⟨h1, h2, h3⟩
    refine ⟨(hfr dstS hd.1 hd0 hd1).trans h1,
      (hfr dvAcc2 (by decide) (by decide) (by decide)).trans h2,
      fun x hx hn => (hfr x hx (fun h => hn (by simp [cl, h]))
        (fun h => hn (by simp [cl, h]))).trans (h3 x hx hn)⟩
  · refine ⟨hv2, by simpa using (hf2 dvAcc2 (by decide) hda.symm).trans hv1,
      fun x hx hn => (hf2 x hx (fun h => hn (by simp [cl, h]))).trans
        (hf1 x hx (fun h => hn (by simp [cl, h])))⟩
  · intro i _ wi hwi hxi hbi ⟨h1, h2, h3⟩
    have he1 := evalHExpr_xor (R := R) (A := A) (Dc := Dc)
      (packPost2_evV h1)
      (evalHExpr_band (packPost2_evV h2) (evalHExpr_const (show 1 < 2 ^ w by omega)))
    refine packPost2_spec_seq_le (by omega) (show 200 + 150 ≤ 350 by omega) hwi
      (packPost2_spec_assign hw dstS _ 200 hwi (by simp [HExpr.depth])
        ⟨⟨hd.1, by omega⟩, ⟨⟨by decide, by dsimp [dvAcc2]; omega⟩, trivial⟩⟩
        ⟨trivial, ⟨trivial, trivial⟩⟩ he1 (by dsimp only [hExprCost]; omega)) ?_
    intro wa hwa ⟨hva, hfa⟩
    have hacc_a : wa dvAcc2 = x0 >>> i := (hfa dvAcc2 (by decide) hda.symm).trans h2
    refine packPost2_spec_mono le_rfl
      (packPost2_aShrC hw dvAcc2 dvAcc2 1 (by decide) hwa hacc_a (by omega)) ?_
    intro wb ⟨hvb, hfb⟩
    have hsh : (x0 >>> i) >>> 1 = x0 >>> (i + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, pow_one, ← pow_succ]
    refine ⟨(hfb dvScore0 (by decide) (by decide)).trans
        ((hfa dvScore0 (by decide) hd0.symm).trans hxi),
      (hfb dvScore1 (by decide) (by decide)).trans
        ((hfa dvScore1 (by decide) hd1.symm).trans hbi),
      (hfb dstS hd.1 hda).trans hva,
      hvb.trans hsh,
      fun x hx hn => (hfb x hx (fun h => hn (by simp [cl, h]))).trans
        ((hfa x hx (fun h => hn (by simp [cl, h]))).trans (h3 x hx hn))⟩
  · intro w' ⟨h1, _, h3⟩; exact ⟨h1, h3⟩

end PackPost2MemHelpers

/-! ### §3: Shared `roleTbl` and `rankTbl` Builder (`packPost2HBuildRoleRank`) -/

section PackPost2RoleRank

/-- Memory invariant for the precomputed `roleTbl` (`9` words per `(ix, h₀, q)`). -/
def packPost2RoleTblMem (wm : ℕ → ℕ) (roleP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (ℓ : Bool) : Prop :=
  ∀ (ix : Fin nX) (h₀ : Fin G.d) (q : Fin (lanePackQ (2 ^ P.m))) (rk : Fin 3),
    let base := roleP + 9 * ((ix.val * G.d + h₀.val) * lanePackQ (2 ^ P.m) + q.val) + 3 * rk.val
    let tr := packPost2RoleTriple P eX ℓ rk (eX ix) h₀ q
    wm base = tr.1 ∧ wm (base + 1) = tr.2.1 ∧ wm (base + 2) = tr.2.2

/-- Memory invariant for the precomputed `rankTbl` (`3` words per piece key). -/
def packPost2RankTblMem (wm : ℕ → ℕ) (rankP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (ℓ : Bool) : Prop :=
  ∀ (k : P.Key) (rk : Fin 3),
    wm (rankP + 3 * packPost2KeyIdx P eX k + rk.val) = packPost2KindRank P ℓ rk k

lemma packPost2RoleTblMem_frame {wm wm' : ℕ → ℕ} {roleP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool}
    (hR : packPost2RoleTblMem wm roleP P eX ℓ)
    (hfr : ∀ x, roleP ≤ x → x < roleP + 9 * (nX * (G.d * lanePackQ (2 ^ P.m))) →
      wm' x = wm x) :
    packPost2RoleTblMem wm' roleP P eX ℓ := by
  intro ix h₀ q rk
  have h1 := packPost2_mul_add_lt ix.isLt h₀.isLt
  have h2 := packPost2_mul_add_lt h1 q.isLt
  rw [Nat.mul_assoc] at h2
  have hst := packPost2_stride_le (p := roleP) (s := 9) h2 le_rfl
  have hrk := rk.isLt
  obtain ⟨r0, r1, r2⟩ := hR ix h₀ q rk
  exact ⟨(hfr _ (by omega) (by omega)).trans r0,
    (hfr _ (by omega) (by omega)).trans r1,
    (hfr _ (by omega) (by omega)).trans r2⟩

lemma packPost2RankTblMem_frame {wm wm' : ℕ → ℕ} {rankP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool}
    (hR : packPost2RankTblMem wm rankP P eX ℓ)
    (hfr : ∀ x, rankP ≤ x →
      x < rankP + 3 * (nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m))) →
      wm' x = wm x) :
    packPost2RankTblMem wm' rankP P eX ℓ := by
  intro k rk
  have hk : packPost2KeyIdx P eX k <
      nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) := by
    have := packPost2_keyIdx_lt P eX k
    rwa [show nX * G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m) =
      nX * (G.d * lanePackJ (2 ^ P.m) * lanePackQ (2 ^ P.m)) by ring] at this
  have hst := packPost2_stride_le (p := rankP) (s := 3) hk le_rfl
  have hrk := rk.isLt
  exact (hfr _ (by omega) (by omega)).trans (hR k rk)

private lemma pp2_col_word_eq {wm : ℕ → ℕ} {colP phiP : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colP phiP cf hd hL) (i : Fin cf.nX) :
    wm (colP + i.val) = vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.eX i)) := by
  rw [packColorMem_col_eq hPC i]
  exact (vecToNat_natToVec_of_lt (packColorMem_col_lt hPC i)).symm

private lemma pp2_phi_word_eq {wm : ℕ → ℕ} {colP phiP : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colP phiP cf hd hL) (i : Fin cf.nX) :
    wm (phiP + i.val) =
      ((canonTagEquiv m).symm ((canonPackSetup cf.G hd hL cf.eX).phi (cf.eX i))).val := by
  rw [packColorMem_phi_eq hPC i, Equiv.symm_apply_apply]

/-! #### §3.1: Per-Vertex `canonCDList` Buffer (`packPost2HBuildCdBuf`) -/

private def pp2_cdBufOK (wm : ℕ → ℕ) (cdP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (ls : List (P.CDAt x)) : Prop :=
  ∀ (k : ℕ) (hk : k < ls.length),
    wm (cdP + 2 * k) = pp2_cdMode P x (ls[k]'hk) ∧
    wm (cdP + 2 * k + 1) = pp2_cdSlot P x (ls[k]'hk)

private lemma pp2_cdBufOK_frame {w1 w2 : ℕ → ℕ} {cdP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {x : G.X} {ls : List (P.CDAt x)}
    (h : pp2_cdBufOK w1 cdP P x ls)
    (hfr : ∀ a, cdP ≤ a → a < cdP + 2 * ls.length → w2 a = w1 a) :
    pp2_cdBufOK w2 cdP P x ls := fun k hk =>
  ⟨(hfr _ (by omega) (by omega)).trans (h k hk).1,
   (hfr _ (by omega) (by omega)).trans (h k hk).2⟩

private lemma pp2_cdBufOK_snoc {w1 w2 : ℕ → ℕ} {cdP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {x : G.X} {ls : List (P.CDAt x)} {c : P.CDAt x}
    (h : pp2_cdBufOK w1 cdP P x ls)
    (h0 : w2 (cdP + 2 * ls.length) = pp2_cdMode P x c)
    (h1 : w2 (cdP + 2 * ls.length + 1) = pp2_cdSlot P x c)
    (hfr : ∀ a, cdP ≤ a → a < cdP + 2 * ls.length → w2 a = w1 a) :
    pp2_cdBufOK w2 cdP P x (ls ++ [c]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < ls.length
  · simp only [List.getElem_append_left hlt]
    exact ⟨(hfr _ (by omega) (by omega)).trans (h k hlt).1,
      (hfr _ (by omega) (by omega)).trans (h k hlt).2⟩
  · have heq : k = ls.length := by omega
    subst heq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨h0, h1⟩

private noncomputable def pp2_cdOutPref {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (ui : ℕ) : List (P.CDAt x) :=
  let us : List (P.ThinU x) :=
    ((List.finRange (2 ^ (P.m + 2))).take ui).filterMap fun uf =>
      let uv := natToVec (P.m + 2) uf.val
      if h : LanePackSetup.dot (P.col x) uv = 0 then some ⟨uv, h⟩ else none
  us.flatMap fun U => (List.finRange G.d).map fun h' => Sum.inl (U, h')

private noncomputable def pp2_cdInUPref {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h' : Fin G.d) (ui : ℕ) : List (P.CDAt x) :=
  (((List.finRange (2 ^ (P.m + 2))).take ui).filterMap fun uf =>
    let uv := natToVec (P.m + 2) uf.val
    if h : LanePackSetup.dot (P.col x) uv = 0 ∧
        LanePackSetup.dot (P.col (G.inBase x h').1)
          (uv + (P.displParts (G.inBase x h')).1) = 1
    then some (⟨uv, h⟩ : P.InU x h') else none).map fun U => Sum.inr ⟨h', U⟩

private noncomputable def pp2_cdInPref {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (hi : ℕ) : List (P.CDAt x) :=
  ((List.finRange G.d).take hi).flatMap fun h' =>
    (canonInUList P x h').map fun U => Sum.inr ⟨h', U⟩

private lemma pp2_cdOutPref_full {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    pp2_cdOutPref P x (2 ^ (P.m + 2)) =
      (canonThinUList P x).flatMap fun U =>
        (List.finRange G.d).map fun h' => Sum.inl (U, h') := by
  dsimp only [pp2_cdOutPref, canonThinUList, allBoolZModVecs]
  rw [List.take_of_length_le (by rw [List.length_finRange]), List.filterMap_map]
  rfl

private lemma pp2_cdInUPref_full {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h' : Fin G.d) :
    pp2_cdInUPref P x h' (2 ^ (P.m + 2)) =
      (canonInUList P x h').map fun U => Sum.inr ⟨h', U⟩ := by
  dsimp only [pp2_cdInUPref, canonInUList, allBoolZModVecs]
  rw [List.take_of_length_le (by rw [List.length_finRange]), List.filterMap_map]
  rfl

private lemma pp2_cdOutPref_succ {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (ui : ℕ) (hui : ui < 2 ^ (P.m + 2)) :
    pp2_cdOutPref P x (ui + 1) = pp2_cdOutPref P x ui ++
      if h : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) ui) = 0 then
        (List.finRange G.d).map fun h' => Sum.inl (⟨natToVec (P.m + 2) ui, h⟩, h')
      else [] := by
  have ht : (List.finRange (2 ^ (P.m + 2))).take (ui + 1) =
      (List.finRange (2 ^ (P.m + 2))).take ui ++ [⟨ui, hui⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hui)]
    simp
  dsimp only [pp2_cdOutPref]
  rw [ht, List.filterMap_append, List.flatMap_append]
  congr 1
  by_cases h : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) ui) = 0 <;>
    simp [h]

private lemma pp2_cdOutPref_len_le {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X)
    (ui : ℕ) : (pp2_cdOutPref P x ui).length ≤ lanePackQ (2 ^ P.m) := by
  have hsub : (pp2_cdOutPref P x ui).length ≤ (pp2_cdOutPref P x (2 ^ (P.m + 2))).length := by
    have hsp := (List.take_append_drop ui (List.finRange (2 ^ (P.m + 2)))).symm
    have ht : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (P.m + 2)) =
        List.finRange (2 ^ (P.m + 2)) :=
      List.take_of_length_le (by rw [List.length_finRange])
    dsimp only [pp2_cdOutPref]
    conv_rhs => rw [ht, hsp, List.filterMap_append, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have hfull : (pp2_cdOutPref P x (2 ^ (P.m + 2))).length ≤ (canonCDList P x).length := by
    rw [pp2_cdOutPref_full, canonCDList, List.length_append]
    exact Nat.le_add_right _ _
  exact (hsub.trans hfull).trans_eq (canonCDList_length P x)

private lemma pp2_cdInUPref_succ {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h' : Fin G.d) (ui : ℕ) (hui : ui < 2 ^ (P.m + 2)) :
    pp2_cdInUPref P x h' (ui + 1) = pp2_cdInUPref P x h' ui ++
      if h : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) ui) = 0 ∧
          LanePackSetup.dot (P.col (G.inBase x h').1)
            (natToVec (P.m + 2) ui + (P.displParts (G.inBase x h')).1) = 1 then
        [Sum.inr ⟨h', ⟨natToVec (P.m + 2) ui, h⟩⟩]
      else [] := by
  have ht : (List.finRange (2 ^ (P.m + 2))).take (ui + 1) =
      (List.finRange (2 ^ (P.m + 2))).take ui ++ [⟨ui, hui⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hui)]
    simp
  dsimp only [pp2_cdInUPref]
  rw [ht, List.filterMap_append, List.map_append]
  congr 1
  by_cases h : LanePackSetup.dot (P.col x) (natToVec (P.m + 2) ui) = 0 ∧
      LanePackSetup.dot (P.col (G.inBase x h').1)
        (natToVec (P.m + 2) ui + (P.displParts (G.inBase x h')).1) = 1 <;>
    simp [h]

private lemma pp2_cdInUPref_len_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h' : Fin G.d) (ui : ℕ) :
    (pp2_cdInUPref P x h' ui).length ≤ (canonInUList P x h').length := by
  have hsp := (List.take_append_drop ui (List.finRange (2 ^ (P.m + 2)))).symm
  have h1 : (pp2_cdInUPref P x h' ui).length ≤
      (pp2_cdInUPref P x h' (2 ^ (P.m + 2))).length := by
    have ht : (List.finRange (2 ^ (P.m + 2))).take (2 ^ (P.m + 2)) =
        List.finRange (2 ^ (P.m + 2)) :=
      List.take_of_length_le (by rw [List.length_finRange])
    dsimp only [pp2_cdInUPref]
    conv_rhs => rw [ht, hsp, List.filterMap_append, List.map_append, List.length_append]
    exact Nat.le_add_right _ _
  exact h1.trans_eq (by rw [pp2_cdInUPref_full, List.length_map])

private lemma pp2_cdInPref_len_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (hi : ℕ) :
    (pp2_cdOutPref P x (2 ^ (P.m + 2))).length + (pp2_cdInPref P x hi).length ≤
      lanePackQ (2 ^ P.m) := by
  have hsp := (List.take_append_drop hi (List.finRange G.d)).symm
  have h1 : (pp2_cdInPref P x hi).length ≤
      ((List.finRange G.d).flatMap fun h' =>
        (canonInUList P x h').map fun U =>
          (Sum.inr ⟨h', U⟩ : P.CDAt x)).length := by
    dsimp only [pp2_cdInPref]
    conv_rhs => rw [hsp, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have h2 : (pp2_cdOutPref P x (2 ^ (P.m + 2))).length +
      ((List.finRange G.d).flatMap fun h' =>
        (canonInUList P x h').map fun U =>
          (Sum.inr ⟨h', U⟩ : P.CDAt x)).length = (canonCDList P x).length := by
    rw [pp2_cdOutPref_full, canonCDList, List.length_append]
  rw [← canonCDList_length P x, ← h2]
  exact Nat.add_le_add_left h1 _

/-- Appends `(modeS, slotS)` to `cdBuf` (at `dvOpsDst`) at index `dvAcc1`, incrementing it. -/
def packPost2HCdPush (modeS slotS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp4 (eAdd (eShl (eV dvAcc1) (eC 1)) (eV dvOpsDst)),
      packPost2HStore2 dvTmp4 modeS slotS,
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]

/-- One `(u, h')` outgoing step of `packPost2HBuildCdBuf`. -/
def packPost2HCdOutStep (m : ℕ) : MemStmt :=
  mSeqList
    [ packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvQ,
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign dvTmp3 (eAnd (eV dvTmp3) (eC (2 ^ (m + 2) - 1))),
      hAssign dvTmp3 (eXor (eV dvJ) (eV dvTmp3)),
      hAssign dvTmp2 (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp2))),
      packPost2HDot (m + 2) dvTmp2 dvTmp3 dvTmp1,
      packPost2HCdPush dvTmp1 dvQ ]

/-- Outgoing half of `packPost2HBuildCdBuf`. -/
def packPost2HCdOut (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (m + 2)))
    (mSeqList
      [ packPost2HDot (m + 2) dvTmp8 dvJ dvTmp1,
        hIfZero (eV dvTmp1)
          (hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m)) (packPost2HCdOutStep m))
          .nop ])

/-- One `(h', u)` incoming step of `packPost2HBuildCdBuf`. -/
def packPost2HCdInStep (m : ℕ) : MemStmt :=
  mSeqList
    [ packPost2HDot (m + 2) dvTmp8 dvQ dvTmp1,
      hIfZero (eV dvTmp1)
        (mSeqList
          [ hAssign dvTmp3 (eXor (eV dvQ) (eV dvTmp7)),
            packPost2HDot (m + 2) dvTmp6 dvTmp3 dvTmp2,
            hIfZero (eV dvTmp2) .nop
              (mSeqList [hAssign dvTmp1 (eC 2), packPost2HCdPush dvTmp1 dvJ]) ])
        .nop ]

/-- Incoming half of `packPost2HBuildCdBuf`. -/
def packPost2HCdIn (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
    (mSeqList
      [ packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvJ,
        hAssign dvTmp6 (eLoad (eAdd (eV dvTmp1) (eC 3))),
        hAssign dvTmp7 (eLoad (eAdd (eV dvTmp1) (eC 5))),
        hAssign dvTmp6 (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp6))),
        hAssign dvTmp7 (eAnd (eV dvTmp7) (eC (2 ^ (m + 2) - 1))),
        hForRange dvQ dvQBnd (eC 0) (eC (2 ^ (m + 2))) (packPost2HCdInStep m) ])

/-- Populates `cdBuf[0..2*Q)` (at `dvOpsDst`) with `(mode, h')` for `canonCDList P (eX dvI)`. -/
def packPost2HBuildCdBuf (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 (eLoad (eAdd (eV dvColArrPtr) (eV dvI))),
      hAssign dvAcc1 (eC 0),
      packPost2HCdOut m,
      packPost2HCdIn m ]

private lemma pp2_hCdPush_wf {Bnd mS sS : ℕ}
    (hm : 32 ≤ mS ∧ mS < 300) (hs : 32 ≤ sS ∧ sS < 300) (h1 : 1 < Bnd) :
    packPost2WF Bnd (packPost2HCdPush mS sS) :=
  packPost2WF_seq
    (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2HStore2_wf (by decide) hm hs h1)
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)))

private lemma pp2_hBuildCdBuf_wf {Bnd m : ℕ} (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packPost2HBuildCdBuf m) := by
  have hp := packPost2_param_bounds m
  have hm_lt : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hOS : packPost2WF Bnd (packPost2HCdOutStep m) :=
    packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
      h2 (by omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2HDot_wf (by decide) (by decide) (by decide) h1 (by omega))
      (pp2_hCdPush_wf (by decide) (by decide) h1)))))))
  have hO : packPost2WF Bnd (packPost2HCdOut m) :=
    packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_seq (packPost2HDot_wf (by decide) (by decide) (by decide) h1 (by omega))
        (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
          (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
            (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) hOS)
          (packPost2WF_nop (by omega))))
  have hIS : packPost2WF Bnd (packPost2HCdInStep m) :=
    packPost2WF_seq (packPost2HDot_wf (by decide) (by decide) (by decide) h1 (by omega))
      (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
        (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
          (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_seq (packPost2HDot_wf (by decide) (by decide) (by decide) h1 (by omega))
          (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
            (packPost2WF_nop (by omega))
            (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
              (by simp only [HExpr.maxConst]; omega))
              (pp2_hCdPush_wf (by decide) (by decide) h1)))))
        (packPost2WF_nop (by omega)))
  have hI : packPost2WF Bnd (packPost2HCdIn m) :=
    packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
      (packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
        h2 (by omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
        (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
        (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
        (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
        (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
          (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega) hIS))))))
  exact packPost2WF_seq
    (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq hO hI))

private def pp2_cdStepClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAcc1, dvAcc2, dvScore0, dvScore1]

private def pp2_cdOutClobs : List ℕ :=
  [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4,
   dvAcc1, dvAcc2, dvScore0, dvScore1]

private def pp2_cdInClobs : List ℕ :=
  [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp6, dvTmp7,
   dvAcc1, dvAcc2, dvScore0, dvScore1]

private def pp2_cdBufClobs : List ℕ :=
  [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp6, dvTmp7, dvTmp8,
   dvAcc1, dvAcc2, dvScore0, dvScore1]

private def pp2_cdOutStepCost (m : ℕ) : ℕ := 2250 + 600 * (m + 2)
private def pp2_cdOutCost (m : ℕ) : ℕ :=
  150 + 2 ^ (m + 2) * ((400 + 600 * (m + 2)) + 60 +
    (150 + 2 ^ m * (pp2_cdOutStepCost m + 200)) + 200)
private def pp2_cdInStepCost (m : ℕ) : ℕ := 1730 + 1200 * (m + 2)
private def pp2_cdInCost (m : ℕ) : ℕ :=
  150 + 2 ^ m * (1150 + (150 + 2 ^ (m + 2) * (pp2_cdInStepCost m + 200)) + 200)
private def pp2_cdBufCost (m : ℕ) : ℕ := 210 + pp2_cdOutCost m + pp2_cdInCost m

private lemma pp2_hCdPush_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (mS sS : ℕ) (hm : 32 ≤ mS ∧ mS < 300) (hs : 32 ≤ sS ∧ sS < 300)
    (hm4 : mS ≠ dvTmp4) (hs4 : sS ≠ dvTmp4)
    {wm : ℕ → ℕ} {cdP cnt mv sv : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hcd : wm dvOpsDst = cdP) (hcnt : wm dvAcc1 = cnt)
    (hmv : wm mS = mv) (hsv : wm sS = sv)
    (hcd300 : 300 ≤ cdP) (hlt : cdP + 2 * cnt + 1 < 2 ^ w) :
    packPost2Spec w R A u Dc (packPost2HCdPush mS sS) 600 wm
      (fun w' => w' dvAcc1 = cnt + 1 ∧
        w' (cdP + 2 * cnt) = mv ∧ w' (cdP + 2 * cnt + 1) = sv ∧
        ∀ x, 32 ≤ x → x ≠ dvTmp4 → x ≠ dvAcc1 →
          (x < cdP + 2 * cnt ∨ cdP + 2 * cnt + 2 ≤ x) → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have heq : cnt * 2 ^ 1 + cdP = cdP + 2 * cnt := by rw [pow_one]; omega
  refine packPost2_spec_seq_le hw1 (show 200 + (250 + 150) ≤ 600 by decide) hwm
    (packPost2_aShlAdd hw dvTmp4 dvAcc1 1 dvOpsDst (by decide) (by decide)
      hwm hcnt hcd (by omega) (by rw [heq]; omega)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  rw [heq] at v1
  refine packPost2_spec_seq hw1 hw1'
    (packPost2HStore2_spec hw dvTmp4 mS sS (by decide) hm hs hw1' v1
      ((f1 mS hm.1 hm4).trans hmv) ((f1 sS hs.1 hs4).trans hsv) (by omega) hlt) ?_
  intro w2 hw2' ⟨hs0, hs1, f2⟩
  have hc2 : w2 dvAcc1 = cnt :=
    (f2 dvAcc1 (by decide) (Or.inl (by dsimp [dvAcc1]; omega))).trans
      ((f1 dvAcc1 (by decide) (by decide)).trans hcnt)
  refine packPost2_spec_mono le_rfl
    (packPost2_aAddC hw dvAcc1 dvAcc1 1 (by decide) hw2' hc2 (by omega)) ?_
  intro w3 ⟨v3, f3⟩
  exact ⟨v3,
    (packPost2_fr_heap f3 (by decide) (by omega)).trans hs0,
    (packPost2_fr_heap f3 (by decide) (by omega)).trans hs1,
    fun x hx h4 ha hrg => (f3 x hx ha).trans ((f2 x hx hrg).trans (f1 x hx h4))⟩

private lemma pp2_hCdOutStep_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    {graphP colP phiP cdP : ℕ} (hGp300 : 300 ≤ graphP)
    (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ cdP)
    (hCp300 : 300 ≤ colP) (hCpEnd : colP + cf.nX ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (hm_w : m < w) (ix : Fin cf.nX)
    (U : (canonPackSetup cf.G hd hL cf.eX).ThinU (cf.eX ix)) (h' : Fin cf.G.d)
    (ls : List ((canonPackSetup cf.G hd hL cf.eX).CDAt (cf.eX ix)))
    (hls_lt : ls.length < lanePackQ (2 ^ m))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hBuf : pp2_cdBufOK wm cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix) ls)
    (hrG : wm dvCurGraph = graphP) (hrC : wm dvColArrPtr = colP) (hrCd : wm dvOpsDst = cdP)
    (hrI : wm dvI = ix.val) (hrJ : wm dvJ = vecToNat U.1) (hrQ : wm dvQ = h'.val)
    (hrCnt : wm dvAcc1 = ls.length) :
    packPost2Spec w R A u Dc (packPost2HCdOutStep m) (pp2_cdOutStepCost m) wm
      (fun w' => w' dvAcc1 = ls.length + 1 ∧
        pp2_cdBufOK w' cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)
          (ls ++ [Sum.inl (U, h')]) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_cdStepClobs →
          (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h4w : 2 ^ (m + 2) < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.1 hDp_w
  have hm2w : m + 2 < 2 ^ w := lt_trans Nat.lt_two_pow_self h4w
  have hidx : ix.val * cf.G.d + h'.val < cf.nX * cf.G.d :=
    packPost2_mul_add_lt ix.isLt h'.isLt
  have hent_le : graphP + 6 * (ix.val * cf.G.d + h'.val) + 6 ≤ cdP :=
    packPost2_stride_le hidx hGpEnd
  have hent_eq : graphP + 6 * (ix.val * 2 ^ m + h'.val) =
      graphP + 6 * (ix.val * cf.G.d + h'.val) :=
    congrArg (fun d => graphP + 6 * (ix.val * d + h'.val)) hd.symm
  set ent := graphP + 6 * (ix.val * cf.G.d + h'.val)
  have hcd_lt_w : cdP < 2 ^ w := packPost2_lt_of_add_lt hCd_w
  have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
  have hent_w : ent < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hent_le) hcd_lt_w
  have hent2_w : ent + 2 < 2 ^ w := packPost2_off_lt_w (by decide) hent_le hcd_lt_w
  obtain ⟨hg0, _, hg2, _, _, _⟩ := hG ix h'
  set iy := cf.eX.symm (cf.G.dst (cf.eX ix, h'))
  set disp := (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val
  have hiy_lt : colP + iy.val < 2 ^ w := packPost2_off_lt_w iy.isLt hCpEnd hcd_lt_w
  have hcd300 : 300 ≤ cdP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hcd_slot : cdP + 2 * ls.length + 1 < 2 ^ w :=
    packPost2_stride_off_lt hls_lt (by decide) hCd_w
  have hcost : 550 + (100 + (150 + (150 + (150 + (150 +
      ((400 + 600 * (m + 2)) + 600)))))) ≤ pp2_cdOutStepCost m := by
    dsimp only [pp2_cdOutStepCost]; exact le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvI dvQ (by decide) (by decide)
      (by decide) (by decide) (by decide) hwm hrG hrI hrQ hm_w (hent_eq.symm ▸ hent_w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  rw [hent_eq] at v1
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aLoadV hw dvTmp2 dvTmp1 (by decide) hw1' v1 (packPost2_ge32 hent300)
      ((packPost2_fr_heap f1 (by decide) hent300).trans hg0)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aLoadAddC hw dvTmp3 dvTmp1 2 (by decide) hw2'
      ((f2 dvTmp1 (by decide) (by decide)).trans v1) (packPost2_ge32 hent300) hent2_w
      ((packPost2_fr_heap f2 (by decide) (packPost2_ge_add hent300 2)).trans
        ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hent300 2)).trans hg2))) ?_
  intro w3 hw3' ⟨v3, f3⟩
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_aAndC hw dvTmp3 dvTmp3 (2 ^ (m + 2) - 1) (by decide) hw3' v3
      (packPost2_sub_lt h4w 1)) ?_
  intro w4 hw4' ⟨v4, f4⟩
  have hJ4 : w4 dvJ = vecToNat U.1 :=
    (f4 dvJ (by decide) (by decide)).trans ((f3 dvJ (by decide) (by decide)).trans
      ((f2 dvJ (by decide) (by decide)).trans ((f1 dvJ (by decide) (by decide)).trans hrJ)))
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aXorV hw dvTmp3 dvJ dvTmp3 (by decide) (by decide) hw4' hJ4 v4) ?_
  intro w5 hw5' ⟨v5, f5⟩
  have hfr5 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w5 x = wm x :=
    fun x hx hn =>
      (f5 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
              (f1 x hx (packPost2_ne_of_notMem (by decide) hn)))))
  have hy5 : w5 dvTmp2 = iy.val :=
    (f5 dvTmp2 (by decide) (by decide)).trans ((f4 dvTmp2 (by decide) (by decide)).trans
      ((f3 dvTmp2 (by decide) (by decide)).trans v2))
  have hcoly : wm (colP + iy.val) =
      vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.G.dst (cf.eX ix, h'))) := by
    have := pp2_col_word_eq hPC iy
    rwa [cf.eX.apply_symm_apply] at this
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_aLoadAddV hw dvTmp2 dvColArrPtr dvTmp2 (by decide) (by decide) hw5'
      ((hfr5 dvColArrPtr (by decide) (by decide)).trans hrC) hy5 (packPost2_ge32 hCp300) hiy_lt
      ((packPost2_fr_cl_heap hfr5 (by decide) (packPost2_ge_add hCp300 iy.val)).trans hcoly)) ?_
  intro w6 hw6' ⟨v6, f6⟩
  refine packPost2_spec_seq hw1 hw6'
    (pp2_hDot_spec hw (m + 2) dvTmp2 dvTmp3 dvTmp1 (by decide) (by decide) (by decide)
      (by decide) hw6' v6 ((f6 dvTmp3 (by decide) (by decide)).trans v5) hm2w) ?_
  intro w7 hw7' ⟨v7, f7⟩
  have hfr7 : ∀ x, 32 ≤ x →
      x ∉ ([dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvScore0, dvScore1] : List ℕ) → w7 x = wm x :=
    fun x hx hn =>
      (f7 x hx (packPost2_notMem_sub (by decide) hn)).trans
        ((f6 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          (hfr5 x hx (packPost2_notMem_sub (by decide) hn)))
  refine packPost2_spec_mono le_rfl
    (pp2_hCdPush_spec hw dvTmp1 dvQ (by decide) (by decide) (by decide) (by decide) hw7'
      ((hfr7 dvOpsDst (by decide) (by decide)).trans hrCd)
      ((hfr7 dvAcc1 (by decide) (by decide)).trans hrCnt)
      v7 ((hfr7 dvQ (by decide) (by decide)).trans hrQ) hcd300 hcd_slot) ?_
  intro w8 ⟨vc, hs0, hs1, f8⟩
  have hmode : pp2_parity (m + 2)
      (vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.G.dst (cf.eX ix, h'))) &&&
        (vecToNat U.1 ^^^ (disp &&& (2 ^ (m + 2) - 1)))) =
      pp2_cdMode (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix) (Sum.inl (U, h')) := by
    let P := canonPackSetup cf.G hd hL cf.eX
    have hdu : disp &&& (2 ^ (m + 2) - 1) = vecToNat (P.displParts (cf.eX ix, h')).1 :=
      (pp2_laneEquiv_u P (cf.G.displ (cf.eX ix, h'))).symm
    rw [hdu, ← pp2_vecToNat_add]
    exact pp2_dot_vec_eq_parity _ _
  refine ⟨vc, pp2_cdBufOK_snoc hBuf (hs0.trans hmode) hs1 (fun a ha1 ha2 => ?_),
    fun x hx hn hrg => ?_⟩
  · have ha300 : 300 ≤ a := le_trans hcd300 ha1
    exact (f8 a (packPost2_ge32 ha300) (packPost2_ne300 (by decide) ha300)
      (packPost2_ne300 (by decide) ha300) (Or.inl ha2)).trans
      (packPost2_fr_cl_heap hfr7 (by decide) ha300)
  · exact (f8 x hx (packPost2_ne_of_notMem (by decide) hn)
      (packPost2_ne_of_notMem (by decide) hn) (packPost2_rg_stride hls_lt hrg)).trans
      (hfr7 x hx (packPost2_notMem_sub (by decide) hn))

private lemma pp2_hCdOut_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    {graphP colP phiP cdP : ℕ} (hGp300 : 300 ≤ graphP)
    (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ cdP)
    (hCp300 : 300 ≤ colP) (hCpEnd : colP + cf.nX ≤ cdP)
    (hPp300 : 300 ≤ phiP) (hPpEnd : phiP + cf.nX ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (hm_w : m < w) (ix : Fin cf.nX)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hrG : wm dvCurGraph = graphP) (hrC : wm dvColArrPtr = colP) (hrCd : wm dvOpsDst = cdP)
    (hrI : wm dvI = ix.val)
    (hrColX : wm dvTmp8 = vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.eX ix)))
    (hrCnt : wm dvAcc1 = 0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    packPost2Spec w R A u Dc (packPost2HCdOut m) (pp2_cdOutCost m) wm
      (fun w' => w' dvAcc1 = (pp2_cdOutPref P (cf.eX ix) (2 ^ (m + 2))).length ∧
        pp2_cdBufOK w' cdP P (cf.eX ix) (pp2_cdOutPref P (cf.eX ix) (2 ^ (m + 2))) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_cdOutClobs →
          (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → w' x = wm x) := by
  intro P
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h4w : 2 ^ (m + 2) < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.1 hDp_w
  have hdw : 2 ^ m < 2 ^ w := lt_trans (packPost2_param_bounds m).2.1 hDp_w
  have hm2w : m + 2 < 2 ^ w := lt_trans Nat.lt_two_pow_self h4w
  have hcd300 : 300 ≤ cdP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun ui wi =>
    wi dvAcc1 = (pp2_cdOutPref P (cf.eX ix) ui).length ∧
    pp2_cdBufOK wi cdP P (cf.eX ix) (pp2_cdOutPref P (cf.eX ix) ui) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_cdOutClobs →
      (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → wi x = wm x
  refine packPost2_spec_for0_c hw dvJ dvJBnd (2 ^ (m + 2)) (by decide) (by decide) (by decide)
    (stepC := (400 + 600 * (m + 2)) + 60 + (150 + 2 ^ m * (pp2_cdOutStepCost m + 200)))
    hwm h4w Inv ?_ ?_ ?_
  · intro ui a b hfr ⟨h1, h2, h3⟩
    exact ⟨(hfr dvAcc1 (by decide) (by decide) (by decide)).trans h1,
      pp2_cdBufOK_frame h2 fun z hz _ =>
        packPost2_fr2_heap hfr (by decide) (by decide) (le_trans hcd300 hz),
      fun x hx hn hrg => (hfr x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (h3 x hx hn hrg)⟩
  · exact ⟨hrCnt, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro ui hui wi hwi hxi hbi ⟨hcnt, hbuf, hfr⟩
    have hui' : ui < 2 ^ (P.m + 2) := hui
    have hsc : ∀ s, 32 ≤ s → s < 300 → s ∉ pp2_cdOutClobs → wi s = wm s :=
      fun s h1 h2 hn => hfr s h1 hn (Or.inl (packPost2_lt300 h2 hcd300))
    have hstepC : (400 + 600 * (m + 2)) + (60 + (150 + 2 ^ m * (pp2_cdOutStepCost m + 200))) ≤
        (400 + 600 * (m + 2)) + 60 + (150 + 2 ^ m * (pp2_cdOutStepCost m + 200)) :=
      le_of_eq (Nat.add_assoc _ _ _).symm
    refine packPost2_spec_seq_le hw1 hstepC hwi
      (pp2_hDot_spec hw (m + 2) dvTmp8 dvJ dvTmp1 (by decide) (by decide) (by decide)
        (by decide) hwi ((hsc dvTmp8 (by decide) (by decide) (by decide)).trans hrColX)
        hxi hm2w) ?_
    intro w1 hw1' ⟨vd, fd⟩
    refine packPost2_spec_if0_v hw dvTmp1 (by decide)
      (c := 150 + 2 ^ m * (pp2_cdOutStepCost m + 200)) hw1' vd ?_ ?_
    · intro hz wa hwa hfa
      have hdot0 : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 := by
        rw [pp2_dot_zero_iff_parity, vecToNat_natToVec_of_lt hui']; exact hz
      let U : P.ThinU (cf.eX ix) := ⟨natToVec (P.m + 2) ui, hdot0⟩
      have hsucc : pp2_cdOutPref P (cf.eX ix) (ui + 1) =
          pp2_cdOutPref P (cf.eX ix) ui ++
            (List.finRange cf.G.d).map fun h' => Sum.inl (U, h') := by
        have := pp2_cdOutPref_succ P (cf.eX ix) ui hui'
        rwa [dif_pos hdot0] at this
      have hlen_tot : (pp2_cdOutPref P (cf.eX ix) ui).length + cf.G.d ≤ lanePackQ (2 ^ m) := by
        have hle := pp2_cdOutPref_len_le P (cf.eX ix) (ui + 1)
        rw [hsucc, List.length_append, List.length_map, List.length_finRange] at hle
        exact hle
      let inCl : List ℕ := [dvQ, dvQBnd] ++ pp2_cdStepClobs
      let InL : ℕ → List (P.CDAt (cf.eX ix)) := fun hi =>
        pp2_cdOutPref P (cf.eX ix) ui ++
          ((List.finRange cf.G.d).take hi).map fun h' => Sum.inl (U, h')
      let InvI : ℕ → (ℕ → ℕ) → Prop := fun hi wq =>
        wq dvAcc1 = (InL hi).length ∧ pp2_cdBufOK wq cdP P (cf.eX ix) (InL hi) ∧
        ∀ x, 32 ≤ x → x ∉ inCl →
          (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → wq x = wi x
      refine packPost2_spec_mono le_rfl
        (packPost2_spec_for0_c hw dvQ dvQBnd (2 ^ m) (by decide) (by decide) (by decide)
          (stepC := pp2_cdOutStepCost m) hwa hdw InvI ?_ ?_ ?_) ?_
      · intro hi a b hf ⟨a1, a2, a3⟩
        exact ⟨(hf dvAcc1 (by decide) (by decide) (by decide)).trans a1,
          pp2_cdBufOK_frame a2 fun z hz _ =>
            packPost2_fr2_heap hf (by decide) (by decide) (le_trans hcd300 hz),
          fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
            (packPost2_ne_of_notMem (by decide) hn)).trans (a3 x hx hn hrg)⟩
      · refine ⟨?_, ?_, ?_⟩
        · simpa [InL] using (hfa dvAcc1 (by decide)).trans
            ((fd dvAcc1 (by decide) (by decide)).trans hcnt)
        · simpa [InL] using pp2_cdBufOK_frame hbuf fun z hz _ =>
            (hfa z (packPost2_ge32 (le_trans hcd300 hz))).trans
              (packPost2_fr_cl_heap fd (by decide) (le_trans hcd300 hz))
        · exact fun x hx hn _ => (hfa x hx).trans (fd x hx (packPost2_notMem_sub (by decide) hn))
      · intro hi hhi wq hwq hxq hbq ⟨qc, qb, qf⟩
        have hhi' : hi < cf.G.d := hd ▸ hhi
        have hInL_lt : (InL hi).length < lanePackQ (2 ^ m) := by
          dsimp only [InL]
          rw [List.length_append, List.length_map, List.length_take_of_le
            (by rw [List.length_finRange]; exact le_of_lt hhi')]
          exact packPost2_off_lt hhi' hlen_tot
        have hq_wm : ∀ x, 32 ≤ x → x ∉ pp2_cdOutClobs → x < cdP → wq x = wm x :=
          fun x hx hn hlt =>
            (qf x hx (packPost2_notMem_sub (by decide) hn) (Or.inl hlt)).trans
              (hfr x hx hn (Or.inl hlt))
        have hGq : PackGraphTblMem wq graphP cf :=
          packGraphTblMem_frame hG fun x hx1 hx2 =>
            packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hGp300 hx1)
              (lt_of_lt_of_le hx2 hGpEnd)
        have hPCq : PackColorMem wq colP phiP cf hd hL :=
          packColorMem_frame hPC
            (fun x hx1 hx2 => packPost2_fr_cl_rg_heap hq_wm (by decide)
              (le_trans hCp300 hx1) (lt_of_lt_of_le hx2 hCpEnd))
            (fun x hx1 hx2 => packPost2_fr_cl_rg_heap hq_wm (by decide)
              (le_trans hPp300 hx1) (lt_of_lt_of_le hx2 hPpEnd))
        have hJq : wq dvJ = vecToNat U.1 := by
          rw [packPost2_fr_cl_reg qf hcd300 (by decide) (by decide), hxi]
          exact (vecToNat_natToVec_of_lt hui').symm
        refine packPost2_spec_mono le_rfl
          (pp2_hCdOutStep_spec hw hd hL hGp300 hGpEnd hCp300 hCpEnd hCd_w hDp_w hm_w
            ix U ⟨hi, hhi'⟩ (InL hi) hInL_lt hwq hGq hPCq qb
            ((hq_wm dvCurGraph (by decide) (by decide)
              (packPost2_lt300 (by decide) hcd300)).trans hrG)
            ((hq_wm dvColArrPtr (by decide) (by decide)
              (packPost2_lt300 (by decide) hcd300)).trans hrC)
            ((hq_wm dvOpsDst (by decide) (by decide)
              (packPost2_lt300 (by decide) hcd300)).trans hrCd)
            ((hq_wm dvI (by decide) (by decide)
              (packPost2_lt300 (by decide) hcd300)).trans hrI)
            hJq hxq qc) ?_
        intro wq' ⟨vc', vb', vf'⟩
        have hsnoc : InL (hi + 1) = InL hi ++ [Sum.inl (U, ⟨hi, hhi'⟩)] := by
          dsimp only [InL]
          rw [List.take_add_one, List.getElem?_eq_getElem
            (by rw [List.length_finRange]; exact hhi')]
          simp [List.append_assoc]
        refine ⟨(packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hxq,
          (packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hbq,
          by rw [hsnoc, List.length_append, List.length_singleton]; exact vc',
          by rw [hsnoc]; exact vb',
          fun x hx hn hrg => (vf' x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
            (qf x hx hn hrg)⟩
      · intro w' ⟨vc', vb', vf'⟩
        have hInFull : InL (2 ^ m) = pp2_cdOutPref P (cf.eX ix) (ui + 1) := by
          have htk : (List.finRange cf.G.d).take (2 ^ m) = List.finRange cf.G.d :=
            List.take_of_length_le (by rw [List.length_finRange, hd])
          rw [hsucc]; dsimp only [InL]; rw [htk]
        refine ⟨(packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hxi,
          (packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hbi,
          hInFull ▸ vc', hInFull ▸ vb',
          fun x hx hn hrg => (vf' x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
            (hfr x hx hn hrg)⟩
    · intro hnz wa hwa hfa
      have hndot : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) ≠ 0 := by
        intro h0; rw [pp2_dot_zero_iff_parity, vecToNat_natToVec_of_lt hui'] at h0; exact hnz h0
      have hsucc : pp2_cdOutPref P (cf.eX ix) (ui + 1) = pp2_cdOutPref P (cf.eX ix) ui := by
        have := pp2_cdOutPref_succ P (cf.eX ix) ui hui'
        rwa [dif_neg hndot, List.append_nil] at this
      refine packPost2_spec_nop hwa ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (hfa dvJ (by decide)).trans ((fd dvJ (by decide) (by decide)).trans hxi)
      · exact (hfa dvJBnd (by decide)).trans ((fd dvJBnd (by decide) (by decide)).trans hbi)
      · rw [hsucc]
        exact (hfa dvAcc1 (by decide)).trans ((fd dvAcc1 (by decide) (by decide)).trans hcnt)
      · rw [hsucc]
        exact pp2_cdBufOK_frame hbuf fun z hz _ =>
          (hfa z (packPost2_ge32 (le_trans hcd300 hz))).trans
            (packPost2_fr_cl_heap fd (by decide) (le_trans hcd300 hz))
      · exact fun x hx hn hrg => (hfa x hx).trans
          ((fd x hx (packPost2_notMem_sub (by decide) hn)).trans (hfr x hx hn hrg))

private lemma pp2_hCdInStep_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    {cdP : ℕ} (hcd300 : 300 ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (ix : Fin cf.nX) (h' : Fin cf.G.d) (ui : ℕ) (hui : ui < 2 ^ (m + 2))
    (ls : List ((canonPackSetup cf.G hd hL cf.eX).CDAt (cf.eX ix)))
    (hls_ok : let P := canonPackSetup cf.G hd hL cf.eX
      LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 →
      LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1)
        (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) h')).1) = 1 →
      ls.length < lanePackQ (2 ^ m))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hBuf : pp2_cdBufOK wm cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix) ls)
    (hrCd : wm dvOpsDst = cdP) (hrJ : wm dvJ = h'.val) (hrQ : wm dvQ = ui)
    (hrColX : wm dvTmp8 = vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.eX ix)))
    (hrColY : wm dvTmp6 =
      vecToNat ((canonPackSetup cf.G hd hL cf.eX).col (cf.G.inBase (cf.eX ix) h').1))
    (hrDU : wm dvTmp7 =
      vecToNat ((canonPackSetup cf.G hd hL cf.eX).displParts (cf.G.inBase (cf.eX ix) h')).1)
    (hrCnt : wm dvAcc1 = ls.length) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let ext : List (P.CDAt (cf.eX ix)) :=
      if h : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 ∧
          LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1)
            (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) h')).1) = 1
      then [Sum.inr ⟨h', ⟨natToVec (P.m + 2) ui, h⟩⟩] else []
    packPost2Spec w R A u Dc (packPost2HCdInStep m) (pp2_cdInStepCost m) wm
      (fun w' => w' dvAcc1 = (ls ++ ext).length ∧
        pp2_cdBufOK w' cdP P (cf.eX ix) (ls ++ ext) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_cdStepClobs →
          (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → w' x = wm x) := by
  intro P ext
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have hui' : ui < 2 ^ (P.m + 2) := hui
  have hm2w : m + 2 < 2 ^ w :=
    lt_trans Nat.lt_two_pow_self (lt_trans (packPost2_param_bounds m).2.2.1 hDp_w)
  have hcost : (400 + 600 * (m + 2)) + (60 + (150 + ((400 + 600 * (m + 2)) + (60 + 660)))) ≤
      pp2_cdInStepCost m := by dsimp only [pp2_cdInStepCost]; exact le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (pp2_hDot_spec hw (m + 2) dvTmp8 dvQ dvTmp1 (by decide) (by decide) (by decide)
      (by decide) hwm hrColX hrQ hm2w) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_if0_v hw dvTmp1 (by decide) hw1' v1 ?_ ?_
  · intro hz wa hwa hfa
    have hd0 : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 := by
      rw [pp2_dot_zero_iff_parity, vecToNat_natToVec_of_lt hui']; exact hz
    have hQa : wa dvQ = ui :=
      (hfa dvQ (by decide)).trans ((f1 dvQ (by decide) (by decide)).trans hrQ)
    have hDUa : wa dvTmp7 = vecToNat (P.displParts (cf.G.inBase (cf.eX ix) h')).1 :=
      (hfa dvTmp7 (by decide)).trans ((f1 dvTmp7 (by decide) (by decide)).trans hrDU)
    refine packPost2_spec_seq hw1 hwa
      (packPost2_aXorV hw dvTmp3 dvQ dvTmp7 (by decide) (by decide) hwa hQa hDUa) ?_
    intro w2 hw2' ⟨v2, f2⟩
    have hCY2 : w2 dvTmp6 = vecToNat (P.col (cf.G.inBase (cf.eX ix) h').1) :=
      (f2 dvTmp6 (by decide) (by decide)).trans ((hfa dvTmp6 (by decide)).trans
        ((f1 dvTmp6 (by decide) (by decide)).trans hrColY))
    refine packPost2_spec_seq hw1 hw2'
      (pp2_hDot_spec hw (m + 2) dvTmp6 dvTmp3 dvTmp2 (by decide) (by decide) (by decide)
        (by decide) hw2' hCY2 v2 hm2w) ?_
    intro w3 hw3' ⟨v3, f3⟩
    have hfr3 : ∀ x, 32 ≤ x →
        x ∉ ([dvTmp1, dvTmp2, dvTmp3, dvAcc2, dvScore0, dvScore1] : List ℕ) → w3 x = wm x :=
      fun x hx hn =>
        (f3 x hx (packPost2_notMem_sub (by decide) hn)).trans
          ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            ((hfa x hx).trans (f1 x hx (packPost2_notMem_sub (by decide) hn))))
    have hpar_iff : LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1)
          (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) h')).1) = 1 ↔
        pp2_parity (m + 2) (vecToNat (P.col (cf.G.inBase (cf.eX ix) h').1) &&&
          (ui ^^^ vecToNat (P.displParts (cf.G.inBase (cf.eX ix) h')).1)) ≠ 0 := by
      rw [pp2_dot_one_iff_parity, pp2_vecToNat_add, vecToNat_natToVec_of_lt hui']; rfl
    refine packPost2_spec_if0_v hw dvTmp2 (by decide) hw3' v3 ?_ ?_
    · intro hz2 wb hwb hfb
      have hnd1 : ¬ (LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 ∧
          LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) h').1)
            (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) h')).1) = 1) :=
        fun h => hpar_iff.mp h.2 hz2
      have hext : ext = [] := dif_neg hnd1
      refine packPost2_spec_nop hwb ⟨?_, ?_, ?_⟩
      · rw [hext, List.append_nil]
        exact (hfb dvAcc1 (by decide)).trans ((hfr3 dvAcc1 (by decide) (by decide)).trans hrCnt)
      · rw [hext, List.append_nil]
        exact pp2_cdBufOK_frame hBuf fun z hz _ =>
          (hfb z (packPost2_ge32 (le_trans hcd300 hz))).trans
            (packPost2_fr_cl_heap hfr3 (by decide) (le_trans hcd300 hz))
      · intro x hx hn _
        exact (hfb x hx).trans (hfr3 x hx (packPost2_notMem_sub (by decide) hn))
    · intro hnz2 wb hwb hfb
      have hd1 := hpar_iff.mpr hnz2
      have hext : ext = [Sum.inr ⟨h', ⟨natToVec (P.m + 2) ui, ⟨hd0, hd1⟩⟩⟩] :=
        dif_pos ⟨hd0, hd1⟩
      have hlt_Q := hls_ok hd0 hd1
      refine packPost2_spec_seq_le hw1 (show 60 + 600 ≤ 660 by decide) hwb
        (packPost2_aC hw dvTmp1 2 hwb (lt_of_lt_of_le (by decide) h512)) ?_
      intro w4 hw4' ⟨v4, f4⟩
      refine packPost2_spec_mono le_rfl
        (pp2_hCdPush_spec hw dvTmp1 dvJ (by decide) (by decide) (by decide) (by decide) hw4'
          ((f4 dvOpsDst (by decide) (by decide)).trans ((hfb dvOpsDst (by decide)).trans
            ((hfr3 dvOpsDst (by decide) (by decide)).trans hrCd)))
          ((f4 dvAcc1 (by decide) (by decide)).trans ((hfb dvAcc1 (by decide)).trans
            ((hfr3 dvAcc1 (by decide) (by decide)).trans hrCnt)))
          v4
          ((f4 dvJ (by decide) (by decide)).trans ((hfb dvJ (by decide)).trans
            ((hfr3 dvJ (by decide) (by decide)).trans hrJ)))
          hcd300 (packPost2_stride_off_lt hlt_Q (by decide) hCd_w)) ?_
      intro w5 ⟨vc, hs0, hs1, f5⟩
      rw [hext]
      refine ⟨by rw [List.length_append, List.length_singleton]; exact vc,
        pp2_cdBufOK_snoc hBuf hs0 hs1 (fun z hz1 hz2 =>
          have hz300 : 300 ≤ z := le_trans hcd300 hz1
          (f5 z (packPost2_ge32 hz300) (packPost2_ne300 (by decide) hz300)
            (packPost2_ne300 (by decide) hz300) (Or.inl hz2)).trans
            ((packPost2_fr_heap f4 (by decide) hz300).trans
              ((hfb z (packPost2_ge32 hz300)).trans
                (packPost2_fr_cl_heap hfr3 (by decide) hz300)))),
        fun x hx hn hrg =>
          (f5 x hx (packPost2_ne_of_notMem (by decide) hn)
            (packPost2_ne_of_notMem (by decide) hn) (packPost2_rg_stride hlt_Q hrg)).trans
            ((f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
              ((hfb x hx).trans (hfr3 x hx (packPost2_notMem_sub (by decide) hn))))⟩
  · intro hnz wa hwa hfa
    have hnd0 : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) ≠ 0 := by
      intro h0; rw [pp2_dot_zero_iff_parity, vecToNat_natToVec_of_lt hui'] at h0; exact hnz h0
    have hext : ext = [] := dif_neg (fun h => hnd0 h.1)
    refine packPost2_spec_nop hwa ⟨?_, ?_, ?_⟩
    · rw [hext, List.append_nil]
      exact (hfa dvAcc1 (by decide)).trans ((f1 dvAcc1 (by decide) (by decide)).trans hrCnt)
    · rw [hext, List.append_nil]
      exact pp2_cdBufOK_frame hBuf fun z hz _ =>
        (hfa z (packPost2_ge32 (le_trans hcd300 hz))).trans
          (packPost2_fr_cl_heap f1 (by decide) (le_trans hcd300 hz))
    · intro x hx hn _
      exact (hfa x hx).trans (f1 x hx (packPost2_notMem_sub (by decide) hn))

private lemma pp2_hBuildCdBuf_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    {graphP colP phiP cdP : ℕ} (hGp300 : 300 ≤ graphP)
    (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ cdP)
    (hCp300 : 300 ≤ colP) (hCpEnd : colP + cf.nX ≤ cdP)
    (hPp300 : 300 ≤ phiP) (hPpEnd : phiP + cf.nX ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w) (hDp_w : lanePackDPrime m < 2 ^ w)
    (hm_w : m < w) (ix : Fin cf.nX)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hrG : wm dvCurGraph = graphP) (hrC : wm dvColArrPtr = colP) (hrCd : wm dvOpsDst = cdP)
    (hrI : wm dvI = ix.val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    packPost2Spec w R A u Dc (packPost2HBuildCdBuf m) (pp2_cdBufCost m) wm
      (fun w' => pp2_cdBufOK w' cdP P (cf.eX ix) (canonCDList P (cf.eX ix)) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_cdBufClobs →
          (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → w' x = wm x) := by
  intro P
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h4w : 2 ^ (m + 2) < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.1 hDp_w
  have hdw : 2 ^ m < 2 ^ w := lt_trans (packPost2_param_bounds m).2.1 hDp_w
  have hcd300 : 300 ≤ cdP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hcd_lt_w : cdP < 2 ^ w := packPost2_lt_of_add_lt hCd_w
  have hix_lt : colP + ix.val < 2 ^ w := packPost2_off_lt_w ix.isLt hCpEnd hcd_lt_w
  have hcost : 150 + (60 + (pp2_cdOutCost m + pp2_cdInCost m)) ≤ pp2_cdBufCost m := by
    dsimp only [pp2_cdBufCost]; exact le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (packPost2_aLoadAddV hw dvTmp8 dvColArrPtr dvI (by decide) (by decide) hwm hrC hrI
      (packPost2_ge32 hCp300) hix_lt (pp2_col_word_eq hPC ix)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1' (packPost2_aC hw dvAcc1 0 hw1' (Nat.two_pow_pos w)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  have hfr2 : ∀ x, 32 ≤ x → x ≠ dvTmp8 → x ≠ dvAcc1 → w2 x = wm x :=
    fun x hx h8 ha => (f2 x hx ha).trans (f1 x hx h8)
  have hG2 : PackGraphTblMem w2 graphP cf :=
    packGraphTblMem_frame hG fun x hx _ =>
      packPost2_fr2_heap hfr2 (by decide) (by decide) (le_trans hGp300 hx)
  have hPC2 : PackColorMem w2 colP phiP cf hd hL :=
    packColorMem_frame hPC
      (fun x hx _ => packPost2_fr2_heap hfr2 (by decide) (by decide) (le_trans hCp300 hx))
      (fun x hx _ => packPost2_fr2_heap hfr2 (by decide) (by decide) (le_trans hPp300 hx))
  refine packPost2_spec_seq hw1 hw2'
    (pp2_hCdOut_spec hw hd hL hGp300 hGpEnd hCp300 hCpEnd hPp300 hPpEnd hCd_w hDp_w hm_w ix
      hw2' hG2 hPC2
      ((hfr2 dvCurGraph (by decide) (by decide) (by decide)).trans hrG)
      ((hfr2 dvColArrPtr (by decide) (by decide) (by decide)).trans hrC)
      ((hfr2 dvOpsDst (by decide) (by decide) (by decide)).trans hrCd)
      ((hfr2 dvI (by decide) (by decide) (by decide)).trans hrI)
      ((f2 dvTmp8 (by decide) (by decide)).trans v1) v2) ?_
  intro w3 hw3' ⟨vc3, vb3, f3⟩
  have hcol3 : w3 dvTmp8 = vecToNat (P.col (cf.eX ix)) :=
    (packPost2_fr_cl_reg f3 hcd300 (by decide) (by decide)).trans
      ((f2 dvTmp8 (by decide) (by decide)).trans v1)
  let outL := pp2_cdOutPref P (cf.eX ix) (2 ^ (m + 2))
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun hi wi =>
    wi dvAcc1 = (outL ++ pp2_cdInPref P (cf.eX ix) hi).length ∧
    pp2_cdBufOK wi cdP P (cf.eX ix) (outL ++ pp2_cdInPref P (cf.eX ix) hi) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_cdInClobs →
      (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → wi x = w3 x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd (2 ^ m) (by decide) (by decide) (by decide)
      (stepC := 1150 + (150 + 2 ^ (m + 2) * (pp2_cdInStepCost m + 200)))
      hw3' hdw Inv ?_ ?_ ?_) ?_
  · intro hi a b hf ⟨a1, a2, a3⟩
    exact ⟨(hf dvAcc1 (by decide) (by decide) (by decide)).trans a1,
      pp2_cdBufOK_frame a2 fun z hz _ =>
        packPost2_fr2_heap hf (by decide) (by decide) (le_trans hcd300 hz),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (a3 x hx hn hrg)⟩
  · exact ⟨by simpa [pp2_cdInPref] using vc3, by simpa [pp2_cdInPref] using vb3,
      fun _ _ _ _ => rfl⟩
  · intro hi hhi wi hwi hxi hbi ⟨ic, ib, ifr⟩
    have hhi' : hi < cf.G.d := hd ▸ hhi
    let hf' : Fin cf.G.d := ⟨hi, hhi'⟩
    have hi_wm : ∀ x, 32 ≤ x → x ∉ pp2_cdBufClobs → x < cdP → wi x = wm x :=
      fun x hx hn hlt =>
        (ifr x hx (packPost2_notMem_sub (by decide) hn) (Or.inl hlt)).trans
          ((f3 x hx (packPost2_notMem_sub (by decide) hn) (Or.inl hlt)).trans
            (hfr2 x hx (packPost2_ne_of_notMem (by decide) hn)
              (packPost2_ne_of_notMem (by decide) hn)))
    have hidx := packPost2_mul_add_lt ix.isLt hhi'
    have hent_le : graphP + 6 * (ix.val * cf.G.d + hi) + 6 ≤ cdP :=
      packPost2_stride_le hidx hGpEnd
    have hent_eq : graphP + 6 * (ix.val * 2 ^ m + hi) =
        graphP + 6 * (ix.val * cf.G.d + hi) :=
      congrArg (fun d => graphP + 6 * (ix.val * d + hi)) hd.symm
    set ent := graphP + 6 * (ix.val * cf.G.d + hi)
    have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
    have hent_w : ent < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hent_le) hcd_lt_w
    have hent3_cd : ent + 3 < cdP := packPost2_off_lt (by decide) hent_le
    have hent5_cd : ent + 5 < cdP := packPost2_off_lt (by decide) hent_le
    obtain ⟨_, _, _, hg3, _, hg5⟩ := hG ix hf'
    set iy := cf.eX.symm (cf.G.inBase (cf.eX ix) hf').1
    set disp := (finVecEquiv cf.G.L (cf.G.displ (cf.G.inBase (cf.eX ix) hf'))).val
    have hiy_lt : colP + iy.val < cdP := packPost2_off_lt iy.isLt hCpEnd
    have hcoly : wm (colP + iy.val) = vecToNat (P.col (cf.G.inBase (cf.eX ix) hf').1) := by
      have := pp2_col_word_eq hPC iy; rwa [cf.eX.apply_symm_apply] at this
    have hstepC : 550 + (150 + (150 + (150 + (150 +
        (150 + 2 ^ (m + 2) * (pp2_cdInStepCost m + 200)))))) ≤
        1150 + (150 + 2 ^ (m + 2) * (pp2_cdInStepCost m + 200)) := le_of_eq (by ring)
    refine packPost2_spec_seq_le hw1 hstepC hwi
      (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvI dvJ (by decide) (by decide)
        (by decide) (by decide) (by decide) hwi
        ((hi_wm dvCurGraph (by decide) (by decide)
          (packPost2_lt300 (by decide) hcd300)).trans hrG)
        ((hi_wm dvI (by decide) (by decide) (packPost2_lt300 (by decide) hcd300)).trans hrI)
        hxi hm_w (hent_eq.symm ▸ hent_w)) ?_
    intro wa hwa ⟨va, fa⟩
    rw [hent_eq] at va
    refine packPost2_spec_seq hw1 hwa
      (packPost2_aLoadAddC hw dvTmp6 dvTmp1 3 (by decide) hwa va (packPost2_ge32 hent300)
        (lt_trans hent3_cd hcd_lt_w)
        ((packPost2_fr_heap fa (by decide) (packPost2_ge_add hent300 3)).trans
          ((packPost2_fr_cl_rg_heap hi_wm (by decide) (packPost2_ge_add hent300 3)
            hent3_cd).trans hg3))) ?_
    intro wb hwb ⟨vb, fb⟩
    refine packPost2_spec_seq hw1 hwb
      (packPost2_aLoadAddC hw dvTmp7 dvTmp1 5 (by decide) hwb
        ((fb dvTmp1 (by decide) (by decide)).trans va) (packPost2_ge32 hent300)
        (lt_trans hent5_cd hcd_lt_w)
        ((packPost2_fr_heap fb (by decide) (packPost2_ge_add hent300 5)).trans
          ((packPost2_fr_heap fa (by decide) (packPost2_ge_add hent300 5)).trans
            ((packPost2_fr_cl_rg_heap hi_wm (by decide) (packPost2_ge_add hent300 5)
              hent5_cd).trans hg5)))) ?_
    intro wc hwc ⟨vc, fc⟩
    have hfr_c : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp6, dvTmp7] : List ℕ) → wc x = wi x :=
      fun x hx hn =>
        (fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((fb x hx (packPost2_ne_of_notMem (by decide) hn)).trans
            (fa x hx (packPost2_ne_of_notMem (by decide) hn)))
    refine packPost2_spec_seq hw1 hwc
      (packPost2_aLoadAddV hw dvTmp6 dvColArrPtr dvTmp6 (by decide) (by decide) hwc
        ((hfr_c dvColArrPtr (by decide) (by decide)).trans
          ((hi_wm dvColArrPtr (by decide) (by decide)
            (packPost2_lt300 (by decide) hcd300)).trans hrC))
        ((fc dvTmp6 (by decide) (by decide)).trans vb) (packPost2_ge32 hCp300)
        (lt_trans hiy_lt hcd_lt_w)
        ((packPost2_fr_cl_heap hfr_c (by decide) (packPost2_ge_add hCp300 iy.val)).trans
          ((packPost2_fr_cl_rg_heap hi_wm (by decide) (packPost2_ge_add hCp300 iy.val)
            hiy_lt).trans hcoly))) ?_
    intro wd hwd ⟨vd, fd⟩
    refine packPost2_spec_seq hw1 hwd
      (packPost2_aAndC hw dvTmp7 dvTmp7 (2 ^ (m + 2) - 1) (by decide) hwd
        ((fd dvTmp7 (by decide) (by decide)).trans vc) (packPost2_sub_lt h4w 1)) ?_
    intro we hwe ⟨ve, fe⟩
    have hdu : disp &&& (2 ^ (m + 2) - 1) =
        vecToNat (P.displParts (cf.G.inBase (cf.eX ix) hf')).1 :=
      (pp2_laneEquiv_u P (cf.G.displ (cf.G.inBase (cf.eX ix) hf'))).symm
    have hfr_e : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp6, dvTmp7] : List ℕ) → we x = wi x :=
      fun x hx hn =>
        (fe x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((fd x hx (packPost2_ne_of_notMem (by decide) hn)).trans (hfr_c x hx hn))
    have hsucc_h : pp2_cdInPref P (cf.eX ix) (hi + 1) =
        pp2_cdInPref P (cf.eX ix) hi ++
          (canonInUList P (cf.eX ix) hf').map fun U => Sum.inr ⟨hf', U⟩ := by
      dsimp only [pp2_cdInPref]
      rw [List.take_add_one, List.getElem?_eq_getElem
        (by rw [List.length_finRange]; exact hhi')]
      simp [hf']
    have hlen_h : outL.length + (pp2_cdInPref P (cf.eX ix) hi).length +
        (canonInUList P (cf.eX ix) hf').length ≤ lanePackQ (2 ^ m) := by
      have hle : outL.length + (pp2_cdInPref P (cf.eX ix) (hi + 1)).length ≤
          lanePackQ (2 ^ m) := pp2_cdInPref_len_le P (cf.eX ix) (hi + 1)
      rw [hsucc_h, List.length_append, List.length_map, ← Nat.add_assoc] at hle
      exact hle
    let inCl : List ℕ := [dvQ, dvQBnd] ++ pp2_cdStepClobs
    let InL : ℕ → List (P.CDAt (cf.eX ix)) := fun ui =>
      outL ++ pp2_cdInPref P (cf.eX ix) hi ++ pp2_cdInUPref P (cf.eX ix) hf' ui
    let InvU : ℕ → (ℕ → ℕ) → Prop := fun ui wu =>
      wu dvAcc1 = (InL ui).length ∧ pp2_cdBufOK wu cdP P (cf.eX ix) (InL ui) ∧
      ∀ x, 32 ≤ x → x ∉ inCl →
        (x < cdP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → wu x = we x
    refine packPost2_spec_mono le_rfl
      (packPost2_spec_for0_c hw dvQ dvQBnd (2 ^ (m + 2)) (by decide) (by decide) (by decide)
        (stepC := pp2_cdInStepCost m) hwe h4w InvU ?_ ?_ ?_) ?_
    · intro ui a b hf ⟨a1, a2, a3⟩
      exact ⟨(hf dvAcc1 (by decide) (by decide) (by decide)).trans a1,
        pp2_cdBufOK_frame a2 fun z hz _ =>
          packPost2_fr2_heap hf (by decide) (by decide) (le_trans hcd300 hz),
        fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
          (packPost2_ne_of_notMem (by decide) hn)).trans (a3 x hx hn hrg)⟩
    · refine ⟨?_, ?_, fun _ _ _ _ => rfl⟩
      · simpa [InL, pp2_cdInUPref] using (hfr_e dvAcc1 (by decide) (by decide)).trans ic
      · simpa [InL, pp2_cdInUPref] using pp2_cdBufOK_frame ib fun z hz _ =>
          packPost2_fr_cl_heap hfr_e (by decide) (le_trans hcd300 hz)
    · intro ui hui wu hwu hxu hbu ⟨uc, ub, uf⟩
      have hui' : ui < 2 ^ (P.m + 2) := hui
      have hsc_u : ∀ s, 32 ≤ s → s < 300 → s ∉ inCl → wu s = we s :=
        fun s h1 h2 hn => uf s h1 hn (Or.inl (packPost2_lt300 h2 hcd300))
      have hls_ok : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 →
          LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) hf').1)
            (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) hf')).1) = 1 →
          (InL ui).length < lanePackQ (2 ^ m) := by
        intro hd0 hd1
        have hsu := pp2_cdInUPref_succ P (cf.eX ix) hf' ui hui'
        rw [dif_pos ⟨hd0, hd1⟩] at hsu
        have hlu := pp2_cdInUPref_len_le P (cf.eX ix) hf' (ui + 1)
        rw [hsu, List.length_append, List.length_singleton] at hlu
        dsimp only [InL]; rw [List.length_append, List.length_append]
        exact packPost2_off_lt hlu hlen_h
      refine packPost2_spec_mono le_rfl
        (pp2_hCdInStep_spec hw hd hL hcd300 hCd_w hDp_w ix hf' ui hui (InL ui) hls_ok hwu ub
          ((hsc_u dvOpsDst (by decide) (by decide) (by decide)).trans
            ((hfr_e dvOpsDst (by decide) (by decide)).trans
              ((hi_wm dvOpsDst (by decide) (by decide)
                (packPost2_lt300 (by decide) hcd300)).trans hrCd)))
          ((hsc_u dvJ (by decide) (by decide) (by decide)).trans
            ((hfr_e dvJ (by decide) (by decide)).trans hxi))
          hxu
          ((hsc_u dvTmp8 (by decide) (by decide) (by decide)).trans
            ((hfr_e dvTmp8 (by decide) (by decide)).trans
              ((packPost2_fr_cl_reg ifr hcd300 (by decide) (by decide)).trans hcol3)))
          ((hsc_u dvTmp6 (by decide) (by decide) (by decide)).trans
            ((fe dvTmp6 (by decide) (by decide)).trans vd))
          ((hsc_u dvTmp7 (by decide) (by decide) (by decide)).trans (ve.trans hdu))
          uc) ?_
      intro wu' ⟨vc', vb', vf'⟩
      have hsu : InL (ui + 1) = InL ui ++
          if h : LanePackSetup.dot (P.col (cf.eX ix)) (natToVec (P.m + 2) ui) = 0 ∧
              LanePackSetup.dot (P.col (cf.G.inBase (cf.eX ix) hf').1)
                (natToVec (P.m + 2) ui + (P.displParts (cf.G.inBase (cf.eX ix) hf')).1) = 1
          then [Sum.inr ⟨hf', ⟨natToVec (P.m + 2) ui, h⟩⟩] else [] := by
        dsimp only [InL]
        rw [pp2_cdInUPref_succ P (cf.eX ix) hf' ui hui']
        simp only [List.append_assoc]
      exact ⟨(packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hxu,
        (packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans hbu,
        by rw [hsu]; exact vc', by rw [hsu]; exact vb',
        fun x hx hn hrg => (vf' x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
          (uf x hx hn hrg)⟩
    · intro w' ⟨vc', vb', vf'⟩
      have hfull : InL (2 ^ (m + 2)) = outL ++ pp2_cdInPref P (cf.eX ix) (hi + 1) := by
        have hf0 : pp2_cdInUPref P (cf.eX ix) hf' (2 ^ (m + 2)) =
            (canonInUList P (cf.eX ix) hf').map fun U => Sum.inr ⟨hf', U⟩ :=
          pp2_cdInUPref_full P (cf.eX ix) hf'
        dsimp only [InL]
        rw [hf0, hsucc_h, List.append_assoc]
      refine ⟨(packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans
          ((hfr_e dvJ (by decide) (by decide)).trans hxi),
        (packPost2_fr_cl_reg vf' hcd300 (by decide) (by decide)).trans
          ((hfr_e dvJBnd (by decide) (by decide)).trans hbi),
        hfull ▸ vc', hfull ▸ vb',
        fun x hx hn hrg => (vf' x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
          ((hfr_e x hx (packPost2_notMem_sub (by decide) hn)).trans (ifr x hx hn hrg))⟩
  · intro w' ⟨_, vb', vf'⟩
    have hfull : outL ++ pp2_cdInPref P (cf.eX ix) (2 ^ m) = canonCDList P (cf.eX ix) := by
      have ho0 : outL = (canonThinUList P (cf.eX ix)).flatMap fun U =>
          (List.finRange cf.G.d).map fun h' => Sum.inl (U, h') :=
        pp2_cdOutPref_full P (cf.eX ix)
      have htk : (List.finRange cf.G.d).take (2 ^ m) = List.finRange cf.G.d :=
        List.take_of_length_le (by rw [List.length_finRange, hd])
      rw [ho0]; dsimp only [pp2_cdInPref, canonCDList]; rw [htk]
    exact ⟨hfull ▸ vb', fun x hx hn hrg =>
      (vf' x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
        ((f3 x hx (packPost2_notMem_sub (by decide) hn) hrg).trans
          (hfr2 x hx (packPost2_ne_of_notMem (by decide) hn)
            (packPost2_ne_of_notMem (by decide) hn)))⟩

/-! #### §3.2: Role-Host Table Builder (`packPost2HBuildRoleTbl`) -/

private lemma pp2_roleTriple_two_inr {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) (h' : Fin G.d) (U : P.InU x h')
    (hcd : canonCD P (x, h₀, 0, 0) q = Sum.inr ⟨h', U⟩) :
    let inA := G.inBase x h'
    let disp := (finVecEquiv G.L (G.displ inA)).val
    packPost2RoleTriple P eX ℓ 2 x h₀ q =
      ((eX.symm inA.1).val,
       ((canonTagEquiv P.m).symm (P.phi x)).val ^^^ packTagOfDispl P.m disp,
       disp >>> lanePackBits P.m) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf]
  rw [pp2_canonDHost_inr P ℓ x h₀ 0 q h' U hcd]
  dsimp only
  rw [zero_add, canonTagEquiv_symm_add, pp2_laneEquiv_tag P (G.inBase x h')]
  exact Prod.ext rfl (Prod.ext rfl (pp2_laneEquiv_g P (G.displ (G.inBase x h'))))

private lemma pp2_roleTriple_two_inl_thick {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) (U : P.ThinU x) (h' : Fin G.d)
    (hcd : canonCD P (x, h₀, 0, 0) q = Sum.inl (U, h'))
    (ht : LanePackSetup.dot (P.col (G.dst (x, h'))) (U.1 + (P.displParts (x, h')).1) = 1) :
    let disp1 := (finVecEquiv G.L (G.displ (x, h'))).val
    packPost2RoleTriple P eX ℓ 2 x h₀ q =
      ((eX.symm (G.dst (x, h'))).val,
       ((canonTagEquiv P.m).symm (P.phi x)).val ^^^ packTagOfDispl P.m disp1,
       disp1 >>> lanePackBits P.m) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf]
  rw [pp2_canonDHost_inl P ℓ x h₀ 0 q U h' hcd]
  dsimp only
  rw [if_pos ht, zero_add, canonTagEquiv_symm_add, pp2_laneEquiv_tag P (x, h')]
  exact Prod.ext rfl (Prod.ext rfl (pp2_laneEquiv_g P (G.displ (x, h'))))

private lemma pp2_roleTriple_two_inl_thin_false {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) (U : P.ThinU x) (h' : Fin G.d)
    (hcd : canonCD P (x, h₀, 0, 0) q = Sum.inl (U, h'))
    (ht : LanePackSetup.dot (P.col (G.dst (x, h'))) (U.1 + (P.displParts (x, h')).1) ≠ 1) :
    let y := G.dst (x, h')
    let disp1 := (finVecEquiv G.L (G.displ (x, h'))).val
    packPost2RoleTriple P eX false 2 x h₀ q =
      ((eX.symm y).val,
       (((canonTagEquiv P.m).symm (P.phi x)).val ^^^ packTagOfDispl P.m disp1) ^^^
         ((canonTagEquiv P.m).symm (P.phi y)).val,
       disp1 >>> lanePackBits P.m) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf]
  rw [pp2_canonDHost_inl P false x h₀ 0 q U h' hcd]
  dsimp only
  rw [if_neg ht, if_neg Bool.false_ne_true, zero_add, canonTagEquiv_symm_add,
    canonTagEquiv_symm_add, pp2_laneEquiv_tag P (x, h')]
  exact Prod.ext rfl (Prod.ext rfl (pp2_laneEquiv_g P (G.displ (x, h'))))

private lemma pp2_roleTriple_two_inl_thin_true {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (x : G.X) (h₀ : Fin G.d)
    (q : Fin (lanePackQ (2 ^ P.m))) (U : P.ThinU x) (h' : Fin G.d)
    (hcd : canonCD P (x, h₀, 0, 0) q = Sum.inl (U, h'))
    (ht : LanePackSetup.dot (P.col (G.dst (x, h'))) (U.1 + (P.displParts (x, h')).1) ≠ 1) :
    let y := G.dst (x, h')
    let disp1 := (finVecEquiv G.L (G.displ (x, h'))).val
    let h'' := P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (x, h')).2.1)
    let disp2 := (finVecEquiv G.L (G.displ (y, h''))).val
    packPost2RoleTriple P eX true 2 x h₀ q =
      ((eX.symm (G.dst (y, h''))).val,
       ((((canonTagEquiv P.m).symm (P.phi x)).val ^^^ packTagOfDispl P.m disp1) ^^^
         ((canonTagEquiv P.m).symm (P.phi y)).val) ^^^ packTagOfDispl P.m disp2,
       (disp1 >>> lanePackBits P.m) ^^^ (disp2 >>> lanePackBits P.m)) := by
  dsimp only [packPost2RoleTriple, packPost2KindHost, LanePackSetup.pieceOf]
  rw [pp2_canonDHost_inl P true x h₀ 0 q U h' hcd]
  dsimp only
  rw [if_neg ht, if_pos rfl, zero_add, canonTagEquiv_symm_add, canonTagEquiv_symm_add,
    canonTagEquiv_symm_add, pp2_laneEquiv_tag P (x, h'), pp2_laneEquiv_tag P (G.dst (x, h'), _)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [pp2_vecToNat_add]
  exact congrArg₂ (· ^^^ ·) (pp2_laneEquiv_g P (G.displ (x, h')))
    (pp2_laneEquiv_g P (G.displ (G.dst (x, h'), _)))

/-- Loads endpoint, raw displacement (into `dvTmp4`), tag slice, and `g` slice from `dvTmp1`. -/
def packPost2HLoadArcTG (m yOff dOff yS tS gS : ℕ) : MemStmt :=
  mSeqList
    [ hAssign yS (eLoad (eAdd (eV dvTmp1) (eC yOff))),
      hAssign dvTmp4 (eLoad (eAdd (eV dvTmp1) (eC dOff))),
      hAssign tS (eAnd (eShr (eV dvTmp4) (eC (2 * m + 2))) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign gS (eShr (eV dvTmp4) (eC (lanePackBits m))) ]

/-- Second-hop update of `(dvAux0, dvAux1, dvAux2)` for thin outgoing `CD` when `ℓ = true`. -/
def packPost2HCompDThinTrue (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp2 (eAnd (eShr (eV dvTmp4) (eC (m + 2))) (eC (2 ^ m - 1))),
      hAssign dvTmp2 (eXor (eV dvJ) (eV dvTmp2)),
      packPost2HSetEntry dvCurGraph m dvTmp1 dvAux0 dvTmp2,
      packPost2HLoadArcTG m 0 2 dvAux0 dvTmp2 dvTmp3,
      hAssign dvAux1 (eXor (eV dvAux1) (eV dvTmp2)),
      hAssign dvAux2 (eXor (eV dvAux2) (eV dvTmp3)) ]

/-- Computes `packPost2RoleTriple ... 2 (eX dvI) dvJ dvQ` into `(dvAux0, dvAux1, dvAux2)`. -/
def packPost2HCompDHost (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eAdd (eShl (eV dvQ) (eC 1)) (eV dvOpsDst)),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvTmp3,
      hIfZero (eXor (eV dvTmp2) (eC 2))
        (mSeqList
          [ packPost2HLoadArcTG m 3 5 dvAux0 dvAux1 dvAux2,
            hAssign dvAux1 (eXor (eV dvTmp8) (eV dvAux1)) ])
        (mSeqList
          [ packPost2HLoadArcTG m 0 2 dvAux0 dvAux1 dvAux2,
            hAssign dvAux1 (eXor (eV dvTmp8) (eV dvAux1)),
            hIfZero (eV dvTmp2)
              (mSeqList
                [ hAssign dvTmp3 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvAux0))),
                  hAssign dvAux1 (eXor (eV dvAux1) (eV dvTmp3)),
                  if ℓ then packPost2HCompDThinTrue m else .nop ])
              .nop ]) ]

/-- Writes all 9 words (`A, B, D^*`) of `roleTbl` for `(dvI, dvJ, dvQ)`. -/
def packPost2HFillRoleQ (m : ℕ) (ℓ : Bool) : MemStmt :=
  mSeqList
    [ packPost2HCompDHost m ℓ,
      hAssign dvTmp1 (eAdd (eV dvAux3) (eV dvQ)),
      hAssign dvP0 (eAdd (eV dvChildV) (eMul (eV dvTmp1) (eC 9))),
      hStore (eV dvP0) (eV dvI),
      hStore (eAdd (eV dvP0) (eC 1)) (eC 0),
      hStore (eAdd (eV dvP0) (eC 2)) (eC 0),
      packPost2HStore3Off dvP0 3 dvTmp5 dvTmp6 dvTmp7,
      packPost2HStore3Off dvP0 6 dvAux0 dvAux1 dvAux2 ]

/-- Builds `roleTbl` (`9 * nX * d * Q` words at `dvChildV`) using `cdBuf` at `dvOpsDst`. -/
def packPost2HBuildRoleTbl (m : ℕ) (ℓ : Bool) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX)
    (mSeqList
      [ packPost2HBuildCdBuf m,
        hAssign dvTmp8 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvI))),
        hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
          (mSeqList
            [ packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvJ,
              packPost2HLoadArcTG m 0 2 dvTmp5 dvTmp6 dvTmp7,
              hAssign dvAux3 (eAdd (eShl (eV dvI) (eC m)) (eV dvJ)),
              hAssign dvAux3 (eMul (eV dvAux3) (eC (lanePackQ (2 ^ m)))),
              hForRange dvQ dvQBnd (eC 0) (eC (lanePackQ (2 ^ m)))
                (packPost2HFillRoleQ m ℓ) ]) ])

private lemma pp2_hLoadArcTG_wf {Bnd m yOff dOff yS tS gS : ℕ}
    (hDp : lanePackDPrime m < Bnd) (hyo : yOff < 6) (hdo : dOff < 6)
    (hy : yS < 300) (ht : tS < 300) (hg : gS < 300) :
    packPost2WF Bnd (packPost2HLoadArcTG m yOff dOff yS tS gS) := by
  have h3968 := (packPost2_param_bounds m).1
  have hJ := (packPost2_param_bounds m).2.2.2.1
  have hbits := (packPost2_param_bounds m).2.2.2.2.2.2.2.1
  have h2m : 2 * m + 2 < Bnd := (packPost2_bits_lt_w (lt_trans hbits hDp)).2.2.1
  exact packPost2WF_seq
    (packPost2WF_assign hy rfl rfl (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_seq
        (packPost2WF_assign ht rfl rfl (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_assign hg rfl rfl (by simp only [HExpr.maxConst]; omega))))

lemma packPost2HBuildRoleTbl_wf {Bnd m : ℕ} (ℓ : Bool) (hDp : lanePackDPrime m < Bnd) :
    packPost2WF Bnd (packPost2HBuildRoleTbl m ℓ) := by
  have h3968 := (packPost2_param_bounds m).1
  have hd := (packPost2_param_bounds m).2.1
  have hQ := (packPost2_param_bounds m).2.2.2.2.1
  have hbits := (packPost2_param_bounds m).2.2.2.2.2.2.2.1
  obtain ⟨hmB, hm2B, _, _⟩ := packPost2_bits_lt_w (lt_trans hbits hDp)
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hTT : packPost2WF Bnd (packPost2HCompDThinTrue m) :=
    packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide) h2 hmB)
    (packPost2WF_seq (pp2_hLoadArcTG_wf hDp (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega))))))
  have hDH : packPost2WF Bnd (packPost2HCompDHost m ℓ) :=
    packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide) h2 hmB)
      (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
        (packPost2WF_seq (pp2_hLoadArcTG_wf hDp (by decide) (by decide) (by decide) (by decide)
          (by decide))
          (packPost2WF_assign (by decide) rfl rfl (by simp only [HExpr.maxConst]; omega)))
        (packPost2WF_seq (pp2_hLoadArcTG_wf hDp (by decide) (by decide) (by decide) (by decide)
          (by decide))
        (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
          (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_if0 rfl rfl (by simp only [HExpr.maxConst]; omega)
            (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
              (by simp only [HExpr.maxConst]; omega))
            (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
              (by simp only [HExpr.maxConst]; omega))
              (by cases ℓ with
                | false => exact packPost2WF_nop (by omega)
                | true => exact hTT)))
            (packPost2WF_nop (by omega)))))))))
  have hFQ : packPost2WF Bnd (packPost2HFillRoleQ m ℓ) :=
    packPost2WF_seq hDH
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2WF_store rfl rfl rfl rfl
      (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega))
    (packPost2WF_seq (packPost2HStore3Off_wf (by decide) (by decide) (by decide) (by decide)
      (by omega))
      (packPost2HStore3Off_wf (by decide) (by decide) (by decide) (by decide) (by omega))))))))
  exact packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
    (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
    (packPost2WF_seq (pp2_hBuildCdBuf_wf hDp)
    (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
      (by simp only [HExpr.maxConst]; omega))
      (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
        (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
        (packPost2WF_seq (packPost2HSetEntry_wf (by decide) (by decide) (by decide) (by decide)
          h2 hmB)
        (packPost2WF_seq (pp2_hLoadArcTG_wf hDp (by decide) (by decide) (by decide) (by decide)
          (by decide))
        (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
          (by simp only [HExpr.maxConst]; omega))
        (packPost2WF_seq (packPost2WF_assign (by decide) rfl rfl
          (by simp only [HExpr.maxConst]; omega))
          (packPost2WF_for (by decide) (by decide) rfl rfl rfl rfl h1
            (by simp only [HExpr.maxConst]; omega) (by simp only [HExpr.maxConst]; omega)
            hFQ))))))))

private def pp2_dHostClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0, dvAux1, dvAux2]

private def pp2_roleQClobs : List ℕ :=
  dvP0 :: pp2_dHostClobs

private def pp2_roleQLoopClobs : List ℕ :=
  [dvQ, dvQBnd] ++ pp2_roleQClobs

private def pp2_roleHLoopClobs : List ℕ :=
  [dvJ, dvJBnd, dvTmp5, dvTmp6, dvTmp7, dvAux3] ++ pp2_roleQLoopClobs

/-- Register slots clobbered by `packPost2HBuildRoleTbl`. -/
def packPost2RoleTblClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6,
   dvTmp7, dvTmp8, dvAcc1, dvAcc2, dvScore0, dvScore1, dvAux0, dvAux1, dvAux2, dvAux3, dvP0]

/-- Fuel bound for `packPost2HBuildRoleTbl`. -/
def packPost2RoleTblCost (m nX w : ℕ) : ℕ :=
  150 + 100 * nX * lanePackDPrime m * (w + 1)

private lemma pp2_roleTbl_cost_le (m nX w : ℕ) :
    150 + nX * (pp2_cdBufCost m + 150 +
      (150 + 2 ^ m * (100 * w + 1600 +
        (150 + lanePackQ (2 ^ m) * (100 * w + 5910 + 200)) + 200)) + 200) ≤
      packPost2RoleTblCost m nX w := by
  set d := 2 ^ m
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hd3 : d ^ 2 ≤ d ^ 3 := by nlinarith
  have h4 : 2 ^ (m + 2) = 4 * d := by rw [pow_add]; ring
  have hm2 : m + 2 ≤ 4 * d := by
    have : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self; omega
  have hdp : 3968 * d ^ 3 ≤ lanePackDPrime m := packPost2_dp_ge m
  have hQ : lanePackQ d = 3 * d ^ 2 := lanePackQ_eq m
  have hcd : pp2_cdBufCost m ≤ 75000 * d ^ 3 := by
    dsimp only [pp2_cdBufCost, pp2_cdOutCost, pp2_cdOutStepCost, pp2_cdInCost, pp2_cdInStepCost]
    rw [h4, show (2 : ℕ) ^ m = d from rfl]
    have h1 : 2250 + 600 * (m + 2) + 200 ≤ 4850 * d := by nlinarith
    have h2 : 1730 + 1200 * (m + 2) + 200 ≤ 6730 * d := by nlinarith
    have h3 : d * (2250 + 600 * (m + 2) + 200) ≤ 4850 * d ^ 2 := by nlinarith
    have h5 : 4 * d * (1730 + 1200 * (m + 2) + 200) ≤ 26920 * d ^ 2 := by nlinarith
    have h6 : 4 * d * (400 + 600 * (m + 2) + 60 +
        (150 + d * (2250 + 600 * (m + 2) + 200)) + 200) ≤ 40000 * d ^ 3 := by nlinarith
    have h7 : d * (1150 + (150 + 4 * d * (1730 + 1200 * (m + 2) + 200)) + 200) ≤
        30000 * d ^ 3 := by nlinarith
    nlinarith
  have hhl : 150 + d * (100 * w + 1600 + (150 + lanePackQ d * (100 * w + 5910 + 200)) + 200) ≤
      25000 * d ^ 3 * (w + 1) := by
    rw [hQ]
    have hq : 3 * d ^ 2 * (100 * w + 6110) ≤ 18330 * d ^ 2 * (w + 1) := by nlinarith
    have hi : 100 * w + 1600 + (150 + 3 * d ^ 2 * (100 * w + 5910 + 200)) + 200 ≤
        21000 * d ^ 2 * (w + 1) := by nlinarith
    have hm := Nat.mul_le_mul_left d hi
    have heq : d * (21000 * d ^ 2 * (w + 1)) = 21000 * d ^ 3 * (w + 1) := by ring
    nlinarith
  have hper : pp2_cdBufCost m + 150 +
      (150 + d * (100 * w + 1600 + (150 + lanePackQ d * (100 * w + 5910 + 200)) + 200)) + 200 ≤
      100 * lanePackDPrime m * (w + 1) := by
    have hcd' : 75000 * d ^ 3 ≤ 75000 * d ^ 3 * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hdp' : 101000 * d ^ 3 * (w + 1) ≤ 100 * lanePackDPrime m * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    nlinarith
  have hmul := Nat.mul_le_mul_left nX hper
  dsimp only [packPost2RoleTblCost]
  have heq : nX * (100 * lanePackDPrime m * (w + 1)) =
      100 * nX * lanePackDPrime m * (w + 1) := by ring
  omega

private lemma pp2_hLoadArcTG_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m yOff dOff yS tS gS : ℕ)
    (hy : 32 ≤ yS ∧ yS < 300) (ht : 32 ≤ tS ∧ tS < 300) (_hg : 32 ≤ gS ∧ gS < 300)
    (hy1 : yS ≠ dvTmp1) (hy4 : yS ≠ dvTmp4) (ht4 : tS ≠ dvTmp4)
    (hyt : yS ≠ tS) (hyg : yS ≠ gS) (htg : tS ≠ gS) (hg4 : gS ≠ dvTmp4)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    {wm : ℕ → ℕ} {ent yv dv : ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hent : wm dvTmp1 = ent) (hent300 : 300 ≤ ent)
    (hy_w : ent + yOff < 2 ^ w) (hd_w : ent + dOff < 2 ^ w)
    (hmy : wm (ent + yOff) = yv) (hmd : wm (ent + dOff) = dv) :
    packPost2Spec w R A u Dc (packPost2HLoadArcTG m yOff dOff yS tS gS) 650 wm
      (fun w' => w' yS = yv ∧ w' dvTmp4 = dv ∧ w' tS = packTagOfDispl m dv ∧
        w' gS = dv >>> lanePackBits m ∧
        ∀ x, 32 ≤ x → x ∉ ([yS, dvTmp4, tS, gS] : List ℕ) → w' x = wm x) := by
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h2m_w : 2 * m + 2 < w := (packPost2_bits_lt_w hbits_w).2.2.1
  have hJw : lanePackJ (2 ^ m) < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.2.1 hDp_w
  refine packPost2_spec_seq_le hw1 (show 150 + (150 + (200 + 150)) ≤ 650 by decide) hwm
    (packPost2_aLoadAddC hw yS dvTmp1 yOff (by decide) hwm hent (packPost2_ge32 hent300)
      hy_w hmy) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aLoadAddC hw dvTmp4 dvTmp1 dOff (by decide) hw1'
      ((f1 dvTmp1 (by decide) hy1.symm).trans hent) (packPost2_ge32 hent300) hd_w
      ((packPost2_fr_heap f1 hy.2 (packPost2_ge_add hent300 dOff)).trans hmd)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aShrAnd hw tS dvTmp4 (2 * m + 2) (lanePackJ (2 ^ m) - 1) (by decide) hw2'
      v2 h2m_w (packPost2_sub_lt hJw 1)) ?_
  intro w3 hw3' ⟨v3, f3⟩
  have h4_3 : w3 dvTmp4 = dv := (f3 dvTmp4 (by decide) ht4.symm).trans v2
  refine packPost2_spec_mono le_rfl
    (packPost2_aShrC hw gS dvTmp4 (lanePackBits m) (by decide) hw3' h4_3 hbits_w) ?_
  intro w4 ⟨v4, f4⟩
  refine ⟨(f4 yS hy.1 hyg).trans ((f3 yS hy.1 hyt).trans ((f2 yS hy.1 hy4).trans v1)),
    (f4 dvTmp4 (by decide) hg4.symm).trans h4_3,
    (f4 tS ht.1 htg).trans v3, v4, fun x hx hn => ?_⟩
  exact (f4 x hx (fun h => hn (by simp [h]))).trans
    ((f3 x hx (fun h => hn (by simp [h]))).trans
      ((f2 x hx (fun h => hn (by simp [h]))).trans
        (f1 x hx (fun h => hn (by simp [h])))))

private lemma pp2_hCompDThinTrue_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m : ℕ} (hd : cf.G.d = 2 ^ m)
    {graphP : ℕ} (hGp300 : 300 ≤ graphP)
    (hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (iy : Fin cf.nX) (h₀ h'' : Fin cf.G.d) (disp1 t0 g0 : ℕ)
    (hh'' : h₀.val ^^^ ((disp1 >>> (m + 2)) &&& (2 ^ m - 1)) = h''.val)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w) (hG : PackGraphTblMem wm graphP cf)
    (hrG : wm dvCurGraph = graphP) (hrJ : wm dvJ = h₀.val) (hrD1 : wm dvTmp4 = disp1)
    (hrA0 : wm dvAux0 = iy.val) (hrA1 : wm dvAux1 = t0) (hrA2 : wm dvAux2 = g0) :
    let disp2 := (finVecEquiv cf.G.L (cf.G.displ (cf.eX iy, h''))).val
    packPost2Spec w R A u Dc (packPost2HCompDThinTrue m) 1850 wm
      (fun w' => w' dvAux0 = (cf.eX.symm (cf.G.dst (cf.eX iy, h''))).val ∧
        w' dvAux1 = t0 ^^^ packTagOfDispl m disp2 ∧
        w' dvAux2 = g0 ^^^ (disp2 >>> lanePackBits m) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → w' x = wm x) := by
  intro disp2
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  obtain ⟨hm_w, hm2_w, _, _⟩ := packPost2_bits_lt_w hbits_w
  have hdw : 2 ^ m < 2 ^ w := lt_trans (packPost2_param_bounds m).2.1 hDp_w
  have hidx := packPost2_mul_add_lt iy.isLt h''.isLt
  have hent_le : graphP + 6 * (iy.val * cf.G.d + h''.val) + 6 ≤
      graphP + 6 * (cf.nX * cf.G.d) := packPost2_stride_le hidx le_rfl
  have hent_eq : graphP + 6 * (iy.val * 2 ^ m + h''.val) =
      graphP + 6 * (iy.val * cf.G.d + h''.val) :=
    congrArg (fun d => graphP + 6 * (iy.val * d + h''.val)) hd.symm
  set ent := graphP + 6 * (iy.val * cf.G.d + h''.val)
  have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
  have hent0_w : ent + 0 < 2 ^ w := packPost2_off_lt_w (by decide) hent_le hGp_w
  have hent2_w : ent + 2 < 2 ^ w := packPost2_off_lt_w (by decide) hent_le hGp_w
  obtain ⟨hg0, _, hg2, _, _, _⟩ := hG iy h''
  refine packPost2_spec_seq_le hw1
    (show 200 + (150 + (550 + (650 + (150 + 150)))) ≤ 1850 by decide) hwm
    (packPost2_aShrAnd hw dvTmp2 dvTmp4 (m + 2) (2 ^ m - 1) (by decide) hwm hrD1 hm2_w
      (packPost2_sub_lt hdw 1)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aXorV hw dvTmp2 dvJ dvTmp2 (by decide) (by decide) hw1'
      ((f1 dvJ (by decide) (by decide)).trans hrJ) v1) ?_
  intro w2 hw2' ⟨v2, f2⟩
  rw [hh''] at v2
  have hfr2 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → w2 x = wm x :=
    fun x hx h => (f2 x hx h).trans (f1 x hx h)
  refine packPost2_spec_seq hw1 hw2'
    (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvAux0 dvTmp2 (by decide) (by decide)
      (by decide) (by decide) (by decide) hw2'
      ((hfr2 dvCurGraph (by decide) (by decide)).trans hrG)
      ((hfr2 dvAux0 (by decide) (by decide)).trans hrA0) v2 hm_w
      (hent_eq.symm ▸ (Nat.add_zero ent ▸ hent0_w))) ?_
  intro w3 hw3' ⟨v3, f3⟩
  rw [hent_eq] at v3
  have hfr3 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2] : List ℕ) → w3 x = wm x :=
    fun x hx hn => (f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      (hfr2 x hx (packPost2_ne_of_notMem (by decide) hn))
  refine packPost2_spec_seq hw1 hw3'
    (pp2_hLoadArcTG_spec hw m 0 2 dvAux0 dvTmp2 dvTmp3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hDp_w hbits_w hw3' v3 hent300 hent0_w hent2_w
      ((packPost2_fr_cl_heap hfr3 (by decide) (packPost2_ge_add hent300 0)).trans
        ((congrArg wm (Nat.add_zero ent)).trans hg0))
      ((packPost2_fr_cl_heap hfr3 (by decide) (packPost2_ge_add hent300 2)).trans hg2)) ?_
  intro w4 hw4' ⟨vy, _, vt, vg, f4⟩
  have hfr4 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvAux0] : List ℕ) →
      w4 x = wm x := fun x hx hn =>
    (f4 x hx (packPost2_notMem_sub (by decide) hn)).trans
      (hfr3 x hx (packPost2_notMem_sub (by decide) hn))
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_aXorV hw dvAux1 dvAux1 dvTmp2 (by decide) (by decide) hw4'
      ((hfr4 dvAux1 (by decide) (by decide)).trans hrA1) vt) ?_
  intro w5 hw5' ⟨v5, f5⟩
  refine packPost2_spec_mono le_rfl
    (packPost2_aXorV hw dvAux2 dvAux2 dvTmp3 (by decide) (by decide) hw5'
      ((f5 dvAux2 (by decide) (by decide)).trans
        ((hfr4 dvAux2 (by decide) (by decide)).trans hrA2))
      ((f5 dvTmp3 (by decide) (by decide)).trans vg)) ?_
  intro w6 ⟨v6, f6⟩
  exact ⟨(f6 dvAux0 (by decide) (by decide)).trans ((f5 dvAux0 (by decide) (by decide)).trans vy),
    (f6 dvAux1 (by decide) (by decide)).trans v5, v6,
    fun x hx hn => (f6 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f5 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        (hfr4 x hx (packPost2_notMem_sub (by decide) hn)))⟩

private lemma pp2_hCompDHost_thin_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP colP phiP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w)
    (hPp300 : 300 ≤ phiP) (hPp_w : phiP + cf.nX < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (ix : Fin cf.nX) (h₀ : Fin cf.G.d) (q : Fin (lanePackQ (2 ^ m)))
    (U : (canonPackSetup cf.G hd hL cf.eX).ThinU (cf.eX ix)) (h' : Fin cf.G.d)
    (hcd : canonCD (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix, h₀, 0, 0) q = Sum.inl (U, h'))
    (hnt : LanePackSetup.dot ((canonPackSetup cf.G hd hL cf.eX).col (cf.G.dst (cf.eX ix, h')))
      (U.1 + ((canonPackSetup cf.G hd hL cf.eX).displParts (cf.eX ix, h')).1) ≠ 1)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hrG : wm dvCurGraph = graphP) (hrP : wm dvPhiArrPtr = phiP) (hrJ : wm dvJ = h₀.val)
    (hrA0 : wm dvAux0 = (cf.eX.symm (cf.G.dst (cf.eX ix, h'))).val)
    (hrA1 : wm dvAux1 =
      ((canonTagEquiv m).symm ((canonPackSetup cf.G hd hL cf.eX).phi (cf.eX ix))).val ^^^
        packTagOfDispl m (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val)
    (hrA2 : wm dvAux2 =
      (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val >>> lanePackBits m)
    (hrD1 : wm dvTmp4 = (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val) :
    let tr := packPost2RoleTriple (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ 2 (cf.eX ix) h₀ q
    packPost2Spec w R A u Dc
      (mSeqList
        [ hAssign dvTmp3 (eLoad (eAdd (eV dvPhiArrPtr) (eV dvAux0))),
          hAssign dvAux1 (eXor (eV dvAux1) (eV dvTmp3)),
          if ℓ then packPost2HCompDThinTrue m else .nop ])
      2150 wm
      (fun w' => w' dvAux0 = tr.1 ∧ w' dvAux1 = tr.2.1 ∧ w' dvAux2 = tr.2.2 ∧
        ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → w' x = wm x) := by
  intro tr
  let P := canonPackSetup cf.G hd hL cf.eX
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  set iy := cf.eX.symm (cf.G.dst (cf.eX ix, h'))
  set disp1 := (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val
  have hiy_eq : cf.eX iy = cf.G.dst (cf.eX ix, h') := cf.eX.apply_symm_apply _
  have hphiy : wm (phiP + iy.val) =
      ((canonTagEquiv m).symm (P.phi (cf.G.dst (cf.eX ix, h')))).val :=
    (pp2_phi_word_eq hPC iy).trans
      (congrArg (fun z => ((canonTagEquiv m).symm (P.phi z)).val) hiy_eq)
  have hiy_w : phiP + iy.val < 2 ^ w := lt_trans (packPost2_off_lt iy.isLt le_rfl) hPp_w
  refine packPost2_spec_seq_le hw1 (show 150 + (150 + 1850) ≤ 2150 by decide) hwm
    (packPost2_aLoadAddV hw dvTmp3 dvPhiArrPtr dvAux0 (by decide) (by decide) hwm
      hrP hrA0 (packPost2_ge32 hPp300) hiy_w hphiy) ?_
  intro we hwe ⟨vpy, fe⟩
  refine packPost2_spec_seq hw1 hwe
    (packPost2_aXorV hw dvAux1 dvAux1 dvTmp3 (by decide) (by decide) hwe
      ((fe dvAux1 (by decide) (by decide)).trans hrA1) vpy) ?_
  intro wf hwf ⟨vt2, ff⟩
  have hfrf : ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → wf x = wm x := fun x hx hn =>
    (ff x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      (fe x hx (packPost2_ne_of_notMem (by decide) hn))
  have hyf : wf dvAux0 = iy.val :=
    (ff dvAux0 (by decide) (by decide)).trans ((fe dvAux0 (by decide) (by decide)).trans hrA0)
  have hgf : wf dvAux2 = disp1 >>> lanePackBits m :=
    (ff dvAux2 (by decide) (by decide)).trans ((fe dvAux2 (by decide) (by decide)).trans hrA2)
  cases ℓ
  · have htr := pp2_roleTriple_two_inl_thin_false P cf.eX (cf.eX ix) h₀ q U h' hcd hnt
    exact packPost2_spec_nop hwf
      ⟨hyf.trans (congrArg Prod.fst htr).symm,
       vt2.trans (congrArg (fun p => p.2.1) htr).symm,
       hgf.trans (congrArg (fun p => p.2.2) htr).symm, hfrf⟩
  · let h'' := P.slotEquiv (P.slotEquiv.symm h₀ + (P.displParts (cf.eX ix, h')).2.1)
    have hh'' : h₀.val ^^^ ((disp1 >>> (m + 2)) &&& (2 ^ m - 1)) = h''.val := by
      rw [pp2_slotEquiv_symm_add_val]
      exact congrArg (h₀.val ^^^ ·) (pp2_laneEquiv_s P (cf.G.displ (cf.eX ix, h'))).symm
    have hGf : PackGraphTblMem wf graphP cf :=
      packGraphTblMem_frame hG fun x hx _ =>
        packPost2_fr_cl_heap hfrf (by decide) (le_trans hGp300 hx)
    have hd1f : wf dvTmp4 = disp1 :=
      (ff dvTmp4 (by decide) (by decide)).trans ((fe dvTmp4 (by decide) (by decide)).trans hrD1)
    have htr := pp2_roleTriple_two_inl_thin_true P cf.eX (cf.eX ix) h₀ q U h' hcd hnt
    refine packPost2_spec_mono le_rfl
      (pp2_hCompDThinTrue_spec hw hd hGp300 hGp_w hDp_w hbits_w iy h₀ h'' disp1 _ _ hh''
        hwf hGf ((hfrf dvCurGraph (by decide) (by decide)).trans hrG)
        ((hfrf dvJ (by decide) (by decide)).trans hrJ) hd1f hyf vt2 hgf) ?_
    intro wg ⟨vy3, vt3, vg3, fg⟩
    rw [hiy_eq] at vy3 vt3 vg3
    exact ⟨vy3.trans (congrArg Prod.fst htr).symm,
      vt3.trans (congrArg (fun p => p.2.1) htr).symm,
      vg3.trans (congrArg (fun p => p.2.2) htr).symm,
      fun x hx hn => (fg x hx hn).trans (hfrf x hx hn)⟩

private lemma pp2_hCompDHost_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP colP phiP cdP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w)
    (hCp300 : 300 ≤ colP) (hPp300 : 300 ≤ phiP) (hPp_w : phiP + cf.nX < 2 ^ w)
    (hCd300 : 300 ≤ cdP) (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (ix : Fin cf.nX) (h₀ : Fin cf.G.d) (q : Fin (lanePackQ (2 ^ m)))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hBuf : pp2_cdBufOK wm cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)
      (canonCDList (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)))
    (hrG : wm dvCurGraph = graphP) (hrP : wm dvPhiArrPtr = phiP) (hrCd : wm dvOpsDst = cdP)
    (hrI : wm dvI = ix.val) (hrJ : wm dvJ = h₀.val) (hrQ : wm dvQ = q.val)
    (hrPhiX : wm dvTmp8 =
      ((canonTagEquiv m).symm ((canonPackSetup cf.G hd hL cf.eX).phi (cf.eX ix))).val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let tr := packPost2RoleTriple P cf.eX ℓ 2 (cf.eX ix) h₀ q
    packPost2Spec w R A u Dc (packPost2HCompDHost m ℓ) 4160 wm
      (fun w' => w' dvAux0 = tr.1 ∧ w' dvAux1 = tr.2.1 ∧ w' dvAux2 = tr.2.2 ∧
        ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → w' x = wm x) := by
  intro P tr
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have hm_w : m < w := (packPost2_bits_lt_w hbits_w).1
  have hq_len : q.val < (canonCDList P (cf.eX ix)).length := by
    rw [canonCDList_length]; exact q.isLt
  set c := (canonCDList P (cf.eX ix))[q.val]'hq_len
  have hcd_eq : canonCD P (cf.eX ix, h₀, 0, 0) q = c := pp2_canonCD_getElem P _ q
  obtain ⟨hbm, hbs⟩ := hBuf q.val hq_len
  have hsl_lt : pp2_cdSlot P (cf.eX ix) c < cf.G.d := by
    cases c with | inl p => exact p.2.isLt | inr p => exact p.1.isLt
  have hcd_eq_a : q.val * 2 ^ 1 + cdP = cdP + 2 * q.val := by rw [pow_one]; ring
  have hcd1_w : cdP + 2 * q.val + 1 < 2 ^ w :=
    packPost2_stride_off_lt q.isLt (by decide) hCd_w
  have hcd0_300 : 300 ≤ cdP + 2 * q.val := packPost2_ge_add hCd300 _
  have hidx := packPost2_mul_add_lt ix.isLt hsl_lt
  have hent_le : graphP + 6 * (ix.val * cf.G.d + pp2_cdSlot P (cf.eX ix) c) + 6 ≤
      graphP + 6 * (cf.nX * cf.G.d) := packPost2_stride_le hidx le_rfl
  have hent_eq : graphP + 6 * (ix.val * 2 ^ m + pp2_cdSlot P (cf.eX ix) c) =
      graphP + 6 * (ix.val * cf.G.d + pp2_cdSlot P (cf.eX ix) c) :=
    congrArg (fun d => graphP + 6 * (ix.val * d + pp2_cdSlot P (cf.eX ix) c)) hd.symm
  set ent := graphP + 6 * (ix.val * cf.G.d + pp2_cdSlot P (cf.eX ix) c)
  have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
  have hent_w : ent < 2 ^ w := lt_of_le_of_lt (packPost2_le_of_add_le hent_le) hGp_w
  refine packPost2_spec_seq_le hw1
    (show 200 + (100 + (150 + (550 + (150 + 3010)))) ≤ 4160 by decide) hwm
    (packPost2_aShlAdd hw dvTmp1 dvQ 1 dvOpsDst (by decide) (by decide) hwm hrQ hrCd
      (lt_of_lt_of_le (by decide) hw) (hcd_eq_a.symm ▸ packPost2_lt_of_add_lt hcd1_w)) ?_
  intro w1 hw1' ⟨v1, f1⟩
  rw [hcd_eq_a] at v1
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aLoadV hw dvTmp2 dvTmp1 (by decide) hw1' v1 (packPost2_ge32 hcd0_300)
      ((packPost2_fr_heap f1 (by decide) hcd0_300).trans hbm)) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aLoadAddC hw dvTmp3 dvTmp1 1 (by decide) hw2'
      ((f2 dvTmp1 (by decide) (by decide)).trans v1) (packPost2_ge32 hcd0_300) hcd1_w
      ((packPost2_fr_heap f2 (by decide) (packPost2_ge_add hcd0_300 1)).trans
        ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hcd0_300 1)).trans hbs))) ?_
  intro w3 hw3' ⟨v3, f3⟩
  have hfr3 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w3 x = wm x :=
    fun x hx hn => (f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        (f1 x hx (packPost2_ne_of_notMem (by decide) hn)))
  refine packPost2_spec_seq hw1 hw3'
    (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvI dvTmp3 (by decide) (by decide)
      (by decide) (by decide) (by decide) hw3'
      ((hfr3 dvCurGraph (by decide) (by decide)).trans hrG)
      ((hfr3 dvI (by decide) (by decide)).trans hrI) v3 hm_w (hent_eq.symm ▸ hent_w)) ?_
  intro w4 hw4' ⟨v4, f4⟩
  rw [hent_eq] at v4
  have hfr4 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) → w4 x = wm x :=
    packPost2_fr_step hfr3 f4 (by decide)
  have hm4 : w4 dvTmp2 = pp2_cdMode P (cf.eX ix) c :=
    (f4 dvTmp2 (by decide) (by decide)).trans ((f3 dvTmp2 (by decide) (by decide)).trans v2)
  refine packPost2_spec_ifEq_c hw dvTmp2 2 (by decide) (lt_of_lt_of_le (by decide) h512)
    hw4' hm4 ?_ ?_
  · intro heq2 wa hwa hfa
    cases hc : c with
    | inl p =>
      rw [hc] at heq2; dsimp only [pp2_cdMode] at heq2
      split_ifs at heq2; exact absurd heq2 (by decide)
    | inr p =>
      rcases p with ⟨h', U⟩
      have hsl : pp2_cdSlot P (cf.eX ix) c = h'.val := by rw [hc]; rfl
      obtain ⟨_, _, _, hg3, _, hg5⟩ := hG ix h'
      have hent_h : ent = graphP + 6 * (ix.val * cf.G.d + h'.val) := by
        dsimp only [ent]; rw [hsl]
      have htr := pp2_roleTriple_two_inr P cf.eX ℓ (cf.eX ix) h₀ q h' U (hcd_eq.trans hc)
      refine packPost2_spec_seq_le hw1 (show 650 + 150 ≤ 3010 by decide) hwa
        (pp2_hLoadArcTG_spec hw m 3 5 dvAux0 dvAux1 dvAux2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hDp_w hbits_w hwa ((hfa dvTmp1 (by decide)).trans v4) hent300
          (packPost2_off_lt_w (by decide) hent_le hGp_w)
          (packPost2_off_lt_w (by decide) hent_le hGp_w)
          ((hfa _ (packPost2_ge32 (packPost2_ge_add hent300 3))).trans
            ((packPost2_fr_cl_heap hfr4 (by decide) (packPost2_ge_add hent300 3)).trans
              ((congrArg (fun e => wm (e + 3)) hent_h).trans hg3)))
          ((hfa _ (packPost2_ge32 (packPost2_ge_add hent300 5))).trans
            ((packPost2_fr_cl_heap hfr4 (by decide) (packPost2_ge_add hent300 5)).trans
              ((congrArg (fun e => wm (e + 5)) hent_h).trans hg5)))) ?_
      intro wb hwb ⟨vy, _, vt, vg, fb⟩
      refine packPost2_spec_mono le_rfl
        (packPost2_aXorV hw dvAux1 dvTmp8 dvAux1 (by decide) (by decide) hwb
          ((fb dvTmp8 (by decide) (by decide)).trans ((hfa dvTmp8 (by decide)).trans
            ((hfr4 dvTmp8 (by decide) (by decide)).trans hrPhiX))) vt) ?_
      intro wc ⟨vt', fc⟩
      refine ⟨((fc dvAux0 (by decide) (by decide)).trans vy).trans (congrArg Prod.fst htr).symm,
        vt'.trans (congrArg (fun p => p.2.1) htr).symm,
        ((fc dvAux2 (by decide) (by decide)).trans vg).trans (congrArg (fun p => p.2.2) htr).symm,
        fun x hx hn => (fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((fb x hx (packPost2_notMem_sub (by decide) hn)).trans
            ((hfa x hx).trans (hfr4 x hx (packPost2_notMem_sub (by decide) hn))))⟩
  · intro hne2 wa hwa hfa
    cases hc : c with
    | inr p => rw [hc] at hne2; exact absurd rfl hne2
    | inl p =>
      rcases p with ⟨U, h'⟩
      have hsl : pp2_cdSlot P (cf.eX ix) c = h'.val := by rw [hc]; rfl
      obtain ⟨hg0, _, hg2, _, _, _⟩ := hG ix h'
      have hent_h : ent = graphP + 6 * (ix.val * cf.G.d + h'.val) := by
        dsimp only [ent]; rw [hsl]
      set iy := cf.eX.symm (cf.G.dst (cf.eX ix, h'))
      set disp1 := (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h'))).val
      refine packPost2_spec_seq_le hw1 (show 650 + (150 + (60 + 2150)) ≤ 3010 by decide) hwa
        (pp2_hLoadArcTG_spec hw m 0 2 dvAux0 dvAux1 dvAux2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hDp_w hbits_w hwa ((hfa dvTmp1 (by decide)).trans v4) hent300
          (packPost2_off_lt_w (by decide) hent_le hGp_w)
          (packPost2_off_lt_w (by decide) hent_le hGp_w)
          ((hfa _ (packPost2_ge32 (packPost2_ge_add hent300 0))).trans
            ((packPost2_fr_cl_heap hfr4 (by decide) (packPost2_ge_add hent300 0)).trans
              ((congrArg wm ((Nat.add_zero ent).trans hent_h)).trans hg0)))
          ((hfa _ (packPost2_ge32 (packPost2_ge_add hent300 2))).trans
            ((packPost2_fr_cl_heap hfr4 (by decide) (packPost2_ge_add hent300 2)).trans
              ((congrArg (fun e => wm (e + 2)) hent_h).trans hg2)))) ?_
      intro wb hwb ⟨vy, vd1, vt, vg, fb⟩
      refine packPost2_spec_seq hw1 hwb
        (packPost2_aXorV hw dvAux1 dvTmp8 dvAux1 (by decide) (by decide) hwb
          ((fb dvTmp8 (by decide) (by decide)).trans ((hfa dvTmp8 (by decide)).trans
            ((hfr4 dvTmp8 (by decide) (by decide)).trans hrPhiX))) vt) ?_
      intro wc hwc ⟨vt', fc⟩
      have hfrc : ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → wc x = wm x := fun x hx hn =>
        (fc x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          ((fb x hx (packPost2_notMem_sub (by decide) hn)).trans
            ((hfa x hx).trans (hfr4 x hx (packPost2_notMem_sub (by decide) hn))))
      have hmc : wc dvTmp2 = pp2_cdMode P (cf.eX ix) c :=
        (fc dvTmp2 (by decide) (by decide)).trans ((fb dvTmp2 (by decide) (by decide)).trans
          ((hfa dvTmp2 (by decide)).trans hm4))
      have hyc : wc dvAux0 = iy.val := (fc dvAux0 (by decide) (by decide)).trans vy
      have hgc : wc dvAux2 = disp1 >>> lanePackBits m :=
        (fc dvAux2 (by decide) (by decide)).trans vg
      have hd1c : wc dvTmp4 = disp1 := (fc dvTmp4 (by decide) (by decide)).trans vd1
      refine packPost2_spec_if0_v hw dvTmp2 (by decide) hwc hmc ?_ ?_
      · intro hz0 wd hwd hfd
        have hnt : LanePackSetup.dot (P.col (cf.G.dst (cf.eX ix, h')))
            (U.1 + (P.displParts (cf.eX ix, h')).1) ≠ 1 := by
          intro h1
          have hm : (if LanePackSetup.dot (P.col (cf.G.dst (cf.eX ix, h')))
              (U.1 + (P.displParts (cf.eX ix, h')).1) = 1 then 1 else 0) = 0 := by
            rwa [hc] at hz0
          rw [if_pos h1] at hm; exact Nat.one_ne_zero hm
        have hfrd : ∀ x, 32 ≤ x → x ∉ pp2_dHostClobs → wd x = wm x :=
          fun x hx hn => (hfd x hx).trans (hfrc x hx hn)
        have hGd : PackGraphTblMem wd graphP cf :=
          packGraphTblMem_frame hG fun x hx _ =>
            packPost2_fr_cl_heap hfrd (by decide) (le_trans hGp300 hx)
        have hPCd : PackColorMem wd colP phiP cf hd hL :=
          packColorMem_frame hPC
            (fun x hx _ => packPost2_fr_cl_heap hfrd (by decide) (le_trans hCp300 hx))
            (fun x hx _ => packPost2_fr_cl_heap hfrd (by decide) (le_trans hPp300 hx))
        refine packPost2_spec_mono le_rfl
          (pp2_hCompDHost_thin_spec hw hd hL ℓ hGp300 hGp_w hPp300 hPp_w hDp_w hbits_w
            ix h₀ q U h' (hcd_eq.trans hc) hnt hwd hGd hPCd
            ((hfrd dvCurGraph (by decide) (by decide)).trans hrG)
            ((hfrd dvPhiArrPtr (by decide) (by decide)).trans hrP)
            ((hfrd dvJ (by decide) (by decide)).trans hrJ)
            ((hfd dvAux0 (by decide)).trans hyc) ((hfd dvAux1 (by decide)).trans vt')
            ((hfd dvAux2 (by decide)).trans hgc) ((hfd dvTmp4 (by decide)).trans hd1c)) ?_
        intro wg ⟨a0, a1, a2, fg⟩
        exact ⟨a0, a1, a2, fun x hx hn => (fg x hx hn).trans (hfrd x hx hn)⟩
      · intro hnz0 wd hwd hfd
        have ht1 : LanePackSetup.dot (P.col (cf.G.dst (cf.eX ix, h')))
            (U.1 + (P.displParts (cf.eX ix, h')).1) = 1 := by
          by_contra hne
          have hm : (if LanePackSetup.dot (P.col (cf.G.dst (cf.eX ix, h')))
              (U.1 + (P.displParts (cf.eX ix, h')).1) = 1 then 1 else 0) ≠ 0 := by
            rwa [hc] at hnz0
          rw [if_neg hne] at hm; exact hm rfl
        have htr := pp2_roleTriple_two_inl_thick P cf.eX ℓ (cf.eX ix) h₀ q U h'
          (hcd_eq.trans hc) ht1
        exact packPost2_spec_nop hwd
          ⟨((hfd dvAux0 (by decide)).trans hyc).trans (congrArg Prod.fst htr).symm,
           ((hfd dvAux1 (by decide)).trans vt').trans (congrArg (fun p => p.2.1) htr).symm,
           ((hfd dvAux2 (by decide)).trans hgc).trans (congrArg (fun p => p.2.2) htr).symm,
           fun x hx hn => (hfd x hx).trans (hfrc x hx hn)⟩

private def pp2_roleRowOK (wm : ℕ → ℕ) (roleP : ℕ) {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (ℓ : Bool)
    (ix : Fin nX) (h₀ : Fin G.d) (q : Fin (lanePackQ (2 ^ P.m))) : Prop :=
  ∀ rk : Fin 3,
    let base := roleP + 9 * ((ix.val * G.d + h₀.val) * lanePackQ (2 ^ P.m) + q.val) + 3 * rk.val
    let tr := packPost2RoleTriple P eX ℓ rk (eX ix) h₀ q
    wm base = tr.1 ∧ wm (base + 1) = tr.2.1 ∧ wm (base + 2) = tr.2.2

private lemma pp2_roleRowOK_frame {w1 w2 : ℕ → ℕ} {roleP : ℕ} {G : LaneBaseGraph}
    {P : LanePackSetup G} {nX : ℕ} {eX : Fin nX ≃ G.X} {ℓ : Bool}
    {ix : Fin nX} {h₀ : Fin G.d} {q : Fin (lanePackQ (2 ^ P.m))}
    (h : pp2_roleRowOK w1 roleP P eX ℓ ix h₀ q)
    (hfr : ∀ x,
      roleP + 9 * ((ix.val * G.d + h₀.val) * lanePackQ (2 ^ P.m) + q.val) ≤ x →
      x < roleP + 9 * ((ix.val * G.d + h₀.val) * lanePackQ (2 ^ P.m) + q.val) + 9 →
      w2 x = w1 x) :
    pp2_roleRowOK w2 roleP P eX ℓ ix h₀ q := by
  intro rk
  obtain ⟨r0, r1, r2⟩ := h rk
  have hrk := rk.isLt
  exact ⟨(hfr _ (by omega) (by omega)).trans r0,
    (hfr _ (by omega) (by omega)).trans r1,
    (hfr _ (by omega) (by omega)).trans r2⟩

private lemma pp2_hFillRoleQ_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP colP phiP roleP cdP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w)
    (hCp300 : 300 ≤ colP) (hPp300 : 300 ≤ phiP) (hPp_w : phiP + cf.nX < 2 ^ w)
    (hRp300 : 300 ≤ roleP)
    (hRp_w : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) < 2 ^ w)
    (hCd300 : 300 ≤ cdP) (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (ix : Fin cf.nX) (h₀ : Fin cf.G.d) (q : Fin (lanePackQ (2 ^ m)))
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hBuf : pp2_cdBufOK wm cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)
      (canonCDList (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)))
    (hrG : wm dvCurGraph = graphP) (hrP : wm dvPhiArrPtr = phiP)
    (hrR : wm dvChildV = roleP) (hrCd : wm dvOpsDst = cdP)
    (hrI : wm dvI = ix.val) (hrJ : wm dvJ = h₀.val) (hrQ : wm dvQ = q.val)
    (hrA3 : wm dvAux3 = (ix.val * cf.G.d + h₀.val) * lanePackQ (2 ^ m))
    (hrB0 : wm dvTmp5 = (cf.eX.symm (cf.G.dst (cf.eX ix, h₀))).val)
    (hrB1 : wm dvTmp6 = packTagOfDispl m (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h₀))).val)
    (hrB2 : wm dvTmp7 =
      (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h₀))).val >>> lanePackBits m)
    (hrPhiX : wm dvTmp8 =
      ((canonTagEquiv m).symm ((canonPackSetup cf.G hd hL cf.eX).phi (cf.eX ix))).val) :
    let rIdx := (ix.val * cf.G.d + h₀.val) * lanePackQ (2 ^ m) + q.val
    packPost2Spec w R A u Dc (packPost2HFillRoleQ m ℓ) (100 * w + 5910) wm
      (fun w' => pp2_roleRowOK w' roleP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ ix h₀ q ∧
        ∀ x, 32 ≤ x → x ∉ pp2_roleQClobs →
          (x < roleP + 9 * rIdx ∨ roleP + 9 * rIdx + 9 ≤ x) → w' x = wm x) := by
  intro rIdx
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have h512 := packPost2_512 hw
  have h9h : 9 < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1 (lt_of_lt_of_le (by decide) h512)
  have hr_lt : rIdx < cf.nX * (cf.G.d * lanePackQ (2 ^ m)) := by
    have h := packPost2_mul_add_lt (packPost2_mul_add_lt ix.isLt h₀.isLt) q.isLt
    rwa [Nat.mul_assoc] at h
  have hrow_le : roleP + 9 * rIdx + 9 ≤
      roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) :=
    packPost2_stride_le hr_lt le_rfl
  set p := roleP + 9 * rIdx
  have hp300 : 300 ≤ p := packPost2_ge_add hRp300 _
  have hp_w : ∀ k, k < 9 → p + k < 2 ^ w := fun _ hk => packPost2_off_lt_w hk hrow_le hRp_w
  have hp0_w : p < 2 ^ w := Nat.add_zero p ▸ hp_w 0 (by decide)
  have hr_w : rIdx < 2 ^ w := by
    have : rIdx ≤ 9 * rIdx := Nat.le_mul_of_pos_left _ (by decide)
    exact lt_of_le_of_lt (le_trans this (Nat.le_add_left _ roleP)) hp0_w
  have hcost : 4160 + (150 + ((100 * w + 300) + (100 + (150 + (150 + (450 + 450)))))) ≤
      100 * w + 5910 := le_of_eq (by ring)
  refine packPost2_spec_seq_le hw1 hcost hwm
    (pp2_hCompDHost_spec hw hd hL ℓ hGp300 hGp_w hCp300 hPp300 hPp_w hCd300 hCd_w hDp_w hbits_w
      ix h₀ q hwm hG hPC hBuf hrG hrP hrCd hrI hrJ hrQ hrPhiX) ?_
  intro w1 hw1' ⟨hd0, hd1, hd2, f1⟩
  refine packPost2_spec_seq hw1 hw1'
    (packPost2_aAddV hw dvTmp1 dvAux3 dvQ (by decide) (by decide) hw1'
      ((f1 dvAux3 (by decide) (by decide)).trans hrA3)
      ((f1 dvQ (by decide) (by decide)).trans hrQ) hr_w) ?_
  intro w2 hw2' ⟨v2, f2⟩
  refine packPost2_spec_seq hw1 hw2'
    (packPost2_aAddMulC hw dvP0 dvChildV dvTmp1 9 (by decide) (by decide) hw2'
      ((f2 dvChildV (by decide) (by decide)).trans
        ((f1 dvChildV (by decide) (by decide)).trans hrR)) v2 h9h hp0_w) ?_
  intro w3 hw3' ⟨vp, f3⟩
  have hfr3 : ∀ x, 32 ≤ x → x ∉ pp2_roleQClobs → w3 x = wm x := fun x hx hn =>
    (f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
      ((f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        (f1 x hx (packPost2_notMem_sub (by decide) hn)))
  refine packPost2_spec_seq hw1 hw3'
    (packPost2_sVV hw dvP0 dvI (by decide) (by decide) hw3' vp
      ((hfr3 dvI (by decide) (by decide)).trans hrI)) ?_
  intro w4 hw4' ⟨s0, f4⟩
  have hp4 : w4 dvP0 = p := (packPost2_fr_reg f4 hp300 (by decide)).trans vp
  refine packPost2_spec_seq hw1 hw4'
    (packPost2_sAddCC hw dvP0 1 0 (by decide) hw4' hp4 (hp_w 1 (by decide))
      (Nat.two_pow_pos w)) ?_
  intro w5 hw5' ⟨s1, f5⟩
  have hp5 : w5 dvP0 = p := (packPost2_fr_reg f5 (packPost2_ge_add hp300 1) (by decide)).trans hp4
  refine packPost2_spec_seq hw1 hw5'
    (packPost2_sAddCC hw dvP0 2 0 (by decide) hw5' hp5 (hp_w 2 (by decide))
      (Nat.two_pow_pos w)) ?_
  intro w6 hw6' ⟨s2, f6⟩
  have hfr6_3 : ∀ x, 32 ≤ x → (x < p ∨ p + 3 ≤ x) → w6 x = w3 x := fun x hx hrg => by
    have hne : ∀ k, k < 3 → x ≠ p + k := fun k hk =>
      hrg.elim (fun h => Nat.ne_of_lt (lt_of_lt_of_le h (Nat.le_add_right p k)))
        (fun h => Nat.ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hk p) h))
    exact (f6 x hx (hne 2 (by decide))).trans
      ((f5 x hx (hne 1 (by decide))).trans (f4 x hx (Nat.add_zero p ▸ hne 0 (by decide))))
  have hreg6 : ∀ s, 32 ≤ s ∧ s < 300 → w6 s = w3 s :=
    fun _ hs => packPost2_fr_rg_reg hfr6_3 hp300 hs
  refine packPost2_spec_seq hw1 hw6'
    (packPost2HStore3Off_spec hw dvP0 3 dvTmp5 dvTmp6 dvTmp7 (by decide) (by decide)
      (by decide) (by decide) hw6' ((hreg6 dvP0 (by decide)).trans vp)
      ((hreg6 dvTmp5 (by decide)).trans ((hfr3 dvTmp5 (by decide) (by decide)).trans hrB0))
      ((hreg6 dvTmp6 (by decide)).trans ((hfr3 dvTmp6 (by decide) (by decide)).trans hrB1))
      ((hreg6 dvTmp7 (by decide)).trans ((hfr3 dvTmp7 (by decide) (by decide)).trans hrB2))
      hp300 (hp_w 5 (by decide))) ?_
  intro w7 hw7' ⟨s3, s4, s5, f7⟩
  have hreg7 : ∀ s, 32 ≤ s ∧ s < 300 → w7 s = w3 s :=
    fun s hs => (packPost2_fr_rg_reg f7 (packPost2_ge_add hp300 3) hs).trans (hreg6 s hs)
  have hd_at3 : ∀ s, 32 ≤ s → s ≠ dvP0 → s ≠ dvTmp1 → w3 s = w1 s :=
    fun s hs h0 h1 => (f3 s hs h0).trans (f2 s hs h1)
  refine packPost2_spec_mono le_rfl
    (packPost2HStore3Off_spec hw dvP0 6 dvAux0 dvAux1 dvAux2 (by decide) (by decide)
      (by decide) (by decide) hw7' ((hreg7 dvP0 (by decide)).trans vp)
      ((hreg7 dvAux0 (by decide)).trans ((hd_at3 dvAux0 (by decide) (by decide) (by decide)).trans
        hd0))
      ((hreg7 dvAux1 (by decide)).trans ((hd_at3 dvAux1 (by decide) (by decide) (by decide)).trans
        hd1))
      ((hreg7 dvAux2 (by decide)).trans ((hd_at3 dvAux2 (by decide) (by decide) (by decide)).trans
        hd2))
      hp300 (hp_w 8 (by decide))) ?_
  intro w8 ⟨s6, s7, s8, f8⟩
  have h76 : ∀ k, k < 6 → w8 (p + k) = w7 (p + k) := fun k hk =>
    f8 (p + k) (packPost2_ge32 (packPost2_ge_add hp300 k)) (Or.inl (Nat.add_lt_add_left hk p))
  have h63 : ∀ k, k < 3 → w8 (p + k) = w6 (p + k) := fun k hk =>
    (h76 k (lt_trans hk (by decide))).trans
      (f7 (p + k) (packPost2_ge32 (packPost2_ge_add hp300 k)) (Or.inl (Nat.add_lt_add_left hk p)))
  have htr0 := pp2_roleTriple_zero (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ (cf.eX ix) h₀ q
  rw [cf.eX.symm_apply_apply] at htr0
  have htr1 := pp2_roleTriple_one (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ (cf.eX ix) h₀ q
  refine ⟨fun rk => ?_, fun x hx hn hrg => ?_⟩
  · fin_cases rk
    · dsimp only
      change w8 (p + 0) = _ ∧ w8 (p + 0 + 1) = _ ∧ w8 (p + 0 + 2) = _
      rw [Nat.add_zero]
      have a0 : w8 p = ix.val :=
        (Nat.add_zero p ▸ h63 0 (by decide)).trans
          ((f6 p (packPost2_ge32 hp300) (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))).trans
            ((f5 p (packPost2_ge32 hp300)
              (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))).trans s0))
      have a1 : w8 (p + 1) = 0 :=
        (h63 1 (by decide)).trans
          ((f6 (p + 1) (packPost2_ge32 (packPost2_ge_add hp300 1))
            (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) p))).trans s1)
      have a2 : w8 (p + 2) = 0 := (h63 2 (by decide)).trans s2
      exact ⟨a0.trans (congrArg Prod.fst htr0).symm,
        a1.trans (congrArg (fun t => t.2.1) htr0).symm,
        a2.trans (congrArg (fun t => t.2.2) htr0).symm⟩
    · dsimp only
      change w8 (p + 3) = _ ∧ w8 (p + 3 + 1) = _ ∧ w8 (p + 3 + 2) = _
      exact ⟨((h76 3 (by decide)).trans s3).trans (congrArg Prod.fst htr1).symm,
        ((h76 4 (by decide)).trans s4).trans (congrArg (fun t => t.2.1) htr1).symm,
        ((h76 5 (by decide)).trans s5).trans (congrArg (fun t => t.2.2) htr1).symm⟩
    · exact ⟨s6, s7, s8⟩
  · exact (f8 x hx (packPost2_rg_sub (Nat.le_add_right p 6) le_rfl hrg)).trans
      ((f7 x hx (packPost2_rg_sub (Nat.le_add_right p 3)
        (Nat.add_le_add_left (by decide : 6 ≤ 9) p) hrg)).trans
        ((hfr6_3 x hx (packPost2_rg_sub le_rfl
          (Nat.add_le_add_left (by decide : 3 ≤ 9) p) hrg)).trans (hfr3 x hx hn)))

private lemma pp2_hFillRoleH_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP colP phiP roleP cdP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ roleP)
    (hCp300 : 300 ≤ colP) (hCpEnd : colP + cf.nX ≤ roleP)
    (hPp300 : 300 ≤ phiP) (hPpEnd : phiP + cf.nX ≤ roleP)
    (hRpEnd : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    (ix : Fin cf.nX) {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hBuf : pp2_cdBufOK wm cdP (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)
      (canonCDList (canonPackSetup cf.G hd hL cf.eX) (cf.eX ix)))
    (hrG : wm dvCurGraph = graphP) (hrP : wm dvPhiArrPtr = phiP)
    (hrR : wm dvChildV = roleP) (hrCd : wm dvOpsDst = cdP) (hrI : wm dvI = ix.val)
    (hrPhiX : wm dvTmp8 =
      ((canonTagEquiv m).symm ((canonPackSetup cf.G hd hL cf.eX).phi (cf.eX ix))).val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let Q := lanePackQ (2 ^ m)
    let xLo := roleP + 9 * (ix.val * (cf.G.d * Q))
    let xHi := roleP + 9 * ((ix.val + 1) * (cf.G.d * Q))
    packPost2Spec w R A u Dc
      (hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
        (mSeqList
          [ packPost2HSetEntry dvCurGraph m dvTmp1 dvI dvJ,
            packPost2HLoadArcTG m 0 2 dvTmp5 dvTmp6 dvTmp7,
            hAssign dvAux3 (eAdd (eShl (eV dvI) (eC m)) (eV dvJ)),
            hAssign dvAux3 (eMul (eV dvAux3) (eC Q)),
            hForRange dvQ dvQBnd (eC 0) (eC Q) (packPost2HFillRoleQ m ℓ) ]))
      (150 + 2 ^ m * (100 * w + 1600 + (150 + Q * (100 * w + 5910 + 200)) + 200)) wm
      (fun w' => (∀ (h₀ : Fin cf.G.d) (q : Fin Q), pp2_roleRowOK w' roleP P cf.eX ℓ ix h₀ q) ∧
        ∀ x, 32 ≤ x → x ∉ pp2_roleHLoopClobs → (x < xLo ∨ xHi ≤ x) → w' x = wm x) := by
  intro P Q xLo xHi
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hm_w : m < w := (packPost2_bits_lt_w hbits_w).1
  have hdw : 2 ^ m < 2 ^ w := lt_trans (packPost2_param_bounds m).2.1 hDp_w
  have hQw : Q < 2 ^ w := lt_trans (packPost2_param_bounds m).2.2.2.2.1 hDp_w
  have hQh : Q < 2 ^ (w - 1) :=
    packPost2_half_of_two_mul hw1
      (lt_trans (packPost2_param_bounds m).2.2.2.2.2.2.2.2.2.2.1 hDp_w)
  have hRp300 : 300 ≤ roleP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hCd300 : 300 ≤ cdP := le_trans hRp300 (packPost2_le_of_add_le hRpEnd)
  have hcd_lt_w : cdP < 2 ^ w := packPost2_lt_of_add_lt hCd_w
  have hRp_w : roleP + 9 * (cf.nX * (cf.G.d * Q)) < 2 ^ w := lt_of_le_of_lt hRpEnd hcd_lt_w
  have hRp_lt_w : roleP < 2 ^ w := packPost2_lt_of_add_lt hRp_w
  have hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w := lt_of_le_of_lt hGpEnd hRp_lt_w
  have hPp_w : phiP + cf.nX < 2 ^ w := lt_of_le_of_lt hPpEnd hRp_lt_w
  have hxLo_ge : roleP ≤ xLo := Nat.le_add_right _ _
  have hxLo300 : 300 ≤ xLo := le_trans hRp300 hxLo_ge
  have hxHi_le : xHi ≤ cdP :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 9
      (Nat.mul_le_mul_right (cf.G.d * Q) ix.isLt)) roleP) hRpEnd
  let InvH : ℕ → (ℕ → ℕ) → Prop := fun hi wh =>
    (∀ (h₀ : Fin cf.G.d), h₀.val < hi → ∀ q : Fin Q,
      pp2_roleRowOK wh roleP P cf.eX ℓ ix h₀ q) ∧
    ∀ x, 32 ≤ x → x ∉ pp2_roleHLoopClobs → (x < xLo ∨ xHi ≤ x) → wh x = wm x
  refine packPost2_spec_mono le_rfl
    (packPost2_spec_for0_c hw dvJ dvJBnd (2 ^ m) (by decide) (by decide) (by decide)
      (stepC := 100 * w + 1600 + (150 + Q * (100 * w + 5910 + 200))) hwm hdw InvH ?_ ?_ ?_) ?_
  · intro hi a b hf ⟨h1, h2⟩
    exact ⟨fun h₀ hh q => pp2_roleRowOK_frame (h1 h₀ hh q) fun z hz _ =>
        packPost2_fr2_heap hf (by decide) (by decide)
          (le_trans (packPost2_ge_add hRp300 _) hz),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (h2 x hx hn hrg)⟩
  · exact ⟨fun _ hh => absurd hh (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro hi hhi wh hwh hxh hbh ⟨hrows, hfr⟩
    have hhi' : hi < cf.G.d := hd ▸ hhi
    let h₀ : Fin cf.G.d := ⟨hi, hhi'⟩
    have hxh_eq : ix.val * 2 ^ m + hi = ix.val * cf.G.d + hi :=
      congrArg (fun d => ix.val * d + hi) hd.symm
    have hidx : ix.val * cf.G.d + hi < cf.nX * cf.G.d := packPost2_mul_add_lt ix.isLt hhi'
    have hent_le : graphP + 6 * (ix.val * cf.G.d + hi) + 6 ≤ roleP :=
      packPost2_stride_le hidx hGpEnd
    set ent := graphP + 6 * (ix.val * cf.G.d + hi)
    have hent300 : 300 ≤ ent := packPost2_ge_add hGp300 _
    have hent0_r : ent + 0 < roleP := packPost2_off_lt (by decide) hent_le
    have hent2_r : ent + 2 < roleP := packPost2_off_lt (by decide) hent_le
    obtain ⟨hg0, _, hg2, _, _, _⟩ := hG ix h₀
    set base := (ix.val * cf.G.d + hi) * Q
    have hbase_le : base + Q ≤ cf.nX * (cf.G.d * Q) := by
      have : (ix.val * cf.G.d + hi + 1) * Q ≤ (cf.nX * cf.G.d) * Q :=
        Nat.mul_le_mul_right Q hidx
      rwa [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
    have hbase_w : base < 2 ^ w := by
      have h1 : base ≤ cf.nX * (cf.G.d * Q) := packPost2_le_of_add_le hbase_le
      have h2 : cf.nX * (cf.G.d * Q) ≤ 9 * (cf.nX * (cf.G.d * Q)) :=
        Nat.le_mul_of_pos_left _ (by decide)
      exact lt_of_le_of_lt (le_trans (le_trans h1 h2) (Nat.le_add_left _ roleP)) hRp_w
    have hidx_w : ix.val * cf.G.d + hi < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ P.lanePackQ_pos) hbase_w
    have hstepC : 550 + (650 + (200 + ((100 * w + 200) +
        (150 + Q * (100 * w + 5910 + 200))))) ≤
        100 * w + 1600 + (150 + Q * (100 * w + 5910 + 200)) := le_of_eq (by ring)
    have hG_wh : wh dvCurGraph = graphP :=
      (packPost2_fr_cl_reg hfr hxLo300 (by decide) (by decide)).trans hrG
    have hI_wh : wh dvI = ix.val :=
      (packPost2_fr_cl_reg hfr hxLo300 (by decide) (by decide)).trans hrI
    refine packPost2_spec_seq_le hw1 hstepC hwh
      (packPost2HSetEntry_spec hw dvCurGraph m dvTmp1 dvI dvJ (by decide) (by decide)
        (by decide) (by decide) (by decide) hwh hG_wh hI_wh hxh hm_w
        (by rw [hxh_eq]; exact lt_trans (Nat.add_zero ent ▸ hent0_r) hRp_lt_w)) ?_
    intro w1 hw1' ⟨v1, f1⟩
    rw [hxh_eq] at v1
    refine packPost2_spec_seq hw1 hw1'
      (pp2_hLoadArcTG_spec hw m 0 2 dvTmp5 dvTmp6 dvTmp7 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hDp_w hbits_w hw1' v1 hent300 (lt_trans hent0_r hRp_lt_w) (lt_trans hent2_r hRp_lt_w)
        ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hent300 0)).trans
          ((packPost2_fr_cl_rg_heap hfr (by decide) (packPost2_ge_add hent300 0)
            (Or.inl (lt_of_lt_of_le hent0_r hxLo_ge))).trans
              ((congrArg wm (Nat.add_zero ent)).trans hg0)))
        ((packPost2_fr_heap f1 (by decide) (packPost2_ge_add hent300 2)).trans
          ((packPost2_fr_cl_rg_heap hfr (by decide) (packPost2_ge_add hent300 2)
            (Or.inl (lt_of_lt_of_le hent2_r hxLo_ge))).trans hg2))) ?_
    intro w2 hw2' ⟨vb0, _, vb1, vb2, f2⟩
    have hfr2 : ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp4, dvTmp5, dvTmp6, dvTmp7] : List ℕ) →
        w2 x = wh x := fun x hx hn =>
      (f2 x hx (packPost2_notMem_sub (by decide) hn)).trans
        (f1 x hx (packPost2_ne_of_notMem (by decide) hn))
    refine packPost2_spec_seq hw1 hw2'
      (packPost2_aShlAdd hw dvAux3 dvI m dvJ (by decide) (by decide) hw2'
        ((hfr2 dvI (by decide) (by decide)).trans hI_wh)
        ((hfr2 dvJ (by decide) (by decide)).trans hxh) hm_w (hxh_eq.symm ▸ hidx_w)) ?_
    intro w3 hw3' ⟨v3, f3⟩
    rw [hxh_eq] at v3
    refine packPost2_spec_seq hw1 hw3'
      (packPost2_aMulC hw dvAux3 dvAux3 Q (by decide) hw3' v3 hQh hbase_w) ?_
    intro w4 hw4' ⟨v4, f4⟩
    have hfr4 : ∀ x, 32 ≤ x →
        x ∉ ([dvTmp1, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvAux3] : List ℕ) → w4 x = wh x :=
      fun x hx hn => (f4 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
        ((f3 x hx (packPost2_ne_of_notMem (by decide) hn)).trans
          (hfr2 x hx (packPost2_notMem_sub (by decide) hn)))
    let hLo := roleP + 9 * base
    let hHi := roleP + 9 * (base + Q)
    have hhLo_ge : xLo ≤ hLo := by
      refine Nat.add_le_add_left (Nat.mul_le_mul_left 9 ?_) roleP
      dsimp only [base]; rw [Nat.add_mul, Nat.mul_assoc]; exact Nat.le_add_right _ _
    have hhHi_le : hHi ≤ xHi := by
      refine Nat.add_le_add_left (Nat.mul_le_mul_left 9 ?_) roleP
      have h1 : (ix.val * cf.G.d + (hi + 1)) * Q ≤ (ix.val * cf.G.d + cf.G.d) * Q :=
        Nat.mul_le_mul_right Q (Nat.add_le_add_left hhi' _)
      have e1 : base + Q = (ix.val * cf.G.d + (hi + 1)) * Q := by dsimp only [base]; ring
      have e2 : (ix.val * cf.G.d + cf.G.d) * Q = (ix.val + 1) * (cf.G.d * Q) := by ring
      rwa [e1, ← e2]
    have hhLo300 : 300 ≤ hLo := le_trans hxLo300 hhLo_ge
    let InvQ : ℕ → (ℕ → ℕ) → Prop := fun qi wq =>
      (∀ q : Fin Q, q.val < qi → pp2_roleRowOK wq roleP P cf.eX ℓ ix h₀ q) ∧
      ∀ x, 32 ≤ x → x ∉ pp2_roleQLoopClobs → (x < hLo ∨ hHi ≤ x) → wq x = w4 x
    refine packPost2_spec_mono le_rfl
      (packPost2_spec_for0_c hw dvQ dvQBnd Q (by decide) (by decide) (by decide)
        (stepC := 100 * w + 5910) hw4' hQw InvQ ?_ ?_ ?_) ?_
    · intro qi a b hf ⟨a1, a2⟩
      exact ⟨fun q hq => pp2_roleRowOK_frame (a1 q hq) fun z hz _ =>
          packPost2_fr2_heap hf (by decide) (by decide)
            (le_trans (packPost2_ge_add hRp300 _) hz),
        fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
          (packPost2_ne_of_notMem (by decide) hn)).trans (a2 x hx hn hrg)⟩
    · exact ⟨fun _ hq => absurd hq (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    · intro qi hqi wq hwq hxq hbq ⟨qrows, qfr⟩
      have hq_wm : ∀ x, 32 ≤ x → x ∉ pp2_roleHLoopClobs → (x < xLo ∨ xHi ≤ x) →
          wq x = wm x := fun x hx hn hrg =>
        (qfr x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub hhLo_ge hhHi_le hrg)).trans
          ((hfr4 x hx (packPost2_notMem_sub (by decide) hn)).trans (hfr x hx hn hrg))
      have hGq : PackGraphTblMem wq graphP cf :=
        packGraphTblMem_frame hG fun x hx1 hx2 =>
          packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hGp300 hx1)
            (Or.inl (lt_of_lt_of_le hx2 (le_trans hGpEnd hxLo_ge)))
      have hPCq : PackColorMem wq colP phiP cf hd hL :=
        packColorMem_frame hPC
          (fun x hx1 hx2 => packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hCp300 hx1)
            (Or.inl (lt_of_lt_of_le hx2 (le_trans hCpEnd hxLo_ge))))
          (fun x hx1 hx2 => packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hPp300 hx1)
            (Or.inl (lt_of_lt_of_le hx2 (le_trans hPpEnd hxLo_ge))))
      have hBq : pp2_cdBufOK wq cdP P (cf.eX ix) (canonCDList P (cf.eX ix)) :=
        pp2_cdBufOK_frame hBuf fun x hx1 _ =>
          packPost2_fr_cl_rg_heap hq_wm (by decide) (le_trans hCd300 hx1)
            (Or.inr (le_trans hxHi_le hx1))
      have hqr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_roleHLoopClobs → wq s = wm s :=
        fun _ hs hn => packPost2_fr_cl_reg hq_wm hxLo300 hs hn
      have hq4 : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_roleQLoopClobs → wq s = w4 s :=
        fun _ hs hn => packPost2_fr_cl_reg qfr hhLo300 hs hn
      have h42 : ∀ s, 32 ≤ s → s ≠ dvAux3 → w4 s = w2 s :=
        fun s hs h => (f4 s hs h).trans (f3 s hs h)
      refine packPost2_spec_mono le_rfl
        (pp2_hFillRoleQ_spec hw hd hL ℓ hGp300 hGp_w hCp300 hPp300 hPp_w hRp300 hRp_w hCd300 hCd_w
          hDp_w hbits_w ix h₀ ⟨qi, hqi⟩ hwq hGq hPCq hBq
          ((hqr dvCurGraph (by decide) (by decide)).trans hrG)
          ((hqr dvPhiArrPtr (by decide) (by decide)).trans hrP)
          ((hqr dvChildV (by decide) (by decide)).trans hrR)
          ((hqr dvOpsDst (by decide) (by decide)).trans hrCd)
          ((hqr dvI (by decide) (by decide)).trans hrI)
          ((hq4 dvJ (by decide) (by decide)).trans ((hfr4 dvJ (by decide) (by decide)).trans hxh))
          hxq
          ((hq4 dvAux3 (by decide) (by decide)).trans v4)
          ((hq4 dvTmp5 (by decide) (by decide)).trans ((h42 dvTmp5 (by decide) (by decide)).trans
            vb0))
          ((hq4 dvTmp6 (by decide) (by decide)).trans ((h42 dvTmp6 (by decide) (by decide)).trans
            vb1))
          ((hq4 dvTmp7 (by decide) (by decide)).trans ((h42 dvTmp7 (by decide) (by decide)).trans
            vb2))
          ((hqr dvTmp8 (by decide) (by decide)).trans hrPhiX)) ?_
      intro wq' ⟨hrok, fq'⟩
      have hrLo : hLo ≤ roleP + 9 * (base + qi) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.le_add_right base qi)) roleP
      have hrHi : roleP + 9 * (base + qi) + 9 ≤ hHi :=
        packPost2_stride_le (Nat.add_lt_add_left hqi base) le_rfl
      refine ⟨(packPost2_fr_cl_reg fq' (le_trans hhLo300 hrLo) (by decide) (by decide)).trans hxq,
        (packPost2_fr_cl_reg fq' (le_trans hhLo300 hrLo) (by decide) (by decide)).trans hbq,
        fun q' hq' => ?_,
        fun x hx hn hrg => (fq' x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub hrLo hrHi hrg)).trans (qfr x hx hn hrg)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | heq
      · refine pp2_roleRowOK_frame (qrows q' hlt) fun z hz1 hz2 =>
          packPost2_fr_cl_rg_heap fq' (by decide)
            (le_trans (packPost2_ge_add hRp300 _) hz1)
            (packPost2_stride_disj (fun h => Nat.ne_of_lt hlt (Nat.add_left_cancel h)) hz1 hz2)
      · have : q' = ⟨qi, hqi⟩ := Fin.ext heq
        exact this ▸ hrok
    · intro w5 ⟨qrows, qfr⟩
      refine ⟨(packPost2_fr_cl_reg qfr hhLo300 (by decide) (by decide)).trans
          ((hfr4 dvJ (by decide) (by decide)).trans hxh),
        (packPost2_fr_cl_reg qfr hhLo300 (by decide) (by decide)).trans
          ((hfr4 dvJBnd (by decide) (by decide)).trans hbh),
        fun h' hh' q' => ?_,
        fun x hx hn hrg => (qfr x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub hhLo_ge hhHi_le hrg)).trans
          ((hfr4 x hx (packPost2_notMem_sub (by decide) hn)).trans (hfr x hx hn hrg))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh' with hlt | heq
      · have hidx_lt : (ix.val * cf.G.d + h'.val) * Q + q'.val < base := by
          have := packPost2_mul_add_lt (Nat.add_lt_add_left hlt (ix.val * cf.G.d)) q'.isLt
          exact this
        refine pp2_roleRowOK_frame (hrows h' hlt q') fun z hz1 hz2 => ?_
        have hz300 : 300 ≤ z := le_trans (packPost2_ge_add hRp300 _) hz1
        have hz_lt : z < hLo := lt_of_lt_of_le hz2 (packPost2_stride_le hidx_lt le_rfl)
        exact (packPost2_fr_cl_rg_heap qfr (by decide) hz300 (Or.inl hz_lt)).trans
          (packPost2_fr_cl_heap hfr4 (by decide) hz300)
      · have : h' = h₀ := Fin.ext heq
        exact this ▸ qrows q' q'.isLt
  · intro w' ⟨hrows, hfr⟩
    exact ⟨fun h₀ q => hrows h₀ (hd ▸ h₀.isLt) q, hfr⟩

lemma packPost2HBuildRoleTbl_spec {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m L'' : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (ℓ : Bool) {graphP colP phiP roleP cdP : ℕ}
    (hGp300 : 300 ≤ graphP) (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ roleP)
    (hCp300 : 300 ≤ colP) (hCpEnd : colP + cf.nX ≤ roleP)
    (hPp300 : 300 ≤ phiP) (hPpEnd : phiP + cf.nX ≤ roleP)
    (hRpEnd : roleP + 9 * (cf.nX * (cf.G.d * lanePackQ (2 ^ m))) ≤ cdP)
    (hCd_w : cdP + 2 * lanePackQ (2 ^ m) < 2 ^ w)
    (hDp_w : lanePackDPrime m < 2 ^ w) (hbits_w : lanePackBits m < w)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hG : PackGraphTblMem wm graphP cf) (hPC : PackColorMem wm colP phiP cf hd hL)
    (hrNX : wm dvCurNX = cf.nX) (hrG : wm dvCurGraph = graphP)
    (hrC : wm dvColArrPtr = colP) (hrP : wm dvPhiArrPtr = phiP)
    (hrR : wm dvChildV = roleP) (hrCd : wm dvOpsDst = cdP) :
    packPost2Spec w R A u Dc (packPost2HBuildRoleTbl m ℓ)
      (packPost2RoleTblCost m cf.nX w) wm
      (fun w' => packPost2RoleTblMem w' roleP (canonPackSetup cf.G hd hL cf.eX) cf.eX ℓ ∧
        ∀ x, 32 ≤ x → x ∉ packPost2RoleTblClobs →
          (x < roleP ∨ cdP + 2 * lanePackQ (2 ^ m) ≤ x) → w' x = wm x) := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let Q := lanePackQ (2 ^ m)
  have hw1 : 1 ≤ w := le_trans (by decide) hw
  have hm_w : m < w := (packPost2_bits_lt_w hbits_w).1
  have hRp300 : 300 ≤ roleP := le_trans hGp300 (packPost2_le_of_add_le hGpEnd)
  have hRp_cd : roleP ≤ cdP := packPost2_le_of_add_le hRpEnd
  have hCd300 : 300 ≤ cdP := le_trans hRp300 hRp_cd
  have hcd_lt_w : cdP < 2 ^ w := packPost2_lt_of_add_lt hCd_w
  let hLoopC := 150 + 2 ^ m * (100 * w + 1600 + (150 + Q * (100 * w + 5910 + 200)) + 200)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun xi wx =>
    (∀ ix : Fin cf.nX, ix.val < xi → ∀ (h₀ : Fin cf.G.d) (q : Fin Q),
      pp2_roleRowOK wx roleP P cf.eX ℓ ix h₀ q) ∧
    ∀ x, 32 ≤ x → x ∉ packPost2RoleTblClobs →
      (x < roleP ∨ cdP + 2 * Q ≤ x) → wx x = wm x
  refine packPost2_spec_mono (pp2_roleTbl_cost_le m cf.nX w)
    (packPost2_spec_for0_v hw dvI dvIBnd dvCurNX (by decide) (by decide) (by decide)
      (by decide) (by decide) (stepC := pp2_cdBufCost m + 150 + hLoopC) hwm hrNX Inv ?_ ?_ ?_) ?_
  · intro xi a b hf ⟨h1, h2⟩
    exact ⟨fun ix hix h₀ q => pp2_roleRowOK_frame (h1 ix hix h₀ q) fun z hz _ =>
        packPost2_fr2_heap hf (by decide) (by decide)
          (le_trans (packPost2_ge_add hRp300 _) hz),
      fun x hx hn hrg => (hf x hx (packPost2_ne_of_notMem (by decide) hn)
        (packPost2_ne_of_notMem (by decide) hn)).trans (h2 x hx hn hrg)⟩
  · exact ⟨fun _ hix => absurd hix (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  · intro xi hxi wx hwx hxx hbx ⟨xrows, xfr⟩
    let ix : Fin cf.nX := ⟨xi, hxi⟩
    have hGx : PackGraphTblMem wx graphP cf :=
      packGraphTblMem_frame hG fun x hx1 hx2 =>
        packPost2_fr_cl_rg_heap xfr (by decide) (le_trans hGp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 hGpEnd))
    have hPCx : PackColorMem wx colP phiP cf hd hL :=
      packColorMem_frame hPC
        (fun x hx1 hx2 => packPost2_fr_cl_rg_heap xfr (by decide) (le_trans hCp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 hCpEnd)))
        (fun x hx1 hx2 => packPost2_fr_cl_rg_heap xfr (by decide) (le_trans hPp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 hPpEnd)))
    have hxr : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ packPost2RoleTblClobs → wx s = wm s :=
      fun _ hs hn => packPost2_fr_cl_reg xfr hRp300 hs hn
    have hstepC : pp2_cdBufCost m + (150 + hLoopC) ≤ pp2_cdBufCost m + 150 + hLoopC :=
      le_of_eq (Nat.add_assoc _ _ _).symm
    refine packPost2_spec_seq_le hw1 hstepC hwx
      (pp2_hBuildCdBuf_spec hw hd hL hGp300 (le_trans hGpEnd hRp_cd) hCp300
        (le_trans hCpEnd hRp_cd) hPp300 (le_trans hPpEnd hRp_cd) hCd_w hDp_w hm_w ix hwx hGx hPCx
        ((hxr dvCurGraph (by decide) (by decide)).trans hrG)
        ((hxr dvColArrPtr (by decide) (by decide)).trans hrC)
        ((hxr dvOpsDst (by decide) (by decide)).trans hrCd) hxx) ?_
    intro w1 hw1' ⟨hBuf1, f1⟩
    have hphi_r : phiP + xi < roleP := packPost2_off_lt hxi hPpEnd
    have hphi_w : phiP + xi < 2 ^ w := lt_trans (lt_of_lt_of_le hphi_r hRp_cd) hcd_lt_w
    refine packPost2_spec_seq hw1 hw1'
      (packPost2_aLoadAddV hw dvTmp8 dvPhiArrPtr dvI (by decide) (by decide) hw1'
        ((packPost2_fr_cl_reg f1 hCd300 (by decide) (by decide)).trans
          ((hxr dvPhiArrPtr (by decide) (by decide)).trans hrP))
        ((packPost2_fr_cl_reg f1 hCd300 (by decide) (by decide)).trans hxx)
        (packPost2_ge32 hPp300) hphi_w
        ((packPost2_fr_cl_rg_heap f1 (by decide) (packPost2_ge_add hPp300 xi)
          (Or.inl (lt_of_lt_of_le hphi_r hRp_cd))).trans (pp2_phi_word_eq hPCx ix))) ?_
    intro w2 hw2' ⟨vphi, f2⟩
    have h2_x : ∀ x, 32 ≤ x → x ∉ pp2_cdBufClobs → (x < cdP ∨ cdP + 2 * Q ≤ x) →
        w2 x = wx x := fun x hx hn hrg =>
      (f2 x hx (packPost2_ne_of_notMem (by decide) hn)).trans (f1 x hx hn hrg)
    have hG2 : PackGraphTblMem w2 graphP cf :=
      packGraphTblMem_frame hGx fun x hx1 hx2 =>
        packPost2_fr_cl_rg_heap h2_x (by decide) (le_trans hGp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans hGpEnd hRp_cd)))
    have hPC2 : PackColorMem w2 colP phiP cf hd hL :=
      packColorMem_frame hPCx
        (fun x hx1 hx2 => packPost2_fr_cl_rg_heap h2_x (by decide) (le_trans hCp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans hCpEnd hRp_cd))))
        (fun x hx1 hx2 => packPost2_fr_cl_rg_heap h2_x (by decide) (le_trans hPp300 hx1)
          (Or.inl (lt_of_lt_of_le hx2 (le_trans hPpEnd hRp_cd))))
    have hBuf2 : pp2_cdBufOK w2 cdP P (cf.eX ix) (canonCDList P (cf.eX ix)) :=
      pp2_cdBufOK_frame hBuf1 fun x hx1 _ =>
        packPost2_fr_heap f2 (by decide) (le_trans hCd300 hx1)
    have h2r : ∀ s, 32 ≤ s ∧ s < 300 → s ∉ pp2_cdBufClobs → w2 s = wx s :=
      fun _ hs hn => packPost2_fr_cl_reg h2_x hCd300 hs hn
    refine packPost2_spec_mono le_rfl
      (pp2_hFillRoleH_spec hw hd hL ℓ hGp300 hGpEnd hCp300 hCpEnd hPp300 hPpEnd hRpEnd hCd_w
        hDp_w hbits_w ix hw2' hG2 hPC2 hBuf2
        ((h2r dvCurGraph (by decide) (by decide)).trans
          ((hxr dvCurGraph (by decide) (by decide)).trans hrG))
        ((h2r dvPhiArrPtr (by decide) (by decide)).trans
          ((hxr dvPhiArrPtr (by decide) (by decide)).trans hrP))
        ((h2r dvChildV (by decide) (by decide)).trans
          ((hxr dvChildV (by decide) (by decide)).trans hrR))
        ((h2r dvOpsDst (by decide) (by decide)).trans
          ((hxr dvOpsDst (by decide) (by decide)).trans hrCd))
        ((h2r dvI (by decide) (by decide)).trans hxx) vphi) ?_
    intro w3 ⟨hrows3, f3⟩
    have hxLo300 : 300 ≤ roleP + 9 * (xi * (cf.G.d * Q)) := packPost2_ge_add hRp300 _
    have hxHi_le : roleP + 9 * ((xi + 1) * (cf.G.d * Q)) ≤ cdP + 2 * Q :=
      le_trans (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 9
        (Nat.mul_le_mul_right (cf.G.d * Q) hxi)) roleP) hRpEnd) (Nat.le_add_right _ _)
    refine ⟨(packPost2_fr_cl_reg f3 hxLo300 (by decide) (by decide)).trans
        ((h2r dvI (by decide) (by decide)).trans hxx),
      (packPost2_fr_cl_reg f3 hxLo300 (by decide) (by decide)).trans
        ((h2r dvIBnd (by decide) (by decide)).trans hbx),
      fun ix' hix' h₀ q => ?_,
      fun x hx hn hrg => (f3 x hx (packPost2_notMem_sub (by decide) hn)
        (packPost2_rg_sub (Nat.le_add_right _ _) hxHi_le hrg)).trans
        ((h2_x x hx (packPost2_notMem_sub (by decide) hn)
          (packPost2_rg_sub hRp_cd le_rfl hrg)).trans (xfr x hx hn hrg))⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hix' with hlt | heq
    · have hidx_lt : (ix'.val * cf.G.d + h₀.val) * Q + q.val < xi * (cf.G.d * Q) := by
        have h := packPost2_mul_add_lt (packPost2_mul_add_lt hlt h₀.isLt) q.isLt
        rwa [Nat.mul_assoc] at h
      have hxLo_cd : roleP + 9 * (xi * (cf.G.d * Q)) ≤ cdP :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 9
          (Nat.mul_le_mul_right (cf.G.d * Q) (le_of_lt hxi))) roleP) hRpEnd
      refine pp2_roleRowOK_frame (xrows ix' hlt h₀ q) fun z hz1 hz2 => ?_
      have hz300 : 300 ≤ z := le_trans (packPost2_ge_add hRp300 _) hz1
      have hz_lt : z < roleP + 9 * (xi * (cf.G.d * Q)) :=
        lt_of_lt_of_le hz2 (packPost2_stride_le hidx_lt le_rfl)
      exact (packPost2_fr_cl_rg_heap f3 (by decide) hz300 (Or.inl hz_lt)).trans
        (packPost2_fr_cl_rg_heap h2_x (by decide) hz300
          (Or.inl (lt_of_lt_of_le hz_lt hxLo_cd)))
    · have : ix' = ix := Fin.ext heq
      exact this ▸ hrows3 h₀ q
  · intro w' ⟨xrows, xfr⟩
    exact ⟨fun ix h₀ q => xrows ix ix.isLt h₀ q, xfr⟩

end PackPost2RoleRank

end Superlinear.CompressionBridge
