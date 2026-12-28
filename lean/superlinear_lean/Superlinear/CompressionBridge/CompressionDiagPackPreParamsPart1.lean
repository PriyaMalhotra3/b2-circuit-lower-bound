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
# Compression-to-Diag Parameter Builders for `canonPack` Moves 1–4 (Part 1)

Compiles the parameter arrays and output register slots consumed by `hBuildMerge` (`St1`),
`hBuildCoarsen` (`St2`), `hBuildRefine` (`St3`), and `hBuildFlip` (`St4`) for a `canonPack`
step of degree `d = 2 ^ m` and lane length `L = lanePackBits m + L''`.

None of Moves 1–4 inspect `P.slotEquiv` or `P.phi`, so all four `MemStmt` builders depend only
on `m : ℕ` (never on `cf`, `L''`, `w`, `b`, `hpLo`, or `CanonEquivMemOK`).

Part 1 holds shared size formulas, pure lemmas, `MemStmt` micro-lemmas, shared
`NewPos` encode/decode subroutines, `hBuildPackSt4Params`, and `hBuildPackSt1Params`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Shared Size Formulas, Parameter Bounds, and Pure `canonPack` Facts -/

section PackPrePure

/-- `log₂ (lanePackJ (2 ^ m))`. -/
abbrev packPreLogJ (m : ℕ) : ℕ := Nat.log 2 (lanePackJ (2 ^ m))

/-- Number of packed host positions `nX * J * 2 ^ L''`. -/
def packPreNumNP (m nX L'' : ℕ) : ℕ := nX * lanePackJ (2 ^ m) * 2 ^ L''

/-- Number of bundles `nX * 2 ^ m * J * 2 ^ L''`. -/
def packPreNumB (m nX L'' : ℕ) : ℕ := nX * 2 ^ m * lanePackJ (2 ^ m) * 2 ^ L''

/-- Number of bundle pieces `packPreNumB * Q`. -/
def packPreNumP (m nX L'' : ℕ) : ℕ := packPreNumB m nX L'' * lanePackQ (2 ^ m)

/-- Number of old lane positions `nX * 2 ^ (lanePackBits m + L'')`. -/
def packPreNumV0 (m nX L'' : ℕ) : ℕ := nX * 2 ^ (lanePackBits m + L'')

/-- Number of old lane arcs `packPreNumV0 * 2 ^ m`. -/
def packPreNumA0 (m nX L'' : ℕ) : ℕ := packPreNumV0 m nX L'' * 2 ^ m

/-- Number of phase-1 positions `numNP + (numV0 + numP * 2)`. -/
def packPreNumV1 (m nX L'' : ℕ) : ℕ :=
  packPreNumNP m nX L'' + (packPreNumV0 m nX L'' + packPreNumP m nX L'' * 2)

/-- Predicate marking the persistent scalar slots that parameter builders must never clobber. -/
def packPreIsPersistent (x : ℕ) : Bool :=
  decide ((32 ≤ x ∧ x ≤ 48) ∨ (50 ≤ x ∧ x ≤ 60) ∨ (63 ≤ x ∧ x ≤ 75) ∨
    x = 164 ∨ (200 ≤ x ∧ x ≤ 211) ∨ (218 ≤ x ∧ x ≤ 219) ∨
    x = 265 ∨ (270 ≤ x ∧ x ≤ 273) ∨ x = 276)

lemma packPre_two_mul_lt_two_pow : ∀ k, 4 ≤ k → 2 * k < 2 ^ k
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := packPre_two_mul_lt_two_pow (k + 4) (by omega)
    have hp : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by rw [pow_succ']
    omega

lemma packPre_two_pow_logJ (m : ℕ) : 2 ^ packPreLogJ m = lanePackJ (2 ^ m) :=
  (packColor_lanePackJ_eq_pow (2 ^ m)).symm

lemma packPre_bigK_eq_pow (m : ℕ) : lanePackBigK (2 ^ m) = 2 ^ (2 * m + 2) := by
  rw [lanePackBigK_eq, pow_add, pow_mul']
  ring

lemma packPre_Q_pos (m : ℕ) : 0 < lanePackQ (2 ^ m) := by
  rw [lanePackQ_eq]
  have : 0 < 2 ^ m := Nat.two_pow_pos m
  positivity

lemma packPre_Q_lt_K (m : ℕ) : lanePackQ (2 ^ m) < 2 ^ (2 * m + 2) := by
  rw [← packPre_bigK_eq_pow, lanePackQ_eq, lanePackBigK_eq]
  have : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
  omega

lemma packPre_Q_lt_J (m : ℕ) : lanePackQ (2 ^ m) < lanePackJ (2 ^ m) :=
  lt_trans (packPre_Q_lt_K m) (packColor_two_pow_shift_lt_lanePackJ m)

lemma packPre_d_lt_J (m : ℕ) : 2 ^ m < lanePackJ (2 ^ m) :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : m ≤ m + 2))
    (packColor_two_pow_add_two_lt_lanePackJ m)

lemma packPre_m_lt_J (m : ℕ) : m < lanePackJ (2 ^ m) :=
  lt_trans Nat.lt_two_pow_self (packPre_d_lt_J m)

lemma packPre_m2_lt_J (m : ℕ) : m + 2 < lanePackJ (2 ^ m) :=
  lt_trans Nat.lt_two_pow_self (packColor_two_pow_add_two_lt_lanePackJ m)

lemma packPre_logJ_ge4 (m : ℕ) : 4 ≤ packPreLogJ m := by
  by_contra h
  have hle : 2 ^ packPreLogJ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [packPre_two_pow_logJ] at hle
  have := packColor_twelve_lt_lanePackJ m
  omega

lemma packPre_shift_lt_logJ (m : ℕ) : 2 * m + 2 < packPreLogJ m := by
  refine (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_
  rw [packPre_two_pow_logJ]
  exact packColor_two_pow_shift_lt_lanePackJ m

lemma packPre_logJ_lt_J (m : ℕ) : packPreLogJ m < lanePackJ (2 ^ m) := by
  rw [← packPre_two_pow_logJ]
  exact Nat.lt_two_pow_self

lemma packPre_bits_eq (m : ℕ) : lanePackBits m = 2 * m + 2 + packPreLogJ m := by
  dsimp only [lanePackBits, packPreLogJ]
  omega

lemma packPre_bits_lt_J (m : ℕ) : lanePackBits m < lanePackJ (2 ^ m) := by
  have hs := packPre_shift_lt_logJ m
  have h4 := packPre_logJ_ge4 m
  have h2 := packPre_two_mul_lt_two_pow (packPreLogJ m) h4
  rw [packPre_two_pow_logJ] at h2
  rw [packPre_bits_eq]
  omega

lemma packPre_two_pow_bits (m : ℕ) :
    2 ^ lanePackBits m = 2 ^ (2 * m + 2) * lanePackJ (2 ^ m) := by
  rw [packPre_bits_eq, pow_add, packPre_two_pow_logJ]

lemma packPre_numB_eq (m nX L'' : ℕ) :
    packPreNumB m nX L'' = packPreNumNP m nX L'' * 2 ^ m := by
  dsimp only [packPreNumB, packPreNumNP]
  ring

lemma packPre_numV0_eq (m nX L'' : ℕ) :
    packPreNumV0 m nX L'' = packPreNumNP m nX L'' * 2 ^ (2 * m + 2) := by
  dsimp only [packPreNumV0, packPreNumNP]
  rw [pow_add, packPre_two_pow_bits]
  ring

lemma packPre_numA0_eq (m nX L'' : ℕ) :
    packPreNumA0 m nX L'' = packPreNumB m nX L'' * 2 ^ (2 * m + 2) := by
  dsimp only [packPreNumA0]
  rw [packPre_numV0_eq, packPre_numB_eq]
  ring

lemma packPre_numNP_le_numB (m nX L'' : ℕ) :
    packPreNumNP m nX L'' ≤ packPreNumB m nX L'' := by
  rw [packPre_numB_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)

lemma packPre_numB_le_numP (m nX L'' : ℕ) :
    packPreNumB m nX L'' ≤ packPreNumP m nX L'' :=
  Nat.le_mul_of_pos_right _ (packPre_Q_pos m)

lemma packPre_nX_mul_J_le_numNP (m nX L'' : ℕ) :
    nX * lanePackJ (2 ^ m) ≤ packPreNumNP m nX L'' :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L'')

lemma packPre_nX_le_numNP (m nX L'' : ℕ) : nX ≤ packPreNumNP m nX L'' :=
  le_trans (Nat.le_mul_of_pos_right _ (by have := packColor_twelve_lt_lanePackJ m; omega))
    (packPre_nX_mul_J_le_numNP m nX L'')

lemma packPre_L_bounds {m L L'' w : ℕ} (hL : L = lanePackBits m + L'')
    (h2L : 2 ^ L < 2 ^ w) :
    L < w ∧ L'' < w ∧ lanePackBits m < w ∧ packPreLogJ m < w ∧
      2 * m + 2 < w ∧ m + 2 < w ∧ m < w ∧
      lanePackJ (2 ^ m) < 2 ^ (w - 1) ∧ 2 * lanePackQ (2 ^ m) < 2 ^ w := by
  have hLw : L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L
  have hb := packPre_bits_eq m
  have hJ_le : 4 * lanePackJ (2 ^ m) ≤ 2 ^ L := by
    rw [hL, pow_add, packPre_two_pow_bits]
    have h4 : 4 ≤ 2 ^ (2 * m + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 2 ^ L'' := Nat.one_le_two_pow
    calc 4 * lanePackJ (2 ^ m)
        ≤ 2 ^ (2 * m + 2) * lanePackJ (2 ^ m) := Nat.mul_le_mul_right _ h4
      _ ≤ 2 ^ (2 * m + 2) * lanePackJ (2 ^ m) * 2 ^ L'' := Nat.le_mul_of_pos_right _ h1
  have hw1 : 1 ≤ w := by omega
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw1]
  have hQ := packPre_Q_lt_J m
  exact ⟨hLw, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma packPre_mul_add_lt {a b M N : ℕ} (ha : a < M) (hb : b < N) :
    a * N + b < M * N := by
  calc a * N + b < a * N + N := Nat.add_lt_add_left hb _
    _ = (a + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N ha

lemma packPre_and_mask_eq_mod (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

lemma packPre_and_J_eq_mod (m x : ℕ) :
    x &&& (lanePackJ (2 ^ m) - 1) = x % lanePackJ (2 ^ m) := by
  rw [← packPre_two_pow_logJ m, packPre_and_mask_eq_mod]

lemma packPre_div_mod_mul_add {a b N : ℕ} (hb : b < N) :
    (a * N + b) / N = a ∧ (a * N + b) % N = b := by
  have hN : 0 < N := Nat.zero_lt_of_lt hb
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

lemma packPre_natToVec_mod (k x : ℕ) : natToVec k (x % 2 ^ k) = natToVec k x := by
  funext i
  simp only [natToVec, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]

lemma packPre_natToVec_shr (k a x : ℕ) (i : Fin k) :
    natToVec k (x >>> a) i = if x.testBit (a + i.val) then 1 else 0 := by
  simp only [natToVec, Nat.testBit_shiftRight]

lemma packPre_zmod2_sub_eq_add {k : ℕ} (a b : Fin k → ZMod 2) : a - b = a + b := by
  have hz : ∀ x y : ZMod 2, x - y = x + y := by decide
  exact funext fun i => hz (a i) (b i)

lemma packPre_canonTagEquiv_apply (m : ℕ) (j : Fin (lanePackJ (2 ^ m))) :
    canonTagEquiv m j = natToVec (packPreLogJ m) j.val := rfl

lemma packPre_laneEquiv_coord_U {G : LaneBaseGraph} (P : LanePackSetup G)
    (v : G.Lane) (i : Fin (P.m + 2)) :
    (P.laneEquiv v).1 i = v ⟨i.val, by have := P.hL; have := i.isLt; omega⟩ := by
  change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
    (Fin.castAdd (Nat.log 2 (lanePackJ (2 ^ P.m))) (Fin.castAdd P.m i)))) = _
  congr 1

lemma packPre_laneEquiv_coord_s {G : LaneBaseGraph} (P : LanePackSetup G)
    (v : G.Lane) (i : Fin P.m) :
    (P.laneEquiv v).2.1 i = v ⟨P.m + 2 + i.val, by have := P.hL; have := i.isLt; omega⟩ := by
  change v (Fin.cast P.hL.symm (Fin.castAdd P.L'
    (Fin.castAdd (Nat.log 2 (lanePackJ (2 ^ P.m))) (Fin.natAdd (P.m + 2) i)))) = _
  congr 1

lemma packPre_laneEquiv_coord_j {G : LaneBaseGraph} (P : LanePackSetup G)
    (v : G.Lane) (i : Fin (Nat.log 2 (lanePackJ (2 ^ P.m)))) :
    (P.laneEquiv v).2.2.1 i =
      v ⟨2 * P.m + 2 + i.val, by have := P.hL; have := i.isLt; omega⟩ := by
  change v (Fin.cast P.hL.symm (Fin.castAdd P.L' (Fin.natAdd (P.m + 2 + P.m) i))) = _
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma packPre_laneEquiv_coord_g {G : LaneBaseGraph} (P : LanePackSetup G)
    (v : G.Lane) (i : Fin P.L') :
    (P.laneEquiv v).2.2.2 i =
      v ⟨lanePackBits P.m + i.val, by
        have := P.hL; have := i.isLt; dsimp only [lanePackBits]; omega⟩ := by
  change v (Fin.cast P.hL.symm
    (Fin.natAdd ((P.m + 2) + P.m + Nat.log 2 (lanePackJ (2 ^ P.m))) i)) = _
  congr 1

lemma packPre_laneEquiv_natToVec {G : LaneBaseGraph} (P : LanePackSetup G) (n : ℕ) :
    P.laneEquiv (natToVec G.L n) =
      (natToVec (P.m + 2) n,
       natToVec P.m (n >>> (P.m + 2)),
       natToVec (packPreLogJ P.m) (n >>> (2 * P.m + 2)),
       natToVec P.L' (n >>> lanePackBits P.m)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; dsimp only; rw [packPre_laneEquiv_coord_U]; rfl
  · funext i; dsimp only; rw [packPre_laneEquiv_coord_s, packPre_natToVec_shr]; rfl
  · funext i; dsimp only; rw [packPre_laneEquiv_coord_j, packPre_natToVec_shr]; rfl
  · funext i; dsimp only; rw [packPre_laneEquiv_coord_g, packPre_natToVec_shr]; rfl

lemma packPre_laneEquiv_j_val {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    ((canonTagEquiv P.m).symm (P.laneEquiv v).2.2.1).val =
      ((finVecEquiv G.L v).val >>> (2 * P.m + 2)) &&& (lanePackJ (2 ^ P.m) - 1) := by
  have hv : v = natToVec G.L (vecToNat v) := (natToVec_vecToNat v).symm
  have hj : (P.laneEquiv v).2.2.1 = natToVec (packPreLogJ P.m) (vecToNat v >>> (2 * P.m + 2)) := by
    conv_lhs => rw [hv, packPre_laneEquiv_natToVec]
  rw [canonTagEquiv_symm_val, hj, ← packPre_natToVec_mod,
    vecToNat_natToVec_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
    ← packPre_and_mask_eq_mod, packPre_two_pow_logJ]
  rfl

lemma packPre_laneEquiv_g_val {G : LaneBaseGraph} (P : LanePackSetup G) (v : G.Lane) :
    (finVecEquiv P.L' (P.laneEquiv v).2.2.2).val =
      (finVecEquiv G.L v).val >>> lanePackBits P.m := by
  have hv : v = natToVec G.L (vecToNat v) := (natToVec_vecToNat v).symm
  have hg : (P.laneEquiv v).2.2.2 = natToVec P.L' (vecToNat v >>> lanePackBits P.m) := by
    conv_lhs => rw [hv, packPre_laneEquiv_natToVec]
  have hlt : vecToNat v >>> lanePackBits P.m < 2 ^ P.L' := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add]
    have hLeq : lanePackBits P.m + P.L' = G.L := P.hL.symm
    rw [hLeq]
    exact vecToNat_lt v
  change vecToNat (P.laneEquiv v).2.2.2 = vecToNat v >>> lanePackBits P.m
  rw [hg, vecToNat_natToVec_of_lt hlt]

lemma packPre_packLane_lt {m L' u s j g : ℕ}
    (hu : u < 2 ^ (m + 2)) (hs : s < 2 ^ m)
    (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L') :
    u + s * 2 ^ (m + 2) + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m <
      2 ^ (lanePackBits m + L') := by
  have h1 : s * 2 ^ (m + 2) + u < 2 ^ m * 2 ^ (m + 2) := packPre_mul_add_lt hs hu
  have hp1 : 2 ^ m * 2 ^ (m + 2) = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
  rw [hp1] at h1
  have h2 : j * 2 ^ (2 * m + 2) + (s * 2 ^ (m + 2) + u) <
      lanePackJ (2 ^ m) * 2 ^ (2 * m + 2) := packPre_mul_add_lt hj h1
  have hp2 : lanePackJ (2 ^ m) * 2 ^ (2 * m + 2) = 2 ^ lanePackBits m := by
    rw [packPre_two_pow_bits, Nat.mul_comm]
  rw [hp2] at h2
  have h3 : g * 2 ^ lanePackBits m + (j * 2 ^ (2 * m + 2) + (s * 2 ^ (m + 2) + u)) <
      2 ^ L' * 2 ^ lanePackBits m := packPre_mul_add_lt hg h2
  rw [← pow_add, Nat.add_comm L'] at h3
  omega

lemma packPre_laneEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G)
    {u s j g : ℕ} (hu : u < 2 ^ (P.m + 2)) (hs : s < 2 ^ P.m)
    (hj : j < lanePackJ (2 ^ P.m)) (hg : g < 2 ^ P.L') :
    (finVecEquiv G.L (P.laneEquiv.symm
      (natToVec (P.m + 2) u, natToVec P.m s,
       canonTagEquiv P.m ⟨j, hj⟩, natToVec P.L' g))).val =
      u + s * 2 ^ (P.m + 2) + j * 2 ^ (2 * P.m + 2) + g * 2 ^ lanePackBits P.m := by
  set n := u + s * 2 ^ (P.m + 2) + j * 2 ^ (2 * P.m + 2) + g * 2 ^ lanePackBits P.m
  have hp1 : 2 ^ (2 * P.m + 2) = 2 ^ P.m * 2 ^ (P.m + 2) := by rw [← pow_add]; congr 1; omega
  have hp2 : 2 ^ lanePackBits P.m = lanePackJ (2 ^ P.m) * 2 ^ (2 * P.m + 2) := by
    rw [packPre_two_pow_bits, Nat.mul_comm]
  have hn1 : n = (s + (j + g * lanePackJ (2 ^ P.m)) * 2 ^ P.m) * 2 ^ (P.m + 2) + u := by
    dsimp only [n]; rw [hp2, hp1]; ring
  have hd1 := packPre_div_mod_mul_add (a := s + (j + g * lanePackJ (2 ^ P.m)) * 2 ^ P.m) hu
  have hd2 := packPre_div_mod_mul_add (a := j + g * lanePackJ (2 ^ P.m)) hs
  have hd3 := packPre_div_mod_mul_add (a := g) hj
  have hdiv_m2 : n / 2 ^ (P.m + 2) = (j + g * lanePackJ (2 ^ P.m)) * 2 ^ P.m + s := by
    rw [hn1, hd1.1, Nat.add_comm]
  have hdiv_2m2 : n / 2 ^ (2 * P.m + 2) = g * lanePackJ (2 ^ P.m) + j := by
    rw [hp1, Nat.mul_comm (2 ^ P.m), ← Nat.div_div_eq_div_mul, hdiv_m2, hd2.1, Nat.add_comm]
  have hdiv_bits : n / 2 ^ lanePackBits P.m = g := by
    rw [hp2, Nat.mul_comm (lanePackJ (2 ^ P.m)), ← Nat.div_div_eq_div_mul, hdiv_2m2, hd3.1]
  have heq : P.laneEquiv (natToVec G.L n) =
      (natToVec (P.m + 2) u, natToVec P.m s,
       canonTagEquiv P.m ⟨j, hj⟩, natToVec P.L' g) := by
    rw [packPre_laneEquiv_natToVec, packPre_canonTagEquiv_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [← packPre_natToVec_mod (P.m + 2) n, hn1, hd1.2]
    · dsimp only; rw [Nat.shiftRight_eq_div_pow, ← packPre_natToVec_mod P.m, hdiv_m2, hd2.2]
    · dsimp only
      rw [Nat.shiftRight_eq_div_pow, ← packPre_natToVec_mod (packPreLogJ P.m),
        packPre_two_pow_logJ, hdiv_2m2, hd3.2]
    · dsimp only; rw [Nat.shiftRight_eq_div_pow, hdiv_bits]
  have hsymm := congrArg P.laneEquiv.symm heq
  rw [P.laneEquiv.symm_apply_apply] at hsymm
  rw [← hsymm]
  have hn_lt : n < 2 ^ G.L := by
    have hLeq : G.L = lanePackBits P.m + P.L' := P.hL
    rw [hLeq]
    exact packPre_packLane_lt hu hs hj hg
  exact vecToNat_natToVec_of_lt hn_lt

/-- Bitwise XOR parity of the lowest `k` bits of `x`. -/
def packPre_parity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => packPre_parity k x ^^^ ((x >>> k) &&& 1)

lemma packPre_parity_lt_two : ∀ k x, packPre_parity k x < 2
  | 0, _ => by simp [packPre_parity]
  | k + 1, x => by
    have ih := packPre_parity_lt_two k x
    have hb : (x >>> k) &&& 1 < 2 := by
      change (x >>> k) &&& (2 ^ 1 - 1) < 2 ^ 1
      rw [packPre_and_mask_eq_mod]
      exact Nat.mod_lt _ (by decide)
    exact Nat.xor_lt_two_pow (n := 1) ih hb

lemma packPre_shr_and_one (x k : ℕ) :
    (x >>> k) &&& 1 = if x.testBit k then 1 else 0 := by
  change (x >>> k) &&& (2 ^ 1 - 1) = _
  rw [packPre_and_mask_eq_mod, Nat.shiftRight_eq_div_pow]
  have ht : x.testBit k = decide (x / 2 ^ k % 2 = 1) := by
    rw [← Nat.testBit_zero, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero]
  rw [ht]
  have hm := Nat.mod_two_eq_zero_or_one (x / 2 ^ k)
  rcases hm with h | h <;> simp [h]

lemma packPre_dot_eq_parity : ∀ (k c u : ℕ),
    LanePackSetup.dot (natToVec k c) (natToVec k u) = (packPre_parity k (c &&& u) : ZMod 2)
  | 0, _, _ => by simp [LanePackSetup.dot, packPre_parity]
  | k + 1, c, u => by
    unfold LanePackSetup.dot
    rw [Fin.sum_univ_castSucc]
    have ih := packPre_dot_eq_parity k c u
    unfold LanePackSetup.dot at ih
    have hpre : (∑ i : Fin k, natToVec (k + 1) c i.castSucc * natToVec (k + 1) u i.castSucc) =
        ∑ i : Fin k, natToVec k c i * natToVec k u i := rfl
    rw [hpre, ih, packPre_parity, packPre_shr_and_one, Nat.testBit_and]
    have hp := packPre_parity_lt_two k (c &&& u)
    have hlast : natToVec (k + 1) c (Fin.last k) * natToVec (k + 1) u (Fin.last k) =
        ((if (c.testBit k && u.testBit k) = true then 1 else 0 : ℕ) : ZMod 2) := by
      simp only [natToVec, Fin.val_last]
      by_cases hc : c.testBit k = true <;> by_cases hu : u.testBit k = true <;> simp [hc, hu]
    rw [hlast]
    have hxor : ∀ a b : ℕ, a < 2 → b < 2 →
        (a : ZMod 2) + (b : ZMod 2) = ((a ^^^ b : ℕ) : ZMod 2) := by
      intro a b ha hb
      interval_cases a <;> interval_cases b <;> decide
    exact hxor _ _ hp (by split_ifs <;> decide)

lemma packPre_dot_one_iff_parity (k c u : ℕ) :
    LanePackSetup.dot (natToVec k c) (natToVec k u) = 1 ↔ packPre_parity k (c &&& u) = 1 := by
  rw [packPre_dot_eq_parity]
  have hp := packPre_parity_lt_two k (c &&& u)
  interval_cases h : packPre_parity k (c &&& u) <;> decide

/-- Every old lane arc stays external under `P.phase1Map` because adjacent base colors differ. -/
lemma packPre_phase1Map_ne {G : LaneBaseGraph} (P : LanePackSetup G) (e : G.Arc) :
    P.phase1Map (G.arcSrc e) ≠ P.phase1Map (G.arcDst e) := by
  intro heq
  have hx : G.dst e.1 ≠ e.1.1 := fun h => P.col_adj e.1 (congrArg P.col h)
  unfold LanePackSetup.phase1Map at heq
  by_cases hs : P.thick (G.arcSrc e) <;> by_cases hd : P.thick (G.arcDst e)
  · rw [if_pos hs, if_pos hd] at heq
    exact hx (congrArg (fun p : P.NewPos => p.1.1) (Sum.inl_injective heq)).symm
  · rw [if_pos hs, if_neg hd] at heq; exact Sum.inl_ne_inr heq
  · rw [if_neg hs, if_pos hd] at heq; exact Sum.inr_ne_inl heq
  · rw [if_neg hs, if_neg hd] at heq
    exact hx (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective heq))).symm

lemma packPre_mergeExtArcList_all {numA : ℕ} (ps pd : Fin numA → ℕ)
    (hne : ∀ e : Fin numA, ps e ≠ pd e) :
    ∀ k (hk : k ≤ numA),
      mergeExtArcList ps pd k = (List.finRange k).map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < numA := hk
    dsimp only [mergeExtArcList]
    rw [dif_pos hlt, if_pos (hne ⟨k, hlt⟩),
      packPre_mergeExtArcList_all ps pd hne k (Nat.le_of_lt hlt),
      List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
    rfl

/-- `mergeExtArcList` for `P.phase1Map` keeps all `numA0` arcs in exact index order. -/
lemma packPre_mergeExtArcList_eq (cf : CanonCfg) (P : LanePackSetup cf.G)
    (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d) :
    let sh := laneShape cf.G b
    let cA0 := canonArcEquiv cf hd_pos
    let cV1 := packPhase1PosEquiv P cf.eX
    mergeExtArcList
      (fun e => (cV1.symm (P.phase1Map (sh.src (cA0 e)))).val)
      (fun e => (cV1.symm (P.phase1Map (sh.dst (cA0 e)))).val)
      (cf.nX * 2 ^ cf.G.L * cf.G.d) = List.finRange (cf.nX * 2 ^ cf.G.L * cf.G.d) := by
  intro sh cA0 cV1
  have h := packPre_mergeExtArcList_all
    (fun e => (cV1.symm (P.phase1Map (sh.src (cA0 e)))).val)
    (fun e => (cV1.symm (P.phase1Map (sh.dst (cA0 e)))).val)
    (fun e heq => packPre_phase1Map_ne P (cA0 e) (cV1.symm.injective (Fin.ext heq)))
    (cf.nX * 2 ^ cf.G.L * cf.G.d) le_rfl
  simpa using h

/-- Length of `mergeExtArcList` for `P.phase1Map` equals `cf.nX * 2 ^ cf.G.L * cf.G.d`. -/
lemma packPre_mergeExtArcList_length (cf : CanonCfg) (P : LanePackSetup cf.G)
    (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d) :
    let sh := laneShape cf.G b
    let cA0 := canonArcEquiv cf hd_pos
    let cV1 := packPhase1PosEquiv P cf.eX
    (mergeExtArcList
      (fun e => (cV1.symm (P.phase1Map (sh.src (cA0 e)))).val)
      (fun e => (cV1.symm (P.phase1Map (sh.dst (cA0 e)))).val)
      (cf.nX * 2 ^ cf.G.L * cf.G.d)).length = cf.nX * 2 ^ cf.G.L * cf.G.d := by
  dsimp only
  rw [packPre_mergeExtArcList_eq cf P b hd_pos, List.length_finRange]

/-- `mergeExtArcEquiv` for `P.phase1Map` acts as the identity on arc indices. -/
lemma packPre_mergeExtArcEquiv_symm_val (cf : CanonCfg) (P : LanePackSetup cf.G)
    (b : cf.G.Arc → ℕ) (hd_pos : 0 < cf.G.d)
    (e : ((laneShape cf.G b).mergeShape P.phase1Map).Arc) :
    ((mergeExtArcEquiv (sh := laneShape cf.G b) (canonArcEquiv cf hd_pos)
      (packPhase1PosEquiv P cf.eX) P.phase1Map).symm e).val =
      ((canonArcEquiv cf hd_pos).symm e.1).val := by
  let cA0 := canonArcEquiv cf hd_pos
  let cV1 := packPhase1PosEquiv P cf.eX
  let cA1 := mergeExtArcEquiv (sh := laneShape cf.G b) cA0 cV1 P.phase1Map
  let idx := cA1.symm e
  have h1 : cA0 ((mergeExtArcList
      (fun e' => (cV1.symm (P.phase1Map ((laneShape cf.G b).src (cA0 e')))).val)
      (fun e' => (cV1.symm (P.phase1Map ((laneShape cf.G b).dst (cA0 e')))).val)
      (cf.nX * 2 ^ cf.G.L * cf.G.d))[idx.val]'idx.isLt) = e.1 := by
    rw [mergeExtArcEquiv_apply_symm (sh := laneShape cf.G b) cA0 cV1 P.phase1Map idx]
    exact congrArg Subtype.val (cA1.apply_symm_apply e)
  have h2 := congrArg (fun x => (cA0.symm x).val) h1
  rw [cA0.symm_apply_apply] at h2
  have hlist := packPre_mergeExtArcList_eq cf P b hd_pos
  have hget : ∀ (L : List (Fin (cf.nX * 2 ^ cf.G.L * cf.G.d)))
      (hL : L = List.finRange (cf.nX * 2 ^ cf.G.L * cf.G.d)) (k : ℕ) (hk : k < L.length),
      (L[k]'hk).val = k := by
    rintro _ rfl k hk
    simp
  exact (hget _ hlist idx.val idx.isLt).symm.trans h2

lemma packPre_phase1_numA1_le (cf : CanonCfg) (P : LanePackSetup cf.G)
    (S : LaneState cf.G) {numA1 : ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    numA1 ≤ cf.nX * 2 ^ cf.G.L * cf.G.d := by
  have h1 : numA1 = Fintype.card (P.phase1 S).Arc := by
    simpa using Fintype.card_congr cA1
  have h2 : Fintype.card (P.phase1 S).Arc ≤ Fintype.card cf.G.Arc :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h3 : Fintype.card cf.G.Arc = cf.nX * 2 ^ cf.G.L * cf.G.d := by
    simpa using (Fintype.card_congr (canonArcEquiv cf (packD_pos P))).symm
  omega

lemma packPre_cV1_phase1Map_lt_iff {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (w : G.Pos) :
    ((packPhase1PosEquiv P eX).symm (P.phase1Map w)).val <
      nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' ↔ P.thick w := by
  rw [pack_phase1Map_idx]
  by_cases hw : P.thick w
  · rw [if_pos hw]
    exact ⟨fun _ => hw, fun _ => ((packNewPosEquiv P eX).symm (P.thickHost w)).isLt⟩
  · rw [if_neg hw]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h hw⟩

/-- Standalone `canonPackS1` out/in-degree bound `≤ canonPackDeg1 P.m`. -/
lemma packPre_canonPackS1_deg_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (b : G.Arc → ℕ) (p : P.Phase1Pos) :
    (canonPackS1 P b).outDeg p ≤ canonPackDeg1 P.m ∧
      (canonPackS1 P b).inDeg p ≤ canonPackDeg1 P.m := by
  let S0 := laneCanonSlots G b
  refine ⟨?_, ?_⟩
  · exact (S0.merge_outDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => (P.hd.le : S0.outDeg _ ≤ 2 ^ P.m)).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ P.m)
          (canonPack1Children_length_le P p)))
  · exact (S0.merge_inDeg_le P.phase1Map (canonPack1Children P) _ _ p).trans
      ((Finset.sum_le_sum fun _ _ => (P.hd.le : S0.inDeg _ ≤ 2 ^ P.m)).trans (by
        simpa [canonPackDeg1] using Nat.mul_le_mul_right (2 ^ P.m)
          (canonPack1Children_length_le P p)))

/-- Prefix of `(List.finRange n).filterMap f` of length `k`. -/
def packPre_filterPref {α : Type*} (n : ℕ) (f : Fin n → Option α) : ℕ → List α
  | 0 => []
  | k + 1 =>
    if hk : k < n then
      match f ⟨k, hk⟩ with
      | some a => packPre_filterPref n f k ++ [a]
      | none => packPre_filterPref n f k
    else packPre_filterPref n f k

lemma packPre_filterPref_succ_some {α : Type*} {n k : ℕ} {f : Fin n → Option α}
    {a : α} (hk : k < n) (hf : f ⟨k, hk⟩ = some a) :
    packPre_filterPref n f (k + 1) = packPre_filterPref n f k ++ [a] := by
  simp [packPre_filterPref, hk, hf]

lemma packPre_filterPref_succ_none {α : Type*} {n k : ℕ} {f : Fin n → Option α}
    (hk : k < n) (hf : f ⟨k, hk⟩ = none) :
    packPre_filterPref n f (k + 1) = packPre_filterPref n f k := by
  simp [packPre_filterPref, hk, hf]

lemma packPre_filterPref_len_le {α : Type*} (n : ℕ) (f : Fin n → Option α) :
    ∀ k, (packPre_filterPref n f k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    have ih := packPre_filterPref_len_le n f k
    dsimp only [packPre_filterPref]
    split_ifs
    · cases f _ <;> simp <;> omega
    · omega

lemma packPre_filterPref_eq_map {α : Type*} (n : ℕ) (f : Fin n → Option α) :
    ∀ k (hk : k ≤ n), packPre_filterPref n f k =
      ((List.finRange k).map fun i => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)).filterMap f
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < n := hk
    rw [List.finRange_succ_last, List.map_append, List.filterMap_append, List.map_map,
      List.map_singleton, List.filterMap_cons, List.filterMap_nil]
    have ih := packPre_filterPref_eq_map n f k (Nat.le_of_lt hlt)
    dsimp only [packPre_filterPref]
    rw [dif_pos hlt, ih]
    cases hf : f ⟨k, hlt⟩ <;> simp [Function.comp_def, hf]

lemma packPre_filterPref_full {α : Type*} (n : ℕ) (f : Fin n → Option α) :
    packPre_filterPref n f n = (List.finRange n).filterMap f := by
  simpa using packPre_filterPref_eq_map n f n le_rfl

lemma packPre_filterPref_sum_mono {α : Type*} (n : ℕ) (f : Fin n → Option α)
    (wt : α → ℕ) : ∀ {a b}, a ≤ b →
      ((packPre_filterPref n f a).map wt).sum ≤ ((packPre_filterPref n f b).map wt).sum := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    dsimp only [packPre_filterPref]
    split_ifs
    · cases f _ <;> simp
    · exact le_rfl

lemma packPre_list_sum_eq_fin_sum {α : Type*} (l : List α) (wt : α → ℕ) :
    (l.map wt).sum = ∑ i : Fin l.length, wt (l[i.val]'i.isLt) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

lemma packPre_finRange_flatMap {α : Type*} (N : ℕ) (g : ℕ → ℕ → α) :
    ∀ M, (List.finRange M).flatMap (fun i => (List.finRange N).map fun j => g i.val j.val) =
      (List.finRange (M * N)).map fun t => g (t.val / N) (t.val % N)
  | 0 => by simp
  | M + 1 => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_map]
    have ih := packPre_finRange_flatMap N g M
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    apply List.ext_getElem
    · simp [Nat.add_mul]
    · intro idx h1 h2
      simp only [List.length_append, List.length_map, List.length_finRange] at h1
      by_cases hlt : idx < M * N
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
          List.length_map, List.length_finRange]
        have hr : idx - M * N < N := by omega
        have heq : idx = M * N + (idx - M * N) := by omega
        have hdm := packPre_div_mod_mul_add (a := M) hr
        conv_rhs => rw [heq, hdm.1, hdm.2]

lemma packPre_allBool_flatMap {α : Type*} (m : ℕ)
    (g : (Fin (m + 2) → ZMod 2) → (Fin m → ZMod 2) → α) :
    (allBoolZModVecs (m + 2)).flatMap (fun U => (allBoolZModVecs m).map fun s => g U s) =
      (List.finRange (2 ^ (2 * m + 2))).map fun t =>
        g (natToVec (m + 2) (t.val >>> m)) (natToVec m (t.val &&& (2 ^ m - 1))) := by
  have hp : 2 ^ (m + 2) * 2 ^ m = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
  dsimp only [allBoolZModVecs]
  rw [List.flatMap_map]
  simp only [List.map_map, Function.comp_def]
  rw [packPre_finRange_flatMap (2 ^ m) (fun i j => g (natToVec (m + 2) i) (natToVec m j))]
  apply List.ext_getElem (by simp [hp])
  intro idx _ _
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    Nat.shiftRight_eq_div_pow, packPre_and_mask_eq_mod]

lemma packPre_divMod_half {x Q : ℕ} (hQ : 0 < Q) :
    let q0 := (x / 2) / Q
    let r1 := (x / 2) % Q + (x / 2) % Q + x % 2
    r1 < 2 * Q ∧
    (r1 < Q → x / Q = q0 + q0 ∧ x % Q = r1) ∧
    (Q ≤ r1 → x / Q = q0 + q0 + 1 ∧ x % Q = r1 - Q) := by
  intro q0 r1
  have hr0 : (x / 2) % Q < Q := Nat.mod_lt _ hQ
  have hx2 : x % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : Q * q0 + (x / 2) % Q = x / 2 := Nat.div_add_mod (x / 2) Q
  have h2 : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
  have hxeq : x = (q0 + q0) * Q + r1 := by dsimp only [r1]; nlinarith
  refine ⟨by dsimp only [r1]; omega, fun hlt => ?_, fun hge => ?_⟩
  · have hdm := packPre_div_mod_mul_add (a := q0 + q0) hlt
    rw [hxeq]; exact hdm
  · have hxeq' : x = (q0 + q0 + 1) * Q + (r1 - Q) := by
      have : r1 = Q + (r1 - Q) := by omega
      nlinarith
    have hdm := packPre_div_mod_mul_add (a := q0 + q0 + 1) (by dsimp only [r1]; omega : r1 - Q < Q)
    rw [hxeq']; exact hdm

lemma packPre_packNewPos_symm_val {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (x : G.X) (j : LaneTag (2 ^ P.m)) (g : Fin P.L' → ZMod 2) :
    ((packNewPosEquiv P eX).symm ((x, j), g)).val =
      ((eX.symm x).val * lanePackJ (2 ^ P.m) + ((canonTagEquiv P.m).symm j).val) * 2 ^ P.L' +
        (finVecEquiv P.L' g).val := rfl

lemma packPre_packNewPos_decode {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) (q : Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L')) :
    let p := packNewPosEquiv P eX q
    (finVecEquiv P.L' p.2).val = q.val &&& (2 ^ P.L' - 1) ∧
    ((canonTagEquiv P.m).symm p.1.2).val = (q.val >>> P.L') &&& (lanePackJ (2 ^ P.m) - 1) ∧
    (eX.symm p.1.1).val = (q.val >>> P.L') >>> packPreLogJ P.m := by
  intro p
  have hq : q.val = ((eX.symm p.1.1).val * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm p.1.2).val) * 2 ^ P.L' + (finVecEquiv P.L' p.2).val :=
    (congrArg Fin.val ((packNewPosEquiv P eX).symm_apply_apply q)).symm
  have hd1 := packPre_div_mod_mul_add
    (a := (eX.symm p.1.1).val * lanePackJ (2 ^ P.m) + ((canonTagEquiv P.m).symm p.1.2).val)
    (finVecEquiv P.L' p.2).isLt
  have hd2 := packPre_div_mod_mul_add (a := (eX.symm p.1.1).val)
    ((canonTagEquiv P.m).symm p.1.2).isLt
  rw [packPre_and_mask_eq_mod, packPre_and_J_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    packPre_two_pow_logJ P.m, hq, hd1.1, hd1.2, hd2.1, hd2.2]
  exact ⟨rfl, rfl, rfl⟩

lemma packPre_packBundle_decode {G : LaneBaseGraph} (P : LanePackSetup G)
    {nX : ℕ} (eX : Fin nX ≃ G.X)
    (bi : Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L')) :
    let β := packBundleEquiv P eX bi
    let t1 := bi.val >>> P.L'
    let t2 := t1 >>> packPreLogJ P.m
    (finVecEquiv P.L' β.2.2.2).val = bi.val &&& (2 ^ P.L' - 1) ∧
    ((canonTagEquiv P.m).symm β.2.2.1).val = t1 &&& (lanePackJ (2 ^ P.m) - 1) ∧
    t2 = (eX.symm β.1).val * G.d + β.2.1.val ∧
    β.2.1.val = t2 &&& (2 ^ P.m - 1) ∧
    (eX.symm β.1).val = t2 >>> P.m := by
  intro β t1 t2
  have hb : bi.val = (((eX.symm β.1).val * G.d + β.2.1.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm β.2.2.1).val) * 2 ^ P.L' + (finVecEquiv P.L' β.2.2.2).val :=
    (congrArg Fin.val ((packBundleEquiv P eX).symm_apply_apply bi)).symm
  have hd1 := packPre_div_mod_mul_add
    (a := ((eX.symm β.1).val * G.d + β.2.1.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm β.2.2.1).val)
    (finVecEquiv P.L' β.2.2.2).isLt
  have hd2 := packPre_div_mod_mul_add (a := (eX.symm β.1).val * G.d + β.2.1.val)
    ((canonTagEquiv P.m).symm β.2.2.1).isLt
  have hd3 := packPre_div_mod_mul_add (a := (eX.symm β.1).val) β.2.1.isLt
  have ht1 : t1 = ((eX.symm β.1).val * G.d + β.2.1.val) * lanePackJ (2 ^ P.m) +
      ((canonTagEquiv P.m).symm β.2.2.1).val := by
    dsimp only [t1]; rw [Nat.shiftRight_eq_div_pow, hb, hd1.1]
  have ht2 : t2 = (eX.symm β.1).val * G.d + β.2.1.val := by
    dsimp only [t2]; rw [Nat.shiftRight_eq_div_pow, packPre_two_pow_logJ, ht1, hd2.1]
  refine ⟨?_, ?_, ht2, ?_, ?_⟩
  · rw [packPre_and_mask_eq_mod, hb, hd1.2]
  · rw [packPre_and_J_eq_mod, ht1, hd2.2]
  · rw [packPre_and_mask_eq_mod, congrArg (t2 % ·) P.hd.symm, ht2, hd3.2]
  · rw [Nat.shiftRight_eq_div_pow, congrArg (t2 / ·) P.hd.symm, ht2, hd3.1]

end PackPrePure

/-! ### §2: `MemStmt` Syntactic Helpers, `packPre_Runs` Combinators, and Shared Subroutines -/

section MemStmtDiag

def packPre_varsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 300)
  | .bin _ e1 e2 => packPre_varsInB e1 && packPre_varsInB e2
  | .load e => packPre_varsInB e
  | .descr e => packPre_varsInB e

lemma packPre_vi {w : ℕ} (h300 : 300 ≤ 2 ^ w) :
    ∀ {e : HExpr}, packPre_varsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [packPre_varsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h300⟩
  | .bin _ _ _, h => by
    simp only [packPre_varsInB, Bool.and_eq_true] at h
    exact ⟨packPre_vi h300 h.1, packPre_vi h300 h.2⟩
  | .load e, h => packPre_vi (e := e) h300 h
  | .descr e, h => packPre_vi (e := e) h300 h

lemma packPre_seq_slt {B : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.AllSlotsLt B) (h2 : s2.AllSlotsLt B) : (MemStmt.seq s1 s2).AllSlotsLt B := ⟨h1, h2⟩

lemma packPre_nop_slt {B : ℕ} : (MemStmt.nop).AllSlotsLt B := trivial

lemma packPre_assign_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {dst : ℕ} {e : HExpr} (hd : decide (dst < 300) = true)
    (hsp : decide (e.depth ≤ 32) = true) (hv : packPre_varsInB e = true) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  hAssign_allSlotsLt w dst e (lt_of_lt_of_le (of_decide_eq_true hd) h300) h32
    (of_decide_eq_true hsp) (packPre_vi h300 hv)

lemma packPre_store_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {a v : HExpr} (h1 : decide (a.depth ≤ 32) = true) (h2 : decide (1 + v.depth ≤ 32) = true)
    (hva : packPre_varsInB a = true) (hvv : packPre_varsInB v = true) :
    (hStore a v).AllSlotsLt (2 ^ w) :=
  hStore_allSlotsLt w a v h32 (of_decide_eq_true h1) (of_decide_eq_true h2)
    (packPre_vi h300 hva) (packPre_vi h300 hvv)

lemma packPre_for_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (hi1 : decide (32 ≤ idx ∧ idx < 300) = true) (hb : decide (bnd < 300) = true)
    (dlo : decide (lo.depth ≤ 32) = true) (dhi : decide (hi.depth ≤ 32) = true)
    (vlo : packPre_varsInB lo = true) (vhi : packPre_varsInB hi = true)
    (hB : body.AllSlotsLt (2 ^ w)) :
    (hForRange idx bnd lo hi body).AllSlotsLt (2 ^ w) := by
  have hi' := of_decide_eq_true hi1
  exact hForRange_allSlotsLt w idx bnd lo hi body h32 ⟨hi'.1, lt_of_lt_of_le hi'.2 h300⟩
    (lt_of_lt_of_le (of_decide_eq_true hb) h300) (of_decide_eq_true dlo)
    (of_decide_eq_true dhi) (packPre_vi h300 vlo) (packPre_vi h300 vhi) hB

lemma packPre_if_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {e : HExpr} {s1 s2 : MemStmt}
    (de : decide (e.depth ≤ 32) = true) (ve : packPre_varsInB e = true)
    (h1 : s1.AllSlotsLt (2 ^ w)) (h2 : s2.AllSlotsLt (2 ^ w)) :
    (hIfZero e s1 s2).AllSlotsLt (2 ^ w) :=
  hIfZero_allSlotsLt w e s1 s2 h32 (of_decide_eq_true de) (packPre_vi h300 ve) h1 h2

lemma packPre_seq_mc {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (MemStmt.seq s1 s2).maxConst < Bnd := max_lt h1 h2

lemma packPre_nop_mc {Bnd : ℕ} (h0 : 0 < Bnd) : (MemStmt.nop).maxConst < Bnd := h0

lemma packPre_assign_mc {Bnd dst : ℕ} {e : HExpr} (he : e.maxConst < Bnd) :
    (hAssign dst e).maxConst < Bnd := by rw [hAssign_maxConst]; exact he

lemma packPre_store_mc {Bnd : ℕ} {a v : HExpr}
    (ha : a.maxConst < Bnd) (hv : v.maxConst < Bnd) :
    (hStore a v).maxConst < Bnd := by rw [hStore_maxConst]; exact max_lt ha hv

lemma packPre_for_mc {Bnd idx bnd : ℕ} {lo hi : HExpr} {body : MemStmt}
    (h1 : 1 < Bnd) (hlo : lo.maxConst < Bnd) (hhi : hi.maxConst < Bnd)
    (hB : body.maxConst < Bnd) : (hForRange idx bnd lo hi body).maxConst < Bnd := by
  rw [hForRange_maxConst]; exact max_lt hlo (max_lt hhi (max_lt h1 hB))

lemma packPre_if_mc {Bnd : ℕ} {e : HExpr} {s1 s2 : MemStmt}
    (he : e.maxConst < Bnd) (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (hIfZero e s1 s2).maxConst < Bnd := by
  rw [hIfZero_maxConst]; exact max_lt he (max_lt h1 h2)

lemma packPre_emc_var {Bnd s : ℕ} (h0 : 0 < Bnd) : (HExpr.var s).maxConst < Bnd := h0
lemma packPre_emc_const {Bnd c : ℕ} (hc : c < Bnd) : (HExpr.const c).maxConst < Bnd := hc
lemma packPre_emc_small {Bnd c : ℕ} (h12 : 12 < Bnd) (hc : decide (c ≤ 12) = true) :
    (HExpr.const c).maxConst < Bnd := lt_of_le_of_lt (of_decide_eq_true hc) h12
lemma packPre_emc_bin {Bnd : ℕ} {op : MemBinOp} {e1 e2 : HExpr}
    (h1 : e1.maxConst < Bnd) (h2 : e2.maxConst < Bnd) :
    (HExpr.bin op e1 e2).maxConst < Bnd := max_lt h1 h2
lemma packPre_emc_load {Bnd : ℕ} {e : HExpr} (h : e.maxConst < Bnd) :
    (HExpr.load e).maxConst < Bnd := h

lemma packPre_seq_nso {s1 s2 : MemStmt}
    (h1 : s1.NoStoreOut = true) (h2 : s2.NoStoreOut = true) :
    (MemStmt.seq s1 s2).NoStoreOut = true := by
  simp [MemStmt.NoStoreOut, h1, h2]

lemma packPre_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma packPre_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

lemma packPre_w1 {w : ℕ} (hw : 9 ≤ w) : 1 ≤ w := by omega

lemma packPre_slot_vi {w s : ℕ} (hw : 9 ≤ w) (hs : decide (32 ≤ s ∧ s < 300) = true) :
    (eV s).VarsIn 32 (2 ^ w) := by
  have h := of_decide_eq_true hs
  have h512 := packPre_512 hw
  exact ⟨h.1, by omega⟩

lemma packPre_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by rw [evalHExpr_var, h]

/-- Uniform frame relation preserving all addresses `≥ 32` outside `clobs` and `mod`. -/
def packPre_Fr (clobs : List ℕ) (mod : ℕ → Prop) (w0 w1 : ℕ → ℕ) : Prop :=
  ∀ x, 32 ≤ x → x ∉ clobs → ¬ mod x → w1 x = w0 x

lemma packPre_fr_refl (clobs : List ℕ) (mod : ℕ → Prop) (w0 : ℕ → ℕ) :
    packPre_Fr clobs mod w0 w0 := fun _ _ _ _ => rfl

lemma packPre_fr_eq32 {clobs : List ℕ} {mod : ℕ → Prop} {w0 w1 w2 : ℕ → ℕ}
    (h : packPre_Fr clobs mod w0 w1) (he : ∀ x, 32 ≤ x → w2 x = w1 x) :
    packPre_Fr clobs mod w0 w2 := fun x hx hn hm => (he x hx).trans (h x hx hn hm)

lemma packPre_fr_reg {clobs : List ℕ} {mod : ℕ → Prop} {w0 w1 w2 : ℕ → ℕ} {d : ℕ}
    (h : packPre_Fr clobs mod w0 w1) (hf : ∀ x, 32 ≤ x → x ≠ d → w2 x = w1 x)
    (hd : decide (d ∈ clobs) = true) : packPre_Fr clobs mod w0 w2 :=
  fun x hx hn hm => (hf x hx (fun he => hn (he ▸ of_decide_eq_true hd))).trans (h x hx hn hm)

lemma packPre_fr_mem {clobs : List ℕ} {mod : ℕ → Prop} {w0 w1 w2 : ℕ → ℕ} {a : ℕ}
    (h : packPre_Fr clobs mod w0 w1) (hf : ∀ x, 32 ≤ x → x ≠ a → w2 x = w1 x)
    (ha : mod a) : packPre_Fr clobs mod w0 w2 :=
  fun x hx hn hm => (hf x hx (fun he => hm (he ▸ ha))).trans (h x hx hn hm)

lemma packPre_fr_trans {c1 c2 : List ℕ} {m1 m2 : ℕ → Prop} {w0 w1 w2 : ℕ → ℕ}
    (h1 : packPre_Fr c2 m2 w0 w1) (h2 : packPre_Fr c1 m1 w1 w2)
    (hc : decide (∀ x ∈ c1, x ∈ c2) = true) (hm : ∀ x, m1 x → m2 x) :
    packPre_Fr c2 m2 w0 w2 :=
  fun x hx hn hnm =>
    (h2 x hx (fun hx1 => hn (of_decide_eq_true hc x hx1)) (fun hx1 => hnm (hm x hx1))).trans
      (h1 x hx hn hnm)

lemma packPre_fr_mono {c1 c2 : List ℕ} {m1 m2 : ℕ → Prop} {w0 w1 : ℕ → ℕ}
    (h : packPre_Fr c1 m1 w0 w1) (hc : decide (∀ x ∈ c1, x ∈ c2) = true)
    (hm : ∀ x, m1 x → m2 x) : packPre_Fr c2 m2 w0 w1 :=
  fun x hx hn hnm =>
    h x hx (fun hx1 => hn (of_decide_eq_true hc x hx1)) (fun hx1 => hnm (hm x hx1))

lemma packPre_fr_getR {clobs : List ℕ} {mod : ℕ → Prop} {w0 w1 : ℕ → ℕ} {s v : ℕ}
    (h : packPre_Fr clobs mod w0 w1) (hmod : ∀ x, mod x → 300 ≤ x)
    (hs : decide (32 ≤ s ∧ s < 300 ∧ s ∉ clobs) = true) (hv : w0 s = v) : w1 s = v := by
  have hs' := of_decide_eq_true hs
  exact (h s hs'.1 hs'.2.2 (fun hm => by have := hmod s hm; omega)).trans hv

lemma packPre_fr_getR0 {clobs : List ℕ} {w0 w1 : ℕ → ℕ} {s v : ℕ}
    (h : packPre_Fr clobs (fun _ => False) w0 w1)
    (hs : decide (32 ≤ s ∧ s ∉ clobs) = true) (hv : w0 s = v) : w1 s = v := by
  have hs' := of_decide_eq_true hs
  exact (h s hs'.1 hs'.2 id).trans hv

lemma packPre_fr_getH {clobs : List ℕ} {mod : ℕ → Prop} {w0 w1 : ℕ → ℕ} {a : ℕ}
    (h : packPre_Fr clobs mod w0 w1) (hc : decide (∀ x ∈ clobs, x < 300) = true)
    (ha : 300 ≤ a) (hnm : ¬ mod a) : w1 a = w0 a :=
  h a (by omega) (fun hm => by have := of_decide_eq_true hc a hm; omega) hnm

lemma packPre_keep {w0 w1 : ℕ → ℕ} {d s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ d → w1 x = w0 x)
    (hs : decide (32 ≤ s ∧ s ≠ d) = true) (hv : w0 s = v) : w1 s = v := by
  have hs' := of_decide_eq_true hs
  exact (hf s hs'.1 hs'.2).trans hv

lemma packPre_keepM {w0 w1 : ℕ → ℕ} {a s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ a → w1 x = w0 x) (ha : 300 ≤ a)
    (hs : decide (32 ≤ s ∧ s < 300) = true) (hv : w0 s = v) : w1 s = v := by
  have hs' := of_decide_eq_true hs
  exact (hf s hs'.1 (by omega)).trans hv

lemma packPre_keepH {w0 w1 : ℕ → ℕ} {d a : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ d → w1 x = w0 x) (hd : decide (d < 300) = true)
    (ha : 300 ≤ a) : w1 a = w0 a :=
  hf a (by omega) (by have := of_decide_eq_true hd; omega)

lemma packPre_idx_lt {p k i n d m : ℕ} (hi : i < n) (hd : d < k) (h : p + k * n ≤ m) :
    p + k * i + d < m := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

/-- Output-preserving total-correctness triple for `evalMemStmt` with fuel bound `cost`. -/
def packPre_Runs (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (wm : ℕ → ℕ)
    (cost : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ om rem, cost ≤ rem →
    ∃ wm' rem',
      evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ P wm'

lemma packPre_runs_le {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm : ℕ → ℕ}
    {c c' : ℕ} {P : (ℕ → ℕ) → Prop} (h : packPre_Runs w R A u Dc s wm c P) (hc : c ≤ c') :
    packPre_Runs w R A u Dc s wm c' P := by
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := h om rem (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hP⟩

lemma packPre_runs_post {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {wm : ℕ → ℕ}
    {c : ℕ} {P Q : (ℕ → ℕ) → Prop} (h : packPre_Runs w R A u Dc s wm c P)
    (hPQ : ∀ wm', P wm' → Q wm') : packPre_Runs w R A u Dc s wm c Q := by
  intro om rem hrem
  obtain ⟨wm', rem', he, hr, hw', hP⟩ := h om rem hrem
  exact ⟨wm', rem', he, hr, hw', hPQ wm' hP⟩

lemma packPre_runs_seq {w R A u : ℕ} {Dc : ℕ → ℕ} {s1 s2 : MemStmt} {wm : ℕ → ℕ}
    {c1 c2 : ℕ} {P1 P2 : (ℕ → ℕ) → Prop} (hw : 9 ≤ w) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : packPre_Runs w R A u Dc s1 wm c1 P1)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → P1 wm1 → packPre_Runs w R A u Dc s2 wm1 c2 P2) :
    packPre_Runs w R A u Dc (.seq s1 s2) wm (c1 + c2) P2 := by
  intro om rem hrem
  obtain ⟨w1, r1, e1, hr1, hw1, hP1⟩ := h1 om rem (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hP2⟩ := h2 w1 hw1 hP1 om r1 (by omega)
  exact ⟨w2, r2, hMemStmt_seq_eq (packPre_w1 hw) hwm e1 e2, by omega, hw2, hP2⟩

lemma packPre_r_nop {w R A u : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) :
    packPre_Runs w R A u Dc .nop wm 0 (fun wm' => wm' = wm) :=
  fun om rem _ => ⟨wm, rem, by rw [evalMemStmt], le_rfl, hwm, rfl⟩

lemma packPre_r_assign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {dst : ℕ} {e : HExpr} {wm : ℕ → ℕ} {cost val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hl : e.LoadsGe 32 w R A Dc wm)
    (he : evalHExpr w R A Dc wm e = some val) (hc : hExprCost w e + 24 ≤ cost) :
    packPre_Runs w R A u Dc (hAssign dst e) wm cost
      (fun wm' => wm' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  intro om rem hrem
  obtain ⟨wm', rem', hev, hr, hw', hval, hfr⟩ :=
    hDoAssign (packPre_w1 hw) hd hv hwm hl he (le_trans hc hrem)
  exact ⟨wm', rem', hev, by omega, hw', hval, hfr⟩

lemma packPre_r_store {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {aE vE : HExpr} {wm : ℕ → ℕ} {cost addr val : ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : aE.depth ≤ 32) (h2 : 1 + vE.depth ≤ 32)
    (hv1 : aE.VarsIn 32 (2 ^ w)) (hv2 : vE.VarsIn 32 (2 ^ w))
    (hl1 : aE.LoadsGe 32 w R A Dc wm) (hl2 : vE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm aE = some addr) (he2 : evalHExpr w R A Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ cost) :
    packPre_Runs w R A u Dc (hStore aE vE) wm cost
      (fun wm' => wm' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → wm' x = wm x) := by
  intro om rem hrem
  obtain ⟨wm', rem', hev, hr, hw', hval, hfr⟩ :=
    hDoStore (packPre_w1 hw) h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 (le_trans hc hrem)
  exact ⟨wm', rem', hev, by omega, hw', hval, hfr⟩

lemma packPre_r_a_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst c : ℕ)
    {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w) (hc : c < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eC c)) wm 50
      (fun wm' => wm' dst = c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) trivial trivial (evalHExpr_const hc)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s : ℕ)
    {wm : ℕ → ℕ} {v : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ a, wm a < 2 ^ w) (hv : wm s = v) :
    packPre_Runs w R A u Dc (hAssign dst (eV s)) wm 50
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) (packPre_slot_vi hw hs) trivial (packPre_ev_v hv)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_add_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hlt : a + c < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) wm 120
      (fun wm' => wm' dst = a + c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_add (packPre_ev_v ha) (evalHExpr_const (by omega)) hlt) (by dsimp [hExprCost]; omega)

lemma packPre_r_a_add_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a + b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_add (packPre_ev_v ha) (packPre_ev_v hb) hlt)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_sub_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hle : c ≤ a) :
    packPre_Runs w R A u Dc (hAssign dst (eSub (eV s) (eC c))) wm 120
      (fun wm' => wm' dst = a - c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have haw : a < 2 ^ w := ha ▸ hwm s
  exact packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_sub (packPre_ev_v ha) (evalHExpr_const (by omega)) haw (by omega) hle)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_sub_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) (hle : b ≤ a) :
    packPre_Runs w R A u Dc (hAssign dst (eSub (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a - b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩
    (evalHExpr_sub (packPre_ev_v ha) (packPre_ev_v hb) (ha ▸ hwm s1) (hb ▸ hwm s2) hle)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_mul_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hch : c < 2 ^ (w - 1)) (hlt : a * c < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eMul (eV s) (eC c))) wm (66 * w + 150)
      (fun wm' => wm' dst = a * c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hcw : c < 2 ^ w := lt_of_lt_of_le hch (Nat.pow_le_pow_right (by decide) (by omega))
  exact packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mul (packPre_ev_v ha) (evalHExpr_const hcw) hlt hch)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_add_mul_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 c : ℕ)
    {wm : ℕ → ℕ} {a i : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hc : c < 256)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hi : wm s2 = i) (hlt : a + c * i < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) wm (66 * w + 210)
      (fun wm' => wm' dst = a + c * i ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := packPre_512 hw
  have h256 := packPre_256_half hw
  have hm : evalHExpr w R A Dc wm (eMul (eV s2) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (packPre_ev_v hi) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)
  exact packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs1, ⟨packPre_slot_vi hw hs2, trivial⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (packPre_ev_v ha) hm hlt) (by dsimp [hExprCost]; omega)

lemma packPre_r_a_div_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hah : a < 2 ^ (w - 1))
    (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eDiv (eV s) (eC c))) wm (96 * w + 150)
      (fun wm' => wm' dst = a / c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_div (packPre_ev_v ha) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_mod_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hah : a < 2 ^ (w - 1))
    (hc0 : 0 < c) (hc2 : 2 * c ≤ 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eMod (eV s) (eC c))) wm (96 * w + 150)
      (fun wm' => wm' dst = a % c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_mod (packPre_ev_v ha) (evalHExpr_const (by omega)) hah hc0 hc2)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_shl_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hcw : c < w) (hlt : a * 2 ^ c < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eShl (eV s) (eC c))) wm 120
      (fun wm' => wm' dst = a * 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hcp : c < 2 ^ w := lt_trans hcw Nat.lt_two_pow_self
  have he := evalHExpr_shl (R := R) (A := A) (Dc := Dc) (packPre_ev_v ha) (evalHExpr_const hcp) hcw
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt] at he
  exact packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs, trivial⟩
    ⟨trivial, trivial⟩ he (by dsimp [hExprCost]; omega)

lemma packPre_r_a_shl_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) (hlt : a * 2 ^ b < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a * 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have he := evalHExpr_shl (R := R) (A := A) (Dc := Dc) (packPre_ev_v ha) (packPre_ev_v hb) hbw
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt] at he
  exact packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ he (by dsimp [hExprCost]; omega)

lemma packPre_r_a_pow2_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s : ℕ)
    {wm : ℕ → ℕ} {b : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (hb : wm s = b) (hbw : b < w) :
    packPre_Runs w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) wm 120
      (fun wm' => wm' dst = 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h1w : 1 < 2 ^ w := by have := packPre_512 hw; omega
  have hlt : 2 ^ b < 2 ^ w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hbw
  have he := evalHExpr_shl (R := R) (A := A) (Dc := Dc) (evalHExpr_const h1w) (packPre_ev_v hb) hbw
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt] at he
  exact packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨trivial, packPre_slot_vi hw hs⟩
    ⟨trivial, trivial⟩ he (by dsimp [hExprCost]; omega)

lemma packPre_r_a_shr_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hcw : c < w) :
    packPre_Runs w R A u Dc (hAssign dst (eShr (eV s) (eC c))) wm 120
      (fun wm' => wm' dst = a >>> c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_shr (packPre_ev_v ha) (evalHExpr_const (lt_trans hcw Nat.lt_two_pow_self)) hcw
      (ha ▸ hwm s))
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_shr_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) :
    packPre_Runs w R A u Dc (hAssign dst (eShr (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a >>> b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_shr (packPre_ev_v ha) (packPre_ev_v hb) hbw (ha ▸ hwm s1))
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_and_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (hc : c < 2 ^ w) :
    packPre_Runs w R A u Dc (hAssign dst (eAnd (eV s) (eC c))) wm 120
      (fun wm' => wm' dst = a &&& c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs, trivial⟩ ⟨trivial, trivial⟩
    (evalHExpr_band (packPre_ev_v ha) (evalHExpr_const hc)) (by dsimp [hExprCost]; omega)

lemma packPre_r_a_and_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) :
    packPre_Runs w R A u Dc (hAssign dst (eAnd (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a &&& b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_band (packPre_ev_v ha) (packPre_ev_v hb))
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_xor_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) :
    packPre_Runs w R A u Dc (hAssign dst (eXor (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = a ^^^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_xor (packPre_ev_v ha) (packPre_ev_v hb))
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_ult_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) :
    packPre_Runs w R A u Dc (hAssign dst (eUlt (eV s1) (eV s2))) wm 120
      (fun wm' => wm' dst = (if a < b then 1 else 0) ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨trivial, trivial⟩ (evalHExpr_ult (packPre_ev_v ha) (packPre_ev_v hb))
    (by dsimp [hExprCost]; omega)

lemma packPre_r_a_load_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s : ℕ)
    {wm : ℕ → ℕ} {a v : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) :
    packPre_Runs w R A u Dc (hAssign dst (eLoad (eV s))) wm 80
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  packPre_r_assign hw hwm (by simp [HExpr.depth]) (packPre_slot_vi hw hs)
    ⟨trivial, a, packPre_ev_v ha, ha32⟩
    ((evalHExpr_load (packPre_ev_v ha)).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPre_r_a_load_add_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s c : ℕ)
    {wm : ℕ → ℕ} {a v : ℕ} (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w)
    (hm : wm (a + c) = v) :
    packPre_Runs w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm 140
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hea : evalHExpr w R A Dc wm (eAdd (eV s) (eC c)) = some (a + c) :=
    evalHExpr_add (packPre_ev_v ha) (evalHExpr_const (by omega)) hlt
  exact packPre_r_assign hw hwm (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs, trivial⟩
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPre_r_a_load_add_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (dst s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a b v : ℕ} (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s1 = a) (hb : wm s2 = b) (ha32 : 32 ≤ a) (hlt : a + b < 2 ^ w)
    (hm : wm (a + b) = v) :
    packPre_Runs w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) wm 150
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have hea : evalHExpr w R A Dc wm (eAdd (eV s1) (eV s2)) = some (a + b) :=
    evalHExpr_add (packPre_ev_v ha) (packPre_ev_v hb) hlt
  exact packPre_r_assign hw hwm (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩
    ⟨⟨trivial, trivial⟩, a + b, hea, by omega⟩
    ((evalHExpr_load hea).trans (congrArg some hm)) (by dsimp [hExprCost]; omega)

lemma packPre_r_s_v_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p s : ℕ)
    {wm : ℕ → ℕ} {a v : ℕ} (hp : decide (32 ≤ p ∧ p < 300) = true)
    (hs : decide (32 ≤ s ∧ s < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hv : wm s = v) :
    packPre_Runs w R A u Dc (hStore (eV p) (eV s)) wm 80
      (fun wm' => wm' a = v ∧ ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (packPre_slot_vi hw hp) (packPre_slot_vi hw hs) trivial trivial
    (packPre_ev_v ha) (packPre_ev_v hv)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_s_v_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p c : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hp : decide (32 ≤ p ∧ p < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hc : c < 2 ^ w) :
    packPre_Runs w R A u Dc (hStore (eV p) (eC c)) wm 80
      (fun wm' => wm' a = c ∧ ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    (packPre_slot_vi hw hp) trivial trivial trivial (packPre_ev_v ha) (evalHExpr_const hc)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_s_add_c_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p c s : ℕ)
    {wm : ℕ → ℕ} {a v : ℕ} (hp : decide (32 ≤ p ∧ p < 300) = true)
    (hs : decide (32 ≤ s ∧ s < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv : wm s = v) :
    packPre_Runs w R A u Dc (hStore (eAdd (eV p) (eC c)) (eV s)) wm 140
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hp, trivial⟩ (packPre_slot_vi hw hs) ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPre_ev_v ha) (evalHExpr_const (by omega)) hlt) (packPre_ev_v hv)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_s_add_c_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p c v : ℕ)
    {wm : ℕ → ℕ} {a : ℕ} (hp : decide (32 ≤ p ∧ p < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (hlt : a + c < 2 ^ w) (hvw : v < 2 ^ w) :
    packPre_Runs w R A u Dc (hStore (eAdd (eV p) (eC c)) (eC v)) wm 140
      (fun wm' => wm' (a + c) = v ∧ ∀ x, 32 ≤ x → x ≠ a + c → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hp, trivial⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPre_ev_v ha) (evalHExpr_const (by omega)) hlt) (evalHExpr_const hvw)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_s_add_v_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p1 p2 s : ℕ)
    {wm : ℕ → ℕ} {a b v : ℕ} (hp1 : decide (32 ≤ p1 ∧ p1 < 300) = true)
    (hp2 : decide (32 ≤ p2 ∧ p2 < 300) = true) (hs : decide (32 ≤ s ∧ s < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p1 = a) (hb : wm p2 = b)
    (hlt : a + b < 2 ^ w) (hv : wm s = v) :
    packPre_Runs w R A u Dc (hStore (eAdd (eV p1) (eV p2)) (eV s)) wm 150
      (fun wm' => wm' (a + b) = v ∧ ∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hp1, packPre_slot_vi hw hp2⟩ (packPre_slot_vi hw hs)
    ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPre_ev_v ha) (packPre_ev_v hb) hlt) (packPre_ev_v hv)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_s_add_v_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p1 p2 v : ℕ)
    {wm : ℕ → ℕ} {a b : ℕ} (hp1 : decide (32 ≤ p1 ∧ p1 < 300) = true)
    (hp2 : decide (32 ≤ p2 ∧ p2 < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm p1 = a) (hb : wm p2 = b) (hlt : a + b < 2 ^ w) (hvw : v < 2 ^ w) :
    packPre_Runs w R A u Dc (hStore (eAdd (eV p1) (eV p2)) (eC v)) wm 150
      (fun wm' => wm' (a + b) = v ∧ ∀ x, 32 ≤ x → x ≠ a + b → wm' x = wm x) :=
  packPre_r_store hw hwm (by simp [HExpr.depth]) (by simp [HExpr.depth])
    ⟨packPre_slot_vi hw hp1, packPre_slot_vi hw hp2⟩ trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (packPre_ev_v ha) (packPre_ev_v hb) hlt) (evalHExpr_const hvw)
    (by dsimp [hExprCost]; omega)

lemma packPre_r_ifZero_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s : ℕ) {sT sE : MemStmt} {wm : ℕ → ℕ} {val c : ℕ} {P : (ℕ → ℕ) → Prop}
    (hs : decide (32 ≤ s ∧ s < 300) = true) (hwm : ∀ x, wm x < 2 ^ w) (hv : wm s = val)
    (hT : val = 0 → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sT w1 c P)
    (hE : val ≠ 0 → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sE w1 c P) :
    packPre_Runs w R A u Dc (hIfZero (eV s) sT sE) wm (50 + c) P := by
  intro om rem hrem
  obtain ⟨w1, r1, heq, hr1, hw1, hfr1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (sThen := sT) (sElse := sE) (om := om) (rem := rem) (packPre_w1 hw)
    (by simp [HExpr.depth]) (packPre_slot_vi hw hs) hwm trivial (packPre_ev_v hv)
    (by dsimp [hExprCost]; omega)
  have hcr1 : c ≤ r1 := by dsimp [hExprCost] at hr1; omega
  by_cases hz : val = 0
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hT hz w1 hw1 hfr1 om r1 hcr1
    rw [if_pos hz] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hE hz w1 hw1 hfr1 om r1 hcr1
    rw [if_neg hz] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩

lemma packPre_r_ifZero_ult_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s1 s2 : ℕ) {sT sE : MemStmt} {wm : ℕ → ℕ} {a b c : ℕ} {P : (ℕ → ℕ) → Prop}
    (hs1 : decide (32 ≤ s1 ∧ s1 < 300) = true) (hs2 : decide (32 ≤ s2 ∧ s2 < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm s1 = a) (hb : wm s2 = b)
    (hGe : ¬ a < b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sT w1 c P)
    (hLt : a < b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sE w1 c P) :
    packPre_Runs w R A u Dc (hIfZero (eUlt (eV s1) (eV s2)) sT sE) wm (120 + c) P := by
  intro om rem hrem
  obtain ⟨w1, r1, heq, hr1, hw1, hfr1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eUlt (eV s1) (eV s2)) (sThen := sT) (sElse := sE) (om := om) (rem := rem) (packPre_w1 hw)
    (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs1, packPre_slot_vi hw hs2⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_ult (packPre_ev_v ha) (packPre_ev_v hb)) (by dsimp [hExprCost]; omega)
  have hcr1 : c ≤ r1 := by dsimp [hExprCost] at hr1; omega
  by_cases hlt : a < b
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hLt hlt w1 hw1 hfr1 om r1 hcr1
    rw [if_pos hlt, if_neg (by decide)] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hGe hlt w1 hw1 hfr1 om r1 hcr1
    rw [if_neg hlt, if_pos rfl] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩

lemma packPre_r_ifZero_ult_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (s b : ℕ) {sT sE : MemStmt} {wm : ℕ → ℕ} {a c : ℕ} {P : (ℕ → ℕ) → Prop}
    (hs : decide (32 ≤ s ∧ s < 300) = true) (hwm : ∀ x, wm x < 2 ^ w)
    (ha : wm s = a) (hbw : b < 2 ^ w)
    (hGe : ¬ a < b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sT w1 c P)
    (hLt : a < b → ∀ w1, (∀ x, w1 x < 2 ^ w) → (∀ x, 32 ≤ x → w1 x = wm x) →
      packPre_Runs w R A u Dc sE w1 c P) :
    packPre_Runs w R A u Dc (hIfZero (eUlt (eV s) (eC b)) sT sE) wm (120 + c) P := by
  intro om rem hrem
  obtain ⟨w1, r1, heq, hr1, hw1, hfr1⟩ := hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
    (e := eUlt (eV s) (eC b)) (sThen := sT) (sElse := sE) (om := om) (rem := rem) (packPre_w1 hw)
    (by simp [HExpr.depth]) ⟨packPre_slot_vi hw hs, trivial⟩ hwm ⟨trivial, trivial⟩
    (evalHExpr_ult (packPre_ev_v ha) (evalHExpr_const hbw)) (by dsimp [hExprCost]; omega)
  have hcr1 : c ≤ r1 := by dsimp [hExprCost] at hr1; omega
  by_cases hlt : a < b
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hLt hlt w1 hw1 hfr1 om r1 hcr1
    rw [if_pos hlt, if_neg (by decide)] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩
  · obtain ⟨w2, r2, he2, hr2, hw2, hP⟩ := hGe hlt w1 hw1 hfr1 om r1 hcr1
    rw [if_neg hlt, if_pos rfl] at heq
    exact ⟨w2, r2, heq.trans he2, by dsimp [hExprCost] at hr1; omega, hw2, hP⟩

lemma packPre_r_for0_aux {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hiE : HExpr) (body : MemStmt) (hi stepCost : ℕ)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hidx : decide (32 ≤ idx ∧ idx < 300) = true)
    (hbnd : decide (32 ≤ bnd ∧ bnd < 300) = true)
    (hne : decide (idx ≠ bnd) = true)
    (hhi_d : hiE.depth ≤ 32) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (hhi_c : hExprCost w hiE ≤ 24) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ w1, (∀ a, 32 ≤ a → a ≠ idx → w1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc w1 ∧ evalHExpr w R A Dc w1 hiE = some hi)
    (hNS : body.NoStoreOut = true)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) →
      Inv k w1 → Inv k w2)
    (hInit : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wk, (∀ x, wk x < 2 ^ w) →
      wk idx = k → wk bnd = hi → Inv k wk →
      packPre_Runs w R A u Dc body wk stepCost
        (fun wk' => wk' idx = k ∧ wk' bnd = hi ∧ Inv (k + 1) wk')) :
    packPre_Runs w R A u Dc (hForRange idx bnd (eC 0) hiE body) wm
      (150 + hi * (stepCost + 174)) (Inv hi) := by
  intro om rem hrem
  have hi' := packPre_slot_vi hw hidx
  have hb' := packPre_slot_vi hw hbnd
  have hne' : idx ≠ bnd := of_decide_eq_true hne
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ hi ∧ w' bnd = hi ∧ w' idx = hi - n ∧ Inv (hi - n) w'
  obtain ⟨wm', om', rem', hev, hr, hI0⟩ := evalMemStmt_hForRange_run (packPre_w1 hw)
    idx bnd hi' hb' hne' (eC 0) hiE body stepCost (by decide) hhi_d trivial hhi_v
    wm om rem 0 hi hwm trivial (evalHExpr_const (Nat.two_pow_pos w)) hhi_ev
    (Nat.zero_le hi) hhi_w Inv'
    (fun n w1 w2 he ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, (he bnd hb'.1).symm.trans h2, (he idx hi'.1).symm.trans h3,
        hInv_fr _ w1 w2 (fun a ha _ _ => he a ha) h4⟩)
    (fun w2 hw2 => by
      refine ⟨Nat.sub_le _ _, ?_, ?_, ?_⟩
      · rw [hw2 bnd hb'.1, Function.update_self]
      · rw [hw2 idx hi'.1, Function.update_of_ne hne', Function.update_self, Nat.sub_zero,
          Nat.sub_self]
      · rw [Nat.sub_zero, Nat.sub_self]
        refine hInv_fr 0 wm w2 (fun a ha h1 h2 => ?_) hInit
        rw [hw2 a ha, Function.update_of_ne h2, Function.update_of_ne h1])
    (fun n w' ⟨h1, h2, h3, _⟩ => ⟨h2, h3, fun hn => by omega⟩)
    (fun n wk omk remk hn ⟨h1, h2, h3, h4⟩ hwk hrc => by
      have hk : hi - n < hi := by omega
      obtain ⟨wk', remk', hek, hrk, _, hki, hkb, hIk⟩ :=
        hStep (hi - n) hk wk hwk h3 h2 h4 omk remk hrc
      have hsub : hi - (n - 1) = hi - n + 1 := by omega
      refine ⟨wk', omk, remk', hek, hrk, hki.trans h3.symm, hkb.trans h2.symm,
        by omega, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne hne'.symm, hkb]
      · rw [Function.update_self, h3, hsub]
      · rw [hsub]
        exact hInv_fr _ wk' _ (fun a _ ha _ => (Function.update_of_ne ha _ _).symm) hIk)
    (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (packPre_w1 hw) hNS hev
  rw [hom] at hev
  have hwm' := (evalMemStmt_props w R A u Dc (packPre_w1 hw) rem _ wm om wm' om rem' hev hwm).2
  refine ⟨wm', rem', hev, by dsimp only [hExprCost] at hr; rw [Nat.sub_zero] at hr; omega,
    hwm', ?_⟩
  have hfin := hI0.2.2.2
  rwa [Nat.sub_zero] at hfin

lemma packPre_r_for0_v {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) (body : MemStmt) (hi stepCost : ℕ)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hidx : decide (32 ≤ idx ∧ idx < 300) = true)
    (hbnd : decide (32 ≤ bnd ∧ bnd < 300) = true)
    (hhiS : decide (32 ≤ hiS ∧ hiS < 300) = true)
    (hne : decide (idx ≠ bnd) = true) (hneH : decide (hiS ≠ idx) = true)
    (hhi : wm hiS = hi) (hNS : body.NoStoreOut = true)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) →
      Inv k w1 → Inv k w2)
    (hInit : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wk, (∀ x, wk x < 2 ^ w) →
      wk idx = k → wk bnd = hi → Inv k wk →
      packPre_Runs w R A u Dc body wk stepCost
        (fun wk' => wk' idx = k ∧ wk' bnd = hi ∧ Inv (k + 1) wk')) :
    packPre_Runs w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body) wm
      (150 + hi * (stepCost + 174)) (Inv hi) :=
  packPre_r_for0_aux hw idx bnd (eV hiS) body hi stepCost hwm hidx hbnd hne (by simp [HExpr.depth])
    (packPre_slot_vi hw hhiS) (by dsimp [hExprCost]; omega) (hhi ▸ hwm hiS)
    (fun _ hf => ⟨trivial, packPre_ev_v ((hf hiS (of_decide_eq_true hhiS).1
      (of_decide_eq_true hneH)).trans hhi)⟩)
    hNS Inv hInv_fr hInit hStep

lemma packPre_r_for0_c {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hi : ℕ) (body : MemStmt) (stepCost : ℕ)
    {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hidx : decide (32 ≤ idx ∧ idx < 300) = true)
    (hbnd : decide (32 ≤ bnd ∧ bnd < 300) = true)
    (hne : decide (idx ≠ bnd) = true) (hhi_w : hi < 2 ^ w) (hNS : body.NoStoreOut = true)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w1 a = w2 a) →
      Inv k w1 → Inv k w2)
    (hInit : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wk, (∀ x, wk x < 2 ^ w) →
      wk idx = k → wk bnd = hi → Inv k wk →
      packPre_Runs w R A u Dc body wk stepCost
        (fun wk' => wk' idx = k ∧ wk' bnd = hi ∧ Inv (k + 1) wk')) :
    packPre_Runs w R A u Dc (hForRange idx bnd (eC 0) (eC hi) body) wm
      (150 + hi * (stepCost + 174)) (Inv hi) :=
  packPre_r_for0_aux hw idx bnd (eC hi) body hi stepCost hwm hidx hbnd hne (by simp [HExpr.depth])
    trivial (by dsimp [hExprCost]; omega) hhi_w
    (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩)
    hNS Inv hInv_fr hInit hStep

/-! ##### Shared Subroutines: `packPre_hGeomSizes`, `packPre_hParity`, `packPre_hDivModC` -/

/-- Computes `dvWorkG := L''`, `dvWorkE := numNP`, `dvWorkF := numB` from `dvCurNX, dvCurL`. -/
def packPre_hGeomSizes (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvWorkG (eSub (eV dvCurL) (eC (lanePackBits m))),
      hAssign dvWorkE (eShl (eV dvCurNX) (eC (packPreLogJ m))),
      hAssign dvWorkE (eShl (eV dvWorkE) (eV dvWorkG)),
      hAssign dvWorkF (eShl (eV dvWorkE) (eC m)) ]

def packPre_geomClobs : List ℕ := [dvWorkG, dvWorkE, dvWorkF]

lemma packPre_hGeomSizes_slt (w m : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (packPre_hGeomSizes m).AllSlotsLt (2 ^ w) := by
  dsimp only [packPre_hGeomSizes, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl

lemma packPre_hGeomSizes_mc {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (packPre_hGeomSizes m).maxConst < Bnd := by
  have h0 : 0 < Bnd := lt_trans (by have := packColor_twelve_lt_lanePackJ m; omega) hJ
  have hB : lanePackBits m < Bnd := lt_trans (packPre_bits_lt_J m) hJ
  have hLJ : packPreLogJ m < Bnd := lt_trans (packPre_logJ_lt_J m) hJ
  have hm : m < Bnd := lt_trans (packPre_m_lt_J m) hJ
  dsimp only [packPre_hGeomSizes, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_emc_bin
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hB
    | with_reducible exact packPre_emc_const hLJ
    | with_reducible exact packPre_emc_const hm

lemma packPre_hGeomSizes_nso (m : ℕ) : (packPre_hGeomSizes m).NoStoreOut = true := by
  dsimp only [packPre_hGeomSizes, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible exact hAssign_noStoreOut _ _

lemma packPre_eval_hGeomSizes {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {m nX L L'' : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hB_w : packPreNumB m nX L'' < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L) :
    packPre_Runs w R A u Dc (packPre_hGeomSizes m) wm 480
      (fun wm' =>
        wm' dvWorkG = L'' ∧
        wm' dvWorkE = packPreNumNP m nX L'' ∧
        wm' dvWorkF = packPreNumB m nX L'' ∧
        packPre_Fr packPre_geomClobs (fun _ => False) wm wm') := by
  obtain ⟨_, hL'w, _, hLJw, _, _, hmw, _, _⟩ := packPre_L_bounds hL h2L
  have hNP_w : packPreNumNP m nX L'' < 2 ^ w := lt_of_le_of_lt (packPre_numNP_le_numB m nX L'') hB_w
  have hnJ_w : nX * 2 ^ packPreLogJ m < 2 ^ w := by
    rw [packPre_two_pow_logJ]; exact lt_of_le_of_lt (packPre_nX_mul_J_le_numNP m nX L'') hNP_w
  have hNP_eq : nX * 2 ^ packPreLogJ m * 2 ^ L'' = packPreNumNP m nX L'' := by
    rw [packPre_two_pow_logJ]; rfl
  dsimp only [packPre_hGeomSizes, mSeqList]
  refine packPre_runs_le ?_ (by decide : 120 + (120 + (120 + 120)) ≤ 480)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_sub_c hw dvWorkG dvCurL (lanePackBits m) rfl hwm hLm (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have v1' : w1 dvWorkG = L'' := by rw [v1, hL, Nat.add_sub_cancel_left]
  refine packPre_runs_seq hw hw1
    (packPre_r_a_shl_c hw dvWorkE dvCurNX (packPreLogJ m) rfl hw1
      (packPre_keep f1 rfl hNX) hLJw hnJ_w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_v hw dvWorkE dvWorkE dvWorkG rfl rfl hw2 v2 (packPre_keep f2 rfl v1') hL'w
      (by rwa [hNP_eq]))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have v3' : w3 dvWorkE = packPreNumNP m nX L'' := v3.trans hNP_eq
  refine packPre_runs_post
    (packPre_r_a_shl_c hw dvWorkF dvWorkE m rfl hw3 v3' hmw (by rwa [← packPre_numB_eq]))
    fun w4 ⟨v4, f4⟩ => ?_
  refine ⟨packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1')),
    packPre_keep f4 rfl v3', v4.trans (packPre_numB_eq m nX L'').symm, ?_⟩
  exact packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
    (packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl) f2 rfl)
    f3 rfl) f4 rfl

/-- Computes `dvAcc1 := packPre_parity k (wm dvTmp3)` using `dvE, dvEBnd, dvTmp8`. -/
def packPre_hParity (k : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvAcc1 (eC 0),
      hForRange dvE dvEBnd (eC 0) (eC k)
        (mSeqList
          [ hAssign dvTmp8 (eShr (eV dvTmp3) (eV dvE)),
            hAssign dvTmp8 (eAnd (eV dvTmp8) (eC 1)),
            hAssign dvAcc1 (eXor (eV dvAcc1) (eV dvTmp8)) ]) ]

def packPre_parityClobs : List ℕ := [dvAcc1, dvE, dvEBnd, dvTmp8]

lemma packPre_hParity_slt (w k : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (packPre_hParity k).AllSlotsLt (2 ^ w) := by
  dsimp only [packPre_hParity, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_for_slt h32 h300); rfl; rfl; rfl; rfl; rfl; rfl

lemma packPre_hParity_mc {Bnd : ℕ} (k : ℕ) (h12 : 12 < Bnd) (hk : k < Bnd) :
    (packPre_hParity k).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  dsimp only [packPre_hParity, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_for_mc h1
    | with_reducible apply packPre_emc_bin
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hk
    | (with_reducible apply packPre_emc_small h12); rfl

lemma packPre_hParity_nso (k : ℕ) : (packPre_hParity k).NoStoreOut = true := by
  dsimp only [packPre_hParity, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible apply hForRange_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _

lemma packPre_eval_hParity {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (k : ℕ) {x : ℕ} {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hkw : k < w) (hx : wm dvTmp3 = x) :
    packPre_Runs w R A u Dc (packPre_hParity k) wm (200 + 600 * k)
      (fun wm' => wm' dvAcc1 = packPre_parity k x ∧
        packPre_Fr packPre_parityClobs (fun _ => False) wm wm') := by
  have h512 := packPre_512 hw
  have hkp : k < 2 ^ w := lt_trans hkw Nat.lt_two_pow_self
  dsimp only [packPre_hParity, mSeqList]
  refine packPre_runs_le ?_ (by omega : 50 + (150 + k * (360 + 174)) ≤ 200 + 600 * k)
  refine packPre_runs_seq hw hwm (packPre_r_a_c hw dvAcc1 0 hwm (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  let body := MemStmt.seq (hAssign dvTmp8 (eShr (eV dvTmp3) (eV dvE)))
    (MemStmt.seq (hAssign dvTmp8 (eAnd (eV dvTmp8) (eC 1)))
      (hAssign dvAcc1 (eXor (eV dvAcc1) (eV dvTmp8))))
  have hNS : body.NoStoreOut = true :=
    packPre_seq_nso (hAssign_noStoreOut _ _)
      (packPre_seq_nso (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _))
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun i wi =>
    wi dvAcc1 = packPre_parity i x ∧ packPre_Fr packPre_parityClobs (fun _ => False) wm wi
  refine packPre_r_for0_c hw dvE dvEBnd k body 360 hw1 rfl rfl rfl hkp hNS Inv
    (fun i wa wb he ⟨ha1, ha2⟩ =>
      ⟨(he dvAcc1 (by decide) (by decide) (by decide)).symm.trans ha1,
        fun z hz hn hm => (he z hz (fun h => hn (by simp [packPre_parityClobs, h]))
          (fun h => hn (by simp [packPre_parityClobs, h]))).symm.trans (ha2 z hz hn hm)⟩)
    ⟨v1, packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl⟩
    (fun i hi wi hwi hwiE hwiB ⟨hacc, hfr⟩ => ?_)
  have hix : wi dvTmp3 = x := packPre_fr_getR0 hfr rfl hx
  refine packPre_runs_le ?_ (by decide : 120 + (120 + 120) ≤ 360)
  refine packPre_runs_seq hw hwi
    (packPre_r_a_shr_v hw dvTmp8 dvTmp3 dvE rfl rfl hwi hix hwiE (by omega))
    fun wa hwa ⟨va, fa⟩ => ?_
  refine packPre_runs_seq hw hwa
    (packPre_r_a_and_c hw dvTmp8 dvTmp8 1 rfl hwa va (by omega))
    fun wb hwb ⟨vb, fb⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_xor_v hw dvAcc1 dvAcc1 dvTmp8 rfl rfl hwb
      (packPre_keep fb rfl (packPre_keep fa rfl hacc)) vb)
    fun wc ⟨vc, fc⟩ => ?_
  exact ⟨packPre_keep fc rfl (packPre_keep fb rfl (packPre_keep fa rfl hwiE)),
    packPre_keep fc rfl (packPre_keep fb rfl (packPre_keep fa rfl hwiB)),
    vc, packPre_fr_reg (packPre_fr_reg (packPre_fr_reg hfr fa rfl) fb rfl) fc rfl⟩

/-- Full-word Euclidean division of `wm dvTmp5` by `Q` (`0 < Q`, `2 * Q < 2 ^ w`), storing
`q = x / Q` in `dvTmp6` and `r = x % Q` in `dvTmp7` (clobbers `dvTmp6, dvTmp7, dvTmp8`). -/
def packPre_hDivModC (Q : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp8 (eShr (eV dvTmp5) (eC 1)),
      hAssign dvTmp6 (eDiv (eV dvTmp8) (eC Q)),
      hAssign dvTmp7 (eMod (eV dvTmp8) (eC Q)),
      hAssign dvTmp6 (eAdd (eV dvTmp6) (eV dvTmp6)),
      hAssign dvTmp7 (eAdd (eV dvTmp7) (eV dvTmp7)),
      hAssign dvTmp8 (eAnd (eV dvTmp5) (eC 1)),
      hAssign dvTmp7 (eAdd (eV dvTmp7) (eV dvTmp8)),
      hIfZero (eUlt (eV dvTmp7) (eC Q))
        (mSeqList
          [ hAssign dvTmp6 (eAdd (eV dvTmp6) (eC 1)),
            hAssign dvTmp7 (eSub (eV dvTmp7) (eC Q)) ])
        .nop ]

def packPre_divModClobs : List ℕ := [dvTmp6, dvTmp7, dvTmp8]

lemma packPre_hDivModC_slt (w Q : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (packPre_hDivModC Q).AllSlotsLt (2 ^ w) := by
  dsimp only [packPre_hDivModC, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | with_reducible exact packPre_nop_slt
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_if_slt h32 h300); rfl; rfl

lemma packPre_hDivModC_mc {Bnd : ℕ} (Q : ℕ) (h12 : 12 < Bnd) (hQ : Q < Bnd) :
    (packPre_hDivModC Q).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  dsimp only [packPre_hDivModC, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible exact packPre_nop_mc h0
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_if_mc
    | with_reducible apply packPre_emc_bin
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hQ
    | (with_reducible apply packPre_emc_small h12); rfl

lemma packPre_hDivModC_nso (Q : ℕ) : (packPre_hDivModC Q).NoStoreOut = true := by
  dsimp only [packPre_hDivModC, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | rfl

lemma packPre_eval_hDivModC {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (Q : ℕ) {x : ℕ} {wm : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hQ0 : 0 < Q) (hQ2 : 2 * Q < 2 ^ w) (hx : wm dvTmp5 = x) :
    packPre_Runs w R A u Dc (packPre_hDivModC Q) wm (192 * w + 1260)
      (fun wm' => wm' dvTmp6 = x / Q ∧ wm' dvTmp7 = x % Q ∧
        packPre_Fr packPre_divModClobs (fun _ => False) wm wm') := by
  have hxw : x < 2 ^ w := hx ▸ hwm dvTmp5
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h512 := packPre_512 hw
  have hshr : x >>> 1 = x / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hand : x &&& 1 = x % 2 := by
    change x &&& (2 ^ 1 - 1) = x % 2 ^ 1; exact packPre_and_mask_eq_mod x 1
  have hhalf : x / 2 < 2 ^ (w - 1) := by omega
  have hq0_le : (x / 2) / Q ≤ x / 2 := Nat.div_le_self _ _
  have hr0_lt : (x / 2) % Q < Q := Nat.mod_lt _ hQ0
  obtain ⟨hr1_lt, hcaseLt, hcaseGe⟩ := packPre_divMod_half (x := x) hQ0
  dsimp only [packPre_hDivModC, mSeqList]
  refine packPre_runs_le ?_
    (le_of_eq (by ring) : 120 + ((96 * w + 150) + ((96 * w + 150) +
      (120 + (120 + (120 + (120 + (120 + 240))))))) ≤ 192 * w + 1260)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_shr_c hw dvTmp8 dvTmp5 1 rfl hwm hx (by omega)) fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [hshr] at v1
  have fr1 := packPre_fr_reg (packPre_fr_refl packPre_divModClobs (fun _ => False) wm) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_div_c hw dvTmp6 dvTmp8 Q rfl hw1 v1 hhalf hQ0 (by omega)) fun w2 hw2 ⟨v2, f2⟩ => ?_
  have fr2 := packPre_fr_reg fr1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_mod_c hw dvTmp7 dvTmp8 Q rfl hw2 (packPre_keep f2 rfl v1) hhalf hQ0 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have fr3 := packPre_fr_reg fr2 f3 rfl
  have v2_3 := packPre_keep f3 rfl v2
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp6 dvTmp6 dvTmp6 rfl rfl hw3 v2_3 v2_3 (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have fr4 := packPre_fr_reg fr3 f4 rfl
  have v3_4 := packPre_keep f4 rfl v3
  refine packPre_runs_seq hw hw4
    (packPre_r_a_add_v hw dvTmp7 dvTmp7 dvTmp7 rfl rfl hw4 v3_4 v3_4 (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have fr5 := packPre_fr_reg fr4 f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_and_c hw dvTmp8 dvTmp5 1 rfl hw5 (packPre_fr_getR0 fr5 rfl hx) (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  rw [hand] at v6
  have fr6 := packPre_fr_reg fr5 f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_v hw dvTmp7 dvTmp7 dvTmp8 rfl rfl hw6 (packPre_keep f6 rfl v5) v6 (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have fr7 := packPre_fr_reg fr6 f7 rfl
  have v4_7 := packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl v4))
  refine packPre_r_ifZero_ult_c hw dvTmp7 Q rfl hw7 v7 (by omega) ?_ ?_
  · intro hge wa hwa hfa
    have ⟨hqe, hre⟩ := hcaseGe (Nat.le_of_not_lt hge)
    have hq_lt : (x / 2) / Q + (x / 2) / Q + 1 < 2 ^ w := by
      rw [← hqe]; exact lt_of_le_of_lt (Nat.div_le_self x Q) hxw
    have fra := packPre_fr_eq32 fr7 hfa
    refine packPre_runs_le ?_ (by decide : 120 + 120 ≤ 240)
    refine packPre_runs_seq hw hwa
      (packPre_r_a_add_c hw dvTmp6 dvTmp6 1 rfl hwa ((hfa _ (by decide)).trans v4_7) hq_lt)
      fun wb hwb ⟨vb, fb⟩ => ?_
    refine packPre_runs_post
      (packPre_r_a_sub_c hw dvTmp7 dvTmp7 Q rfl hwb
        (packPre_keep fb rfl ((hfa _ (by decide)).trans v7)) (Nat.le_of_not_lt hge))
      fun wc ⟨vc, fc⟩ => ?_
    exact ⟨(packPre_keep fc rfl vb).trans hqe.symm, vc.trans hre.symm,
      packPre_fr_reg (packPre_fr_reg fra fb rfl) fc rfl⟩
  · intro hlt wa hwa hfa
    have ⟨hqe, hre⟩ := hcaseLt hlt
    refine packPre_runs_le (packPre_runs_post (packPre_r_nop hwa) fun wb hwb => ?_) (Nat.zero_le _)
    subst hwb
    exact ⟨((hfa _ (by decide)).trans v4_7).trans hqe.symm,
      ((hfa _ (by decide)).trans v7).trans hre.symm, packPre_fr_eq32 fr7 hfa⟩

/-! ### §3: `hBuildPackSt4Params` (`canonPackSt4` / `hBuildFlip`) -/

/-- Parameter builder for `canonPackSt4` (`hBuildFlip` along `P.cdRev S`).
Reads `dvCurNX`, `dvCurL`, `dvCurFg` (`FGMem` of `canonPackS3`), and `dvHeap`.
Writes `revArr` at `hp0` and sets `dvWorkA := hp0`, `dvP2 := numV1`, `dvHeap := hp0 + numA3`. -/
def hBuildPackSt4Params (m : ℕ) : MemStmt :=
  mSeqList
    [ packPre_hGeomSizes m,
      hAssign dvAux0 (eMul (eV dvWorkF) (eC (lanePackQ (2 ^ m)))),
      hAssign dvP2 (eLoad (eV dvCurFg)),
      hAssign dvAux1 (eLoad (eAdd (eV dvCurFg) (eC 1))),
      hAssign dvAux2 (eLoad (eAdd (eV dvCurFg) (eC 3))),
      hAssign dvAux3 (eSub (eV dvAux1) (eV dvAux0)),
      hAssign dvWorkA (eV dvHeap),
      hForRange dvI dvIBnd (eC 0) (eV dvAux0)
        (hStore (eAdd (eV dvWorkA) (eV dvI)) (eC 0)),
      hForRange dvI dvIBnd (eC 0) (eV dvAux3)
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvI)),
            hAssign dvTmp2 (eAdd (eV dvAux2) (eMul (eV dvTmp1) (eC 3))),
            hAssign dvTmp2 (eLoad (eV dvTmp2)),
            hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
            hStore (eAdd (eV dvWorkA) (eV dvTmp1)) (eV dvTmp2) ]),
      hAssign dvHeap (eAdd (eV dvWorkA) (eV dvAux1)) ]

/-- Scalar slots clobbered by `hBuildPackSt4Params`. -/
def packPreSt4Clobs : List ℕ :=
  [dvHeap, dvP2, dvWorkA, dvWorkE, dvWorkF, dvWorkG,
   dvAux0, dvAux1, dvAux2, dvAux3, dvI, dvIBnd, dvTmp1, dvTmp2]

/-- Every slot in `packPreSt4Clobs` lies in `[32, 300)`. -/
lemma packPreSt4Clobs_bounds : ∀ x ∈ packPreSt4Clobs, 32 ≤ x ∧ x < 300 := by decide

/-- `packPreSt4Clobs` is disjoint from all persistent scalar slots. -/
lemma packPreSt4Clobs_disjoint :
    ∀ x ∈ packPreSt4Clobs, packPreIsPersistent x = false := by decide

/-- Heap-word upper bound for `hBuildPackSt4Params m`. -/
def packPreSt4HeapSz (m nX L'' : ℕ) : ℕ :=
  packPreNumP m nX L'' + packPreNumA0 m nX L''

/-- Microstep fuel bound for `hBuildPackSt4Params m`. -/
def packPreSt4Cost (m nX L'' w : ℕ) : ℕ :=
  (packPreNumP m nX L'' + packPreNumA0 m nX L'') * (100 * w + 1000) + (100 * w + 2000)

/-- `AllSlotsLt` for `hBuildPackSt4Params`. -/
lemma hBuildPackSt4Params_allSlotsLt (w m : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildPackSt4Params m).AllSlotsLt (2 ^ w) := by
  have hG := packPre_hGeomSizes_slt w m h32 h300
  dsimp only [hBuildPackSt4Params, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | with_reducible exact hG
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_store_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_for_slt h32 h300); rfl; rfl; rfl; rfl; rfl; rfl

/-- `maxConst` bound for `hBuildPackSt4Params`. -/
lemma hBuildPackSt4Params_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackSt4Params m).maxConst < Bnd := by
  have h12 : 12 < Bnd := lt_trans (packColor_twelve_lt_lanePackJ m) hJ
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have hQ : lanePackQ (2 ^ m) < Bnd := lt_trans (packPre_Q_lt_J m) hJ
  have hG := packPre_hGeomSizes_mc m hJ
  dsimp only [hBuildPackSt4Params, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible exact hG
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_store_mc
    | with_reducible apply packPre_for_mc h1
    | with_reducible apply packPre_emc_bin
    | with_reducible apply packPre_emc_load
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hQ
    | (with_reducible apply packPre_emc_small h12); rfl

/-- `NoStoreOut` for `hBuildPackSt4Params`. -/
lemma hBuildPackSt4Params_noStoreOut (m : ℕ) :
    (hBuildPackSt4Params m).NoStoreOut = true := by
  have hG := packPre_hGeomSizes_nso m
  dsimp only [hBuildPackSt4Params, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible exact hG
    | with_reducible apply hForRange_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _

private lemma ppr_st4_loop1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {revP numP : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hrev300 : 300 ≤ revP) (hrev_w : revP + numP < 2 ^ w)
    (hWA : wm dvWorkA = revP) (hA0 : wm dvAux0 = numP) :
    packPre_Runs w R A u Dc
      (hForRange dvI dvIBnd (eC 0) (eV dvAux0) (hStore (eAdd (eV dvWorkA) (eV dvI)) (eC 0)))
      wm (150 + numP * (150 + 174))
      (fun wm' =>
        (∀ i, i < numP → wm' (revP + i) = 0) ∧
        packPre_Fr [dvI, dvIBnd] (fun x => revP ≤ x ∧ x < revP + numP) wm wm') := by
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ i, i < k → wk (revP + i) = 0) ∧
    packPre_Fr [dvI, dvIBnd] (fun x => revP ≤ x ∧ x < revP + numP) wm wk
  refine packPre_r_for0_v hw dvI dvIBnd dvAux0 _ numP 150 hwm rfl rfl rfl rfl rfl hA0
    (hStore_noStoreOut _ _) Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun i hi => (he _ (by omega) (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega)).symm.trans
          (h1 i hi),
        fun x hx hn hm => (he x hx (fun h => hn (by simp [h]))
          (fun h => hn (by simp [h]))).symm.trans (h2 x hx hn hm)⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun k hk wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  have hmod300 : ∀ x, revP ≤ x ∧ x < revP + numP → 300 ≤ x := fun _ h => le_trans hrev300 h.1
  have hwkA : wk dvWorkA = revP := packPre_fr_getR hfr hmod300 rfl hWA
  refine packPre_runs_post
    (packPre_r_s_add_v_c hw dvWorkA dvI 0 rfl rfl hwk hwkA hki (by omega) (Nat.two_pow_pos w))
    fun w1 ⟨v1, f1⟩ => ?_
  refine ⟨packPre_keepM f1 (by omega) rfl hki, packPre_keepM f1 (by omega) rfl hkb, fun i hi => ?_,
    packPre_fr_mem hfr f1 ⟨by omega, by omega⟩⟩
  by_cases hlt : i < k
  · exact (f1 _ (by omega) (by omega)).trans (hprev i hlt)
  · have : i = k := by omega
    subst this; exact v1

private def ppr_st4L2Clobs : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2]

private lemma ppr_st4_loop2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {revP aTbl numNP numP numNTT : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (ha300 : 300 ≤ aTbl) (ha_le : aTbl + 3 * (numP + numNTT) ≤ revP)
    (hrev_w : revP + (numP + numNTT) < 2 ^ w)
    (hWA : wm dvWorkA = revP) (hWE : wm dvWorkE = numNP)
    (hA0 : wm dvAux0 = numP) (hA2 : wm dvAux2 = aTbl) (hA3 : wm dvAux3 = numNTT) :
    packPre_Runs w R A u Dc
      (hForRange dvI dvIBnd (eC 0) (eV dvAux3)
        (mSeqList
          [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvI)),
            hAssign dvTmp2 (eAdd (eV dvAux2) (eMul (eV dvTmp1) (eC 3))),
            hAssign dvTmp2 (eLoad (eV dvTmp2)),
            hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
            hStore (eAdd (eV dvWorkA) (eV dvTmp1)) (eV dvTmp2) ]))
      wm (150 + numNTT * (66 * w + 680 + 174))
      (fun wm' =>
        (∀ k, k < numNTT →
          wm' (revP + (numP + k)) = if wm (aTbl + 3 * (numP + k)) < numNP then 1 else 0) ∧
        packPre_Fr ppr_st4L2Clobs
          (fun x => revP + numP ≤ x ∧ x < revP + (numP + numNTT)) wm wm') := by
  let mod : ℕ → Prop := fun x => revP + numP ≤ x ∧ x < revP + (numP + numNTT)
  have hmod300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun j wj =>
    (∀ k, k < j →
      wj (revP + (numP + k)) = if wm (aTbl + 3 * (numP + k)) < numNP then 1 else 0) ∧
    packPre_Fr ppr_st4L2Clobs mod wm wj
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvAux0) (eV dvI)),
        hAssign dvTmp2 (eAdd (eV dvAux2) (eMul (eV dvTmp1) (eC 3))),
        hAssign dvTmp2 (eLoad (eV dvTmp2)),
        hAssign dvTmp2 (eUlt (eV dvTmp2) (eV dvWorkE)),
        hStore (eAdd (eV dvWorkA) (eV dvTmp1)) (eV dvTmp2) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
  refine packPre_r_for0_v hw dvI dvIBnd dvAux3 _ numNTT (66 * w + 680) hwm rfl rfl rfl rfl rfl
    hA3 hNS Inv
    (fun j wa wb he ⟨h1, h2⟩ =>
      ⟨fun k hk => (he _ (by omega) (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega)).symm.trans
          (h1 k hk),
        fun x hx hn hm => (he x hx (fun h => hn (by simp [ppr_st4L2Clobs, h]))
          (fun h => hn (by simp [ppr_st4L2Clobs, h]))).symm.trans (h2 x hx hn hm)⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun k hk wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  dsimp only [mSeqList]
  refine packPre_runs_le ?_
    (le_of_eq (by ring) : 120 + ((66 * w + 210) + (80 + (120 + 150))) ≤ 66 * w + 680)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_v hw dvTmp1 dvAux0 dvI rfl rfl hwk (packPre_fr_getR hfr hmod300 rfl hA0) hki
      (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have fr1 := packPre_fr_reg hfr f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_mul_c hw dvTmp2 dvAux2 dvTmp1 3 rfl rfl (by decide) hw1
      (packPre_fr_getR fr1 hmod300 rfl hA2) v1 (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have fr2 := packPre_fr_reg fr1 f2 rfl
  have hmem_src : w2 (aTbl + 3 * (numP + k)) = wm (aTbl + 3 * (numP + k)) :=
    packPre_fr_getH fr2 rfl (by omega) (by dsimp only [mod]; omega)
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_v hw dvTmp2 dvTmp2 rfl hw2 v2 (by omega) hmem_src)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have fr3 := packPre_fr_reg fr2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_ult_v hw dvTmp2 dvTmp2 dvWorkE rfl rfl hw3 v3
      (packPre_fr_getR fr3 hmod300 rfl hWE))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have fr4 := packPre_fr_reg fr3 f4 rfl
  have v1_4 := packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1))
  refine packPre_runs_post
    (packPre_r_s_add_v_v hw dvWorkA dvTmp1 dvTmp2 rfl rfl rfl hw4
      (packPre_fr_getR fr4 hmod300 rfl hWA) v1_4 (by omega) v4)
    fun w5 ⟨v5, f5⟩ => ?_
  have haddr300 : 300 ≤ revP + (numP + k) := by omega
  refine ⟨packPre_keepM f5 haddr300 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl
      (packPre_keep f2 rfl (packPre_keep f1 rfl hki)))),
    packPre_keepM f5 haddr300 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl
      (packPre_keep f2 rfl (packPre_keep f1 rfl hkb)))),
    fun j hj => ?_, packPre_fr_mem fr4 f5 ⟨by omega, by omega⟩⟩
  by_cases hlt : j < k
  · have h300j : 300 ≤ revP + (numP + j) := by omega
    have h4 : w4 (revP + (numP + j)) = wk (revP + (numP + j)) :=
      (packPre_keepH f4 rfl h300j).trans ((packPre_keepH f3 rfl h300j).trans
        ((packPre_keepH f2 rfl h300j).trans (packPre_keepH f1 rfl h300j)))
    exact (f5 _ (by omega) (by omega)).trans (h4.trans (hprev j hlt))
  · have : j = k := by omega
    subst this; exact v5

private lemma ppr_st4_cost_le (m nX L'' numNTT w : ℕ)
    (hNTT : numNTT ≤ packPreNumA0 m nX L'') :
    480 + ((66 * w + 150) + (80 + (140 + (140 + (120 + (50 +
      ((150 + packPreNumP m nX L'' * (150 + 174)) +
        ((150 + numNTT * (66 * w + 680 + 174)) + 120)))))))) ≤
      packPreSt4Cost m nX L'' w := by
  dsimp only [packPreSt4Cost]
  have h1 : packPreNumP m nX L'' * 324 ≤ packPreNumP m nX L'' * (100 * w + 1000) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : numNTT * (66 * w + 680 + 174) ≤ packPreNumA0 m nX L'' * (100 * w + 1000) :=
    Nat.mul_le_mul hNTT (by omega)
  have h3 : (packPreNumP m nX L'' + packPreNumA0 m nX L'') * (100 * w + 1000) =
      packPreNumP m nX L'' * (100 * w + 1000) + packPreNumA0 m nX L'' * (100 * w + 1000) :=
    Nat.add_mul _ _ _
  omega

/-- Correctness, cost, heap, and frame theorem for `hBuildPackSt4Params`. -/
lemma evalMemStmt_hBuildPackSt4Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {numA1 : ℕ}
    (cA1 : Fin numA1 ≃ ((canonPackSetup cf.G hd hL cf.eX).phase1 (packDummy b)).Arc)
    {fgPtr hpLo hp0 : ℕ} {wm om : ℕ → ℕ}
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hEnd : hp0 + packPreSt4HeapSz m cf.nX L'' < 2 ^ w)
    (hFG : FGMem wm fgPtr
      (canonPackS3 (canonPackSetup cf.G hd hL cf.eX) (packDummy b))
      (packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX)
      (packPhase3ArcEquiv (canonPackSetup cf.G hd hL cf.eX) (packDummy b) cf.eX cA1)
      hpLo hp0)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L)
    (hFg : wm dvCurFg = fgPtr) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : packPreSt4Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let cA3 := packPhase3ArcEquiv P S cf.eX cA1
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let numA3 := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
      (packNonTTList P S cA1).length
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt4Params m) wm om rem = some (wm', om, rem') ∧
      rem - packPreSt4Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packPreSt4HeapSz m cf.nX L'' ∧
      wm' dvHeap = hp0 + numA3 ∧
      wm' dvP2 = numV1 ∧
      wm' dvWorkA = hp0 ∧
      300 ≤ hp0 ∧ hp0 + numA3 ≤ wm' dvHeap ∧
      (∀ e : Fin numA3, wm' (hp0 + e.val) = 0 ↔ ¬ P.cdRev S (cA3 e)) ∧
      (∀ x, 32 ≤ x → x ∉ packPreSt4Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P S cA3 numV1 numA3
  let numNP := packPreNumNP m cf.nX L''
  let numB := packPreNumB m cf.nX L''
  let numP := packPreNumP m cf.nX L''
  let numNTT := (packNonTTList P S cA1).length
  have hP_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) = numP := by
    dsimp only [numP, packPreNumP, packPreNumB, P, canonPackSetup_m, canonPackSetup_L']
    rw [hd]
  have hA3_eq : numA3 = numP + numNTT := by dsimp only [numA3, numNTT]; rw [hP_eq]
  have hNTT_le : numNTT ≤ packPreNumA0 m cf.nX L'' := by
    refine (packNonTTList_length_le P S cA1).trans ((packPre_phase1_numA1_le cf P S cA1).trans ?_)
    dsimp only [packPreNumA0, packPreNumV0]; rw [hd, hL]
  have hA3_le : numA3 ≤ packPreSt4HeapSz m cf.nX L'' := by
    dsimp only [packPreSt4HeapSz]; omega
  have hP_w : numP < 2 ^ w := by dsimp only [packPreSt4HeapSz] at hEnd; omega
  have hB_w : numB < 2 ^ w := lt_of_le_of_lt (packPre_numB_le_numP m cf.nX L'') hP_w
  obtain ⟨_, _, _, _, _, _, _, hJh, _⟩ := packPre_L_bounds hL h2L_w
  have hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1) := lt_trans (packPre_Q_lt_J m) hJh
  rcases hFG with ⟨hf_nv, hf_na, hf_lo, hf_vt, hf_at, hf_hi, _, hf_a⟩
  set aTbl := wm (fgPtr + 3)
  have hfg300 : 300 ≤ fgPtr := le_trans h300 hf_lo
  have hhp300 : 300 ≤ hp0 := le_trans h300 hHp0
  have ha300 : 300 ≤ aTbl := by omega
  have ha_le : aTbl + 3 * (numP + numNTT) ≤ hp0 := by
    change aTbl + 3 * numA3 ≤ hp0 at hf_hi; rwa [← hA3_eq]
  let preC : List ℕ := [dvWorkG, dvWorkE, dvWorkF, dvAux0, dvP2, dvAux1, dvAux2, dvAux3, dvWorkA]
  have hrun : packPre_Runs w R A u Dc (hBuildPackSt4Params m) wm (packPreSt4Cost m cf.nX L'' w)
      (fun wm' =>
        wm' dvHeap = hp0 + numA3 ∧ wm' dvP2 = numV1 ∧ wm' dvWorkA = hp0 ∧
        (∀ i, i < numP → wm' (hp0 + i) = 0) ∧
        (∀ k, k < numNTT →
          wm' (hp0 + (numP + k)) = if wm (aTbl + 3 * (numP + k)) < numNP then 1 else 0) ∧
        packPre_Fr packPreSt4Clobs (fun x => hp0 ≤ x ∧ x < hp0 + numA3) wm wm') := by
    dsimp only [hBuildPackSt4Params, mSeqList]
    refine packPre_runs_le ?_ (ppr_st4_cost_le m cf.nX L'' numNTT w hNTT_le)
    refine packPre_runs_seq hw hwm (packPre_eval_hGeomSizes hw hwm hL h2L_w hB_w hNX hLm)
      fun w1 hw1 ⟨_, h1E, h1F, fr1⟩ => ?_
    have fr1' : packPre_Fr preC (fun _ => False) wm w1 := packPre_fr_mono fr1 rfl (fun _ h => h)
    refine packPre_runs_seq hw hw1
      (packPre_r_a_mul_c hw dvAux0 dvWorkF (lanePackQ (2 ^ m)) rfl hw1 h1F hQh hP_w)
      fun w2 hw2 ⟨v2, f2⟩ => ?_
    have fr2 := packPre_fr_reg fr1' f2 rfl
    refine packPre_runs_seq hw hw2
      (packPre_r_a_load_v hw dvP2 dvCurFg rfl hw2 (packPre_fr_getR0 fr2 rfl hFg) (by omega)
        ((packPre_fr_getH fr2 rfl hfg300 id).trans hf_nv))
      fun w3 hw3 ⟨v3, f3⟩ => ?_
    have fr3 := packPre_fr_reg fr2 f3 rfl
    refine packPre_runs_seq hw hw3
      (packPre_r_a_load_add_c hw dvAux1 dvCurFg 1 rfl hw3 (packPre_fr_getR0 fr3 rfl hFg)
        (by omega) (by omega) ((packPre_fr_getH fr3 rfl (by omega) id).trans hf_na))
      fun w4 hw4 ⟨v4, f4⟩ => ?_
    have fr4 := packPre_fr_reg fr3 f4 rfl
    refine packPre_runs_seq hw hw4
      (packPre_r_a_load_add_c hw dvAux2 dvCurFg 3 rfl hw4 (packPre_fr_getR0 fr4 rfl hFg)
        (by omega) (by omega) (packPre_fr_getH fr4 rfl (by omega) id))
      fun w5 hw5 ⟨v5, f5⟩ => ?_
    have fr5 := packPre_fr_reg fr4 f5 rfl
    have v2_5 : w5 dvAux0 = numP :=
      packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2))
    have v4_5 : w5 dvAux1 = numA3 := packPre_keep f5 rfl v4
    refine packPre_runs_seq hw hw5
      (packPre_r_a_sub_v hw dvAux3 dvAux1 dvAux0 rfl rfl hw5 v4_5 v2_5 (by omega))
      fun w6 hw6 ⟨v6, f6⟩ => ?_
    have v6' : w6 dvAux3 = numNTT := by rw [v6, hA3_eq, Nat.add_sub_cancel_left]
    have fr6 := packPre_fr_reg fr5 f6 rfl
    refine packPre_runs_seq hw hw6
      (packPre_r_a_v hw dvWorkA dvHeap rfl hw6 (packPre_fr_getR0 fr6 rfl hHp))
      fun w7 hw7 ⟨v7, f7⟩ => ?_
    have fr7 := packPre_fr_reg fr6 f7 rfl
    have h7_A0 : w7 dvAux0 = numP := packPre_keep f7 rfl (packPre_keep f6 rfl v2_5)
    have h7_A1 : w7 dvAux1 = numA3 := packPre_keep f7 rfl (packPre_keep f6 rfl v4_5)
    have h7_A2 : w7 dvAux2 = aTbl := packPre_keep f7 rfl (packPre_keep f6 rfl v5)
    have h7_A3 : w7 dvAux3 = numNTT := packPre_keep f7 rfl v6'
    have h7_P2 : w7 dvP2 = numV1 :=
      packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl v3)))
    have h7_E : w7 dvWorkE = numNP :=
      packPre_keep f7 rfl (packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl
        (packPre_keep f3 rfl (packPre_keep f2 rfl h1E)))))
    refine packPre_runs_seq hw hw7
      (ppr_st4_loop1 hw hw7 hhp300 (by omega) v7 h7_A0)
      fun w8 hw8 ⟨hl1, fr8⟩ => ?_
    have hm8 : ∀ x, hp0 ≤ x ∧ x < hp0 + numP → 300 ≤ x := fun _ h => le_trans hhp300 h.1
    refine packPre_runs_seq hw hw8
      (ppr_st4_loop2 hw hw8 ha300 ha_le (by omega)
        (packPre_fr_getR fr8 hm8 rfl v7) (packPre_fr_getR fr8 hm8 rfl h7_E)
        (packPre_fr_getR fr8 hm8 rfl h7_A0) (packPre_fr_getR fr8 hm8 rfl h7_A2)
        (packPre_fr_getR fr8 hm8 rfl h7_A3))
      fun w9 hw9 ⟨hl2, fr9⟩ => ?_
    have hm9 : ∀ x, hp0 + numP ≤ x ∧ x < hp0 + (numP + numNTT) → 300 ≤ x :=
      fun _ h => by omega
    have h9_WA : w9 dvWorkA = hp0 := packPre_fr_getR fr9 hm9 rfl (packPre_fr_getR fr8 hm8 rfl v7)
    have h9_A1 : w9 dvAux1 = numA3 :=
      packPre_fr_getR fr9 hm9 rfl (packPre_fr_getR fr8 hm8 rfl h7_A1)
    have h9_P2 : w9 dvP2 = numV1 := packPre_fr_getR fr9 hm9 rfl (packPre_fr_getR fr8 hm8 rfl h7_P2)
    refine packPre_runs_post
      (packPre_r_a_add_v hw dvHeap dvWorkA dvAux1 rfl rfl hw9 h9_WA h9_A1 (by omega))
      fun w10 ⟨v10, f10⟩ => ?_
    have fr_all : packPre_Fr packPreSt4Clobs (fun x => hp0 ≤ x ∧ x < hp0 + numA3) wm w10 := by
      have g7 : packPre_Fr packPreSt4Clobs (fun x => hp0 ≤ x ∧ x < hp0 + numA3) wm w7 :=
        packPre_fr_mono fr7 rfl (fun _ h => h.elim)
      have g8 := packPre_fr_trans g7 fr8 rfl (fun _ h => ⟨h.1, by omega⟩)
      have g9 := packPre_fr_trans g8 fr9 rfl (fun _ h => ⟨by omega, by omega⟩)
      exact packPre_fr_reg g9 f10 rfl
    refine ⟨v10, packPre_keep f10 rfl h9_P2, packPre_keep f10 rfl h9_WA, fun i hi => ?_,
      fun k hk => ?_, fr_all⟩
    · exact (packPre_keepH f10 rfl (by omega)).trans
        ((packPre_fr_getH fr9 rfl (by omega) (by omega)).trans (hl1 i hi))
    · have ha_eq : w8 (aTbl + 3 * (numP + k)) = wm (aTbl + 3 * (numP + k)) :=
        (packPre_fr_getH fr8 rfl (by omega) (by omega)).trans
          (packPre_fr_getH fr7 rfl (by omega) id)
      exact (packPre_keepH f10 rfl (by omega)).trans ((hl2 k hk).trans (by rw [ha_eq]))
  obtain ⟨wm', rem', hev, hrem', hwm', hhp', hp2', hwa', hlo, hhi, hfr⟩ := hrun om rem hrem
  refine ⟨wm', rem', hev, hrem', hwm', by omega, by omega, hhp', hp2', hwa', hhp300, by omega,
    fun e => ?_, fun x hx hn hrg => hfr x hx hn (by rw [hhp'] at hrg; omega)⟩
  by_cases hlt : e.val < numP
  · have hlt' : e.val < cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' *
        lanePackQ (2 ^ P.m) := hP_eq.symm ▸ hlt
    have he_eq : cA3 e = Sum.inl (packPieceEquiv P cf.eX ⟨e.val, hlt'⟩) :=
      padZeroArcEquiv_apply_lt (packPieceEquiv P cf.eX) (packNonTTEquiv P S cA1) ⟨e.val, hlt'⟩
    rw [hlo e.val hlt, he_eq]
    exact ⟨fun _ => pack_cdRev_inl P S _, fun _ => rfl⟩
  · have hk : e.val - numP < numNTT := by have := e.isLt; omega
    let z : Fin numNTT := ⟨e.val - numP, hk⟩
    have he_fin : e = ⟨cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' *
        lanePackQ (2 ^ P.m) + z.val, Nat.add_lt_add_left z.isLt _⟩ :=
      Fin.ext (by dsimp only [z]; omega)
    have he_eq : cA3 e = Sum.inr (packNonTTEquiv P S cA1 z) := by
      rw [he_fin]
      exact padZeroArcEquiv_apply_ge (packPieceEquiv P cf.eX) (packNonTTEquiv P S cA1) z
    have hval : e.val = numP + (e.val - numP) := by omega
    have hsrc := (hf_a e).1
    have hsrc' : wm (aTbl + 3 * (numP + (e.val - numP))) =
        ((packPhase1PosEquiv P cf.eX).symm
          (P.phase1Map (cf.G.arcSrc (packNonTTEquiv P S cA1 z).1.1))).val := by
      rw [← hval, hsrc]
      change ((packPhase1PosEquiv P cf.eX).symm
        (P.phase2Src S (P.pieceGroup S (cA3 e)))).val = _
      rw [he_eq]
      rfl
    have hiff : ((packPhase1PosEquiv P cf.eX).symm
        (P.phase1Map (cf.G.arcSrc (packNonTTEquiv P S cA1 z).1.1))).val < numNP ↔
        P.thick (cf.G.arcSrc (packNonTTEquiv P S cA1 z).1.1) :=
      packPre_cV1_phase1Map_lt_iff P cf.eX (cf.G.arcSrc (packNonTTEquiv P S cA1 z).1.1)
    rw [hval, hhi (e.val - numP) hk, hsrc', he_eq, pack_cdRev_inr_iff, ← hiff]
    split_ifs with h <;> simp [h]

/-! ### §4: Compact Row-Store Helpers -/

lemma packPre_r_pair_vv {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p s0 s1 : ℕ)
    {wm : ℕ → ℕ} {a v0 v1 : ℕ}
    (hp : decide (32 ≤ p ∧ p < 300) = true)
    (h0 : decide (32 ≤ s0 ∧ s0 < 300) = true)
    (h1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (ha300 : 300 ≤ a) (halt : a + 1 < 2 ^ w)
    (hv0 : wm s0 = v0) (hv1 : wm s1 = v1) :
    packPre_Runs w R A u Dc (hStorePair (eV p) (eV s0) (eV s1)) wm 220
      (fun wm' => wm' a = v0 ∧ wm' (a + 1) = v1 ∧
        packPre_Fr [] (fun x => x = a ∨ x = a + 1) wm wm') := by
  dsimp only [hStorePair, mSeqList]
  refine packPre_runs_le ?_ (by decide : 80 + 140 ≤ 220)
  refine packPre_runs_seq hw hwm (packPre_r_s_v_v hw p s0 hp h0 hwm ha hv0)
    fun w1 hw1 ⟨u0, f0⟩ => ?_
  refine packPre_runs_post
    (packPre_r_s_add_c_v hw p 1 s1 hp h1 hw1 (packPre_keepM f0 ha300 hp ha) halt
      (packPre_keepM f0 ha300 h1 hv1))
    fun w2 ⟨u1, f1⟩ => ?_
  exact ⟨(f1 a (by omega) (by omega)).trans u0, u1,
    packPre_fr_mem (packPre_fr_mem (packPre_fr_refl _ _ wm) f0 (Or.inl rfl)) f1 (Or.inr rfl)⟩

lemma packPre_r_pair_vc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p s0 c1 : ℕ)
    {wm : ℕ → ℕ} {a v0 : ℕ}
    (hp : decide (32 ≤ p ∧ p < 300) = true)
    (h0 : decide (32 ≤ s0 ∧ s0 < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (ha300 : 300 ≤ a) (halt : a + 1 < 2 ^ w)
    (hv0 : wm s0 = v0) (hc1 : c1 < 2 ^ w) :
    packPre_Runs w R A u Dc (hStorePair (eV p) (eV s0) (eC c1)) wm 220
      (fun wm' => wm' a = v0 ∧ wm' (a + 1) = c1 ∧
        packPre_Fr [] (fun x => x = a ∨ x = a + 1) wm wm') := by
  dsimp only [hStorePair, mSeqList]
  refine packPre_runs_le ?_ (by decide : 80 + 140 ≤ 220)
  refine packPre_runs_seq hw hwm (packPre_r_s_v_v hw p s0 hp h0 hwm ha hv0)
    fun w1 hw1 ⟨u0, f0⟩ => ?_
  refine packPre_runs_post
    (packPre_r_s_add_c_c hw p 1 c1 hp hw1 (packPre_keepM f0 ha300 hp ha) halt hc1)
    fun w2 ⟨u1, f1⟩ => ?_
  exact ⟨(f1 a (by omega) (by omega)).trans u0, u1,
    packPre_fr_mem (packPre_fr_mem (packPre_fr_refl _ _ wm) f0 (Or.inl rfl)) f1 (Or.inr rfl)⟩

lemma packPre_r_pair_cc {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p c0 c1 : ℕ)
    {wm : ℕ → ℕ} {a : ℕ}
    (hp : decide (32 ≤ p ∧ p < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (ha300 : 300 ≤ a) (halt : a + 1 < 2 ^ w)
    (hc0 : c0 < 2 ^ w) (hc1 : c1 < 2 ^ w) :
    packPre_Runs w R A u Dc (hStorePair (eV p) (eC c0) (eC c1)) wm 220
      (fun wm' => wm' a = c0 ∧ wm' (a + 1) = c1 ∧
        packPre_Fr [] (fun x => x = a ∨ x = a + 1) wm wm') := by
  dsimp only [hStorePair, mSeqList]
  refine packPre_runs_le ?_ (by decide : 80 + 140 ≤ 220)
  refine packPre_runs_seq hw hwm (packPre_r_s_v_c hw p c0 hp hwm ha hc0)
    fun w1 hw1 ⟨u0, f0⟩ => ?_
  refine packPre_runs_post
    (packPre_r_s_add_c_c hw p 1 c1 hp hw1 (packPre_keepM f0 ha300 hp ha) halt hc1)
    fun w2 ⟨u1, f1⟩ => ?_
  exact ⟨(f1 a (by omega) (by omega)).trans u0, u1,
    packPre_fr_mem (packPre_fr_mem (packPre_fr_refl _ _ wm) f0 (Or.inl rfl)) f1 (Or.inr rfl)⟩

lemma packPre_r_triple_vvv {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w) (p s0 s1 s2 : ℕ)
    {wm : ℕ → ℕ} {a v0 v1 v2 : ℕ}
    (hp : decide (32 ≤ p ∧ p < 300) = true)
    (h0 : decide (32 ≤ s0 ∧ s0 < 300) = true)
    (h1 : decide (32 ≤ s1 ∧ s1 < 300) = true)
    (h2 : decide (32 ≤ s2 ∧ s2 < 300) = true)
    (hwm : ∀ x, wm x < 2 ^ w) (ha : wm p = a) (ha300 : 300 ≤ a) (halt : a + 2 < 2 ^ w)
    (hv0 : wm s0 = v0) (hv1 : wm s1 = v1) (hv2 : wm s2 = v2) :
    packPre_Runs w R A u Dc (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)) wm 360
      (fun wm' => wm' a = v0 ∧ wm' (a + 1) = v1 ∧ wm' (a + 2) = v2 ∧
        packPre_Fr [] (fun x => a ≤ x ∧ x < a + 3) wm wm') := by
  dsimp only [hStoreTriple, mSeqList]
  refine packPre_runs_le ?_ (by decide : 80 + (140 + 140) ≤ 360)
  refine packPre_runs_seq hw hwm (packPre_r_s_v_v hw p s0 hp h0 hwm ha hv0)
    fun w1 hw1 ⟨u0, f0⟩ => ?_
  have ha1 := packPre_keepM f0 ha300 hp ha
  refine packPre_runs_seq hw hw1
    (packPre_r_s_add_c_v hw p 1 s1 hp h1 hw1 ha1 (by omega) (packPre_keepM f0 ha300 h1 hv1))
    fun w2 hw2 ⟨u1, f1⟩ => ?_
  have ha2 := packPre_keepM f1 (by omega) hp ha1
  refine packPre_runs_post
    (packPre_r_s_add_c_v hw p 2 s2 hp h2 hw2 ha2 halt
      (packPre_keepM f1 (by omega) h2 (packPre_keepM f0 ha300 h2 hv2)))
    fun w3 ⟨u2, f2⟩ => ?_
  refine ⟨(f2 a (by omega) (by omega)).trans ((f1 a (by omega) (by omega)).trans u0),
    (f2 (a + 1) (by omega) (by omega)).trans u1, u2, ?_⟩
  exact packPre_fr_mem (packPre_fr_mem (packPre_fr_mem (packPre_fr_refl _ _ wm)
    f0 ⟨by omega, by omega⟩) f1 ⟨by omega, by omega⟩) f2 ⟨by omega, by omega⟩

lemma packPre_pair_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {p v0 v1 : HExpr} (dp : decide (p.depth ≤ 30) = true)
    (d0 : decide (v0.depth ≤ 31) = true) (d1 : decide (v1.depth ≤ 31) = true)
    (vp : packPre_varsInB p = true) (v0' : packPre_varsInB v0 = true)
    (v1' : packPre_varsInB v1 = true) :
    (hStorePair p v0 v1).AllSlotsLt (2 ^ w) :=
  hStorePair_allSlotsLt w p v0 v1 h32 (of_decide_eq_true dp) (of_decide_eq_true d0)
    (of_decide_eq_true d1) (packPre_vi h300 vp) (packPre_vi h300 v0') (packPre_vi h300 v1')

lemma packPre_triple_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w)
    {p v0 v1 v2 : HExpr} (dp : decide (p.depth ≤ 30) = true)
    (d0 : decide (v0.depth ≤ 31) = true) (d1 : decide (v1.depth ≤ 31) = true)
    (d2 : decide (v2.depth ≤ 31) = true) (vp : packPre_varsInB p = true)
    (v0' : packPre_varsInB v0 = true) (v1' : packPre_varsInB v1 = true)
    (v2' : packPre_varsInB v2 = true) :
    (hStoreTriple p v0 v1 v2).AllSlotsLt (2 ^ w) :=
  hStoreTriple_allSlotsLt w p v0 v1 v2 h32 (of_decide_eq_true dp) (of_decide_eq_true d0)
    (of_decide_eq_true d1) (of_decide_eq_true d2) (packPre_vi h300 vp) (packPre_vi h300 v0')
    (packPre_vi h300 v1') (packPre_vi h300 v2')

lemma packPre_he_heap {idx bnd : ℕ} {wa wb : ℕ → ℕ} {a : ℕ}
    (he : ∀ x, 32 ≤ x → x ≠ idx → x ≠ bnd → wa x = wb x)
    (hi : decide (idx < 300) = true) (hb : decide (bnd < 300) = true)
    (ha : 300 ≤ a) : wb a = wa a :=
  (he a (by omega) (by have := of_decide_eq_true hi; omega)
    (by have := of_decide_eq_true hb; omega)).symm

lemma packPre_he_fr {idx bnd : ℕ} {clobs : List ℕ} {mod : ℕ → Prop} {w0 wa wb : ℕ → ℕ}
    (he : ∀ x, 32 ≤ x → x ≠ idx → x ≠ bnd → wa x = wb x)
    (hi : decide (idx ∈ clobs) = true) (hb : decide (bnd ∈ clobs) = true)
    (hfr : packPre_Fr clobs mod w0 wa) : packPre_Fr clobs mod w0 wb :=
  fun x hx hn hm =>
    (he x hx (fun h => hn (h ▸ of_decide_eq_true hi))
      (fun h => hn (h ▸ of_decide_eq_true hb))).symm.trans (hfr x hx hn hm)

lemma packPre_fr_transB {c1 c2 : List ℕ} {m1 m2 : ℕ → Prop} {w0 w1 w2 : ℕ → ℕ}
    (h1 : packPre_Fr c2 m2 w0 w1) (h2 : packPre_Fr c1 m1 w1 w2)
    (hc : c1.all (fun x => c2.elem x) = true) (hm : ∀ x, m1 x → m2 x) :
    packPre_Fr c2 m2 w0 w2 :=
  fun x hx hn hnm =>
    (h2 x hx (fun hx1 => hn (List.mem_of_elem_eq_true (List.all_eq_true.mp hc x hx1)))
      (fun hx1 => hnm (hm x hx1))).trans (h1 x hx hn hnm)

lemma packPre_fr_monoB {c1 c2 : List ℕ} {m1 m2 : ℕ → Prop} {w0 w1 : ℕ → ℕ}
    (h : packPre_Fr c1 m1 w0 w1) (hc : c1.all (fun x => c2.elem x) = true)
    (hm : ∀ x, m1 x → m2 x) : packPre_Fr c2 m2 w0 w1 :=
  fun x hx hn hnm =>
    h x hx (fun hx1 => hn (List.mem_of_elem_eq_true (List.all_eq_true.mp hc x hx1)))
      (fun hx1 => hnm (hm x hx1))

/-! ### §5: Shared `NewPos` Encode/Decode and `posBase` Subroutines -/

/-- Decodes `q = wm dvI` into `dvTmp7 := g`, `dvTmp6 := j`, `dvTmp1 := ix`
using `dvWorkG = L''` and `dvWorkH = 2 ^ L'' - 1`. -/
def packPreHDecodeNP (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp7 (eAnd (eV dvI) (eV dvWorkH)),
      hAssign dvTmp1 (eShr (eV dvI) (eV dvWorkG)),
      hAssign dvTmp6 (eAnd (eV dvTmp1) (eC (lanePackJ (2 ^ m) - 1))),
      hAssign dvTmp1 (eShr (eV dvTmp1) (eC (packPreLogJ m))) ]

/-- Encodes `(ix, j, g) = (dvTmp1, dvTmp6, dvTmp7)` into `dvTmp1 := (ix * J + j) * 2 ^ L'' + g`
using `dvWorkG = L''`. -/
def packPreHEncodeNP (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eShl (eV dvTmp1) (eC (packPreLogJ m))),
      hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp6)),
      hAssign dvTmp1 (eShl (eV dvTmp1) (eV dvWorkG)),
      hAssign dvTmp1 (eAdd (eV dvTmp1) (eV dvTmp7)) ]

/-- Computes `dvTmp4 := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m`
from `(dvTmp1, dvTmp6, dvTmp7, dvCurL)` using scratch `dvTmp8`. -/
def packPreHPosBase (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp4 (eShl (eV dvTmp1) (eV dvCurL)),
      hAssign dvTmp8 (eShl (eV dvTmp6) (eC (2 * m + 2))),
      hAssign dvTmp4 (eAdd (eV dvTmp4) (eV dvTmp8)),
      hAssign dvTmp8 (eShl (eV dvTmp7) (eC (lanePackBits m))),
      hAssign dvTmp4 (eAdd (eV dvTmp4) (eV dvTmp8)) ]

lemma packPre_eval_decodeNP {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {q L'' : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL'w : L'' < w) (hLJw : packPreLogJ m < w) (hJw : lanePackJ (2 ^ m) < 2 ^ w)
    (hI : wm dvI = q) (hWG : wm dvWorkG = L'') (hWH : wm dvWorkH = 2 ^ L'' - 1) :
    packPre_Runs w R A u Dc (packPreHDecodeNP m) wm 480
      (fun wm' =>
        wm' dvTmp7 = q &&& (2 ^ L'' - 1) ∧
        wm' dvTmp6 = (q >>> L'') &&& (lanePackJ (2 ^ m) - 1) ∧
        wm' dvTmp1 = (q >>> L'') >>> packPreLogJ m ∧
        packPre_Fr [dvTmp1, dvTmp6, dvTmp7] (fun _ => False) wm wm') := by
  dsimp only [packPreHDecodeNP, mSeqList]
  refine packPre_runs_le ?_ (by decide : 120 + (120 + (120 + 120)) ≤ 480)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_and_v hw dvTmp7 dvI dvWorkH rfl rfl hwm hI hWH)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_shr_v hw dvTmp1 dvI dvWorkG rfl rfl hw1
      (packPre_keep f1 rfl hI) (packPre_keep f1 rfl hWG) hL'w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_and_c hw dvTmp6 dvTmp1 (lanePackJ (2 ^ m) - 1) rfl hw2 v2 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_shr_c hw dvTmp1 dvTmp1 (packPreLogJ m) rfl hw3
      (packPre_keep f3 rfl v2) hLJw)
    fun w4 ⟨v4, f4⟩ => ?_
  exact ⟨packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1)),
    packPre_keep f4 rfl v3, v4,
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl) f2 rfl) f3 rfl) f4 rfl⟩

lemma packPre_eval_encodeNP {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX ix j g L'' : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL'w : L'' < w) (hLJw : packPreLogJ m < w)
    (hix : ix < nX) (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'')
    (hNP_w : packPreNumNP m nX L'' < 2 ^ w)
    (hT1 : wm dvTmp1 = ix) (hT6 : wm dvTmp6 = j) (hT7 : wm dvTmp7 = g)
    (hWG : wm dvWorkG = L'') :
    packPre_Runs w R A u Dc (packPreHEncodeNP m) wm 480
      (fun wm' =>
        wm' dvTmp1 = (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g ∧
        packPre_Fr [dvTmp1] (fun _ => False) wm wm') := by
  have hnb : ix * lanePackJ (2 ^ m) + j < nX * lanePackJ (2 ^ m) :=
    packPre_mul_add_lt hix hj
  have htot : (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g < packPreNumNP m nX L'' :=
    packPre_mul_add_lt hnb hg
  have hnb_w : ix * lanePackJ (2 ^ m) + j < 2 ^ w :=
    lt_of_lt_of_le hnb (le_trans (packPre_nX_mul_J_le_numNP m nX L'') (Nat.le_of_lt hNP_w))
  have hixJ_eq : ix * 2 ^ packPreLogJ m = ix * lanePackJ (2 ^ m) := by
    rw [packPre_two_pow_logJ]
  dsimp only [packPreHEncodeNP, mSeqList]
  refine packPre_runs_le ?_ (by decide : 120 + (120 + (120 + 120)) ≤ 480)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_shl_c hw dvTmp1 dvTmp1 (packPreLogJ m) rfl hwm hT1 hLJw
      (by rw [hixJ_eq]; omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  rw [hixJ_eq] at v1
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_v hw dvTmp1 dvTmp1 dvTmp6 rfl rfl hw1 v1
      (packPre_keep f1 rfl hT6) hnb_w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_v hw dvTmp1 dvTmp1 dvWorkG rfl rfl hw2 v2
      (packPre_keep f2 rfl (packPre_keep f1 rfl hWG)) hL'w (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvTmp1 dvTmp1 dvTmp7 rfl rfl hw3 v3
      (packPre_keep f3 rfl (packPre_keep f2 rfl (packPre_keep f1 rfl hT7))) (by omega))
    fun w4 ⟨v4, f4⟩ => ?_
  exact ⟨v4, packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
    (packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl) f2 rfl) f3 rfl) f4 rfl⟩

lemma packPre_eval_posBase {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX ix j g L L'' : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (hLw : L < w)
    (hix : ix < nX) (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'')
    (hV0_w : nX * 2 ^ L < 2 ^ w)
    (hT1 : wm dvTmp1 = ix) (hT6 : wm dvTmp6 = j) (hT7 : wm dvTmp7 = g)
    (hLm : wm dvCurL = L) :
    packPre_Runs w R A u Dc (packPreHPosBase m) wm 600
      (fun wm' =>
        wm' dvTmp4 = ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m ∧
        packPre_Fr [dvTmp4, dvTmp8] (fun _ => False) wm wm') := by
  have hbits_eq := packPre_bits_eq m
  have hlane : j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m < 2 ^ L := by
    have h0 := packPre_packLane_lt (m := m) (L' := L'') (u := 0) (s := 0)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _) hj hg
    rw [hL]; simpa using h0
  have htot : ix * 2 ^ L + (j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m) < nX * 2 ^ L :=
    packPre_mul_add_lt hix hlane
  dsimp only [packPreHPosBase, mSeqList]
  refine packPre_runs_le ?_ (by decide : 120 + (120 + (120 + (120 + 120))) ≤ 600)
  refine packPre_runs_seq hw hwm
    (packPre_r_a_shl_v hw dvTmp4 dvTmp1 dvCurL rfl rfl hwm hT1 hLm hLw (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_shl_c hw dvTmp8 dvTmp6 (2 * m + 2) rfl hw1
      (packPre_keep f1 rfl hT6) (by omega) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_v hw dvTmp4 dvTmp4 dvTmp8 rfl rfl hw2
      (packPre_keep f2 rfl v1) v2 (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  refine packPre_runs_seq hw hw3
    (packPre_r_a_shl_c hw dvTmp8 dvTmp7 (lanePackBits m) rfl hw3
      (packPre_keep f3 rfl (packPre_keep f2 rfl (packPre_keep f1 rfl hT7)))
      (by omega) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvTmp4 dvTmp4 dvTmp8 rfl rfl hw4
      (packPre_keep f4 rfl v3) v4 (by omega))
    fun w5 ⟨v5, f5⟩ => ?_
  exact ⟨v5, packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
    (packPre_fr_reg (packPre_fr_refl _ _ wm) f1 rfl) f2 rfl) f3 rfl) f4 rfl) f5 rfl⟩

lemma packPre_posBase_add_lt {m nX ix j g L L'' t : ℕ}
    (hL : L = lanePackBits m + L'') (hix : ix < nX)
    (hj : j < lanePackJ (2 ^ m)) (hg : g < 2 ^ L'') (ht : t < 2 ^ (2 * m + 2)) :
    t >>> m < 2 ^ (m + 2) ∧ t &&& (2 ^ m - 1) < 2 ^ m ∧
    (ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m) +
      (t &&& (2 ^ m - 1)) * 2 ^ (m + 2) + (t >>> m) < nX * 2 ^ L := by
  have hu : t >>> m < 2 ^ (m + 2) := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add]
    exact lt_of_lt_of_eq ht (by congr 1; omega)
  have hs : t &&& (2 ^ m - 1) < 2 ^ m := by
    rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
  have hl := packPre_packLane_lt hu hs hj hg
  rw [← hL] at hl
  have htot := packPre_mul_add_lt hix hl
  exact ⟨hu, hs, by omega⟩

/-! ### §6: `hBuildPackSt1Params` (`canonPackSt1` / `hBuildMerge`) -/

/-- Prologue A of `hBuildPackSt1Params`: computes sizes and lane masks. -/
def packPreSt1PreA (m : ℕ) : MemStmt :=
  mSeqList
    [ packPre_hGeomSizes m,
      hAssign dvWorkH (eShl (eC 1) (eV dvWorkG)),
      hAssign dvWorkH (eSub (eV dvWorkH) (eC 1)),
      hAssign dvAux0 (eShl (eC 1) (eV dvCurL)),
      hAssign dvAux0 (eSub (eV dvAux0) (eC 1)),
      hAssign dvAux1 (eShl (eV dvCurNX) (eV dvCurL)),
      hAssign dvAux2 (eMul (eV dvWorkF) (eC (lanePackQ (2 ^ m)))),
      hAssign dvAux2 (eAdd (eV dvAux2) (eV dvAux2)),
      hAssign dvAux3 (eAdd (eV dvWorkE) (eV dvAux1)),
      hAssign dvP2 (eAdd (eV dvAux3) (eV dvAux2)) ]

/-- Prologue B of `hBuildPackSt1Params`: allocates `pi`, `chHdr`, `pool0`, `pool1`. -/
def packPreSt1PreB : MemStmt :=
  mSeqList
    [ hAssign dvWorkA (eV dvHeap),
      hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvAux1)),
      hAssign dvP0 (eAdd (eV dvWorkB) (eMul (eV dvP2) (eC 2))),
      hAssign dvP1 (eAdd (eV dvP0) (eV dvAux1)),
      hAssign dvHeap (eAdd (eV dvP1) (eV dvAux1)) ]

/-- Pass 1 of `hBuildPackSt1Params`: fills `pi[v]` and `chHdr[numNP + v]` (plus `pool1[v]`). -/
def packPreSt1Pass1 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvAux1)
    (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvI) (eV dvCurL)),
        hAssign dvTmp2 (eAnd (eV dvI) (eV dvAux0)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp1))),
        hAssign dvTmp3 (eAnd (eV dvTmp3) (eV dvTmp2)),
        packPre_hParity (m + 2),
        hAssign dvTmp4 (eAdd (eV dvWorkE) (eV dvI)),
        hAssign dvTmp5 (eAdd (eV dvWorkB) (eMul (eV dvTmp4) (eC 2))),
        hIfZero (eV dvAcc1)
          (mSeqList
            [ hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvTmp4),
              hAssign dvTmp6 (eAdd (eV dvP1) (eV dvI)),
              hStore (eV dvTmp6) (eV dvI),
              hStorePair (eV dvTmp5) (eV dvTmp6) (eC 1) ])
          (mSeqList
            [ hAssign dvTmp6 (eShr (eV dvTmp2) (eC (2 * m + 2))),
              hAssign dvTmp6 (eAnd (eV dvTmp6) (eC (lanePackJ (2 ^ m) - 1))),
              hAssign dvTmp7 (eShr (eV dvTmp2) (eC (lanePackBits m))),
              packPreHEncodeNP m,
              hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvTmp1),
              hStorePair (eV dvTmp5) (eC 0) (eC 0) ]) ])

/-- Inner loop of Pass 2 of `hBuildPackSt1Params`: emits thick children of one host `q`. -/
def packPreSt1Pass2Inner (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ (2 * m + 2)))
    (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvJ) (eC m)),
        hAssign dvTmp2 (eAnd (eV dvJ) (eC (2 ^ m - 1))),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC (m + 2))),
        hAssign dvTmp2 (eAdd (eV dvTmp4) (eV dvTmp2)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvWorkA) (eV dvTmp2))),
        hIfZero (eUlt (eV dvTmp3) (eV dvWorkE))
          .nop
          (mSeqList
            [ hStore (eAdd (eV dvTmp5) (eV dvAcc1)) (eV dvTmp2),
              hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]) ])

/-- Pass 2 of `hBuildPackSt1Params`: fills `chHdr[q]` and `pool0` for all `q < numNP`. -/
def packPreSt1Pass2 (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvWorkE)
    (mSeqList
      [ packPreHDecodeNP m,
        packPreHPosBase m,
        hAssign dvTmp5 (eShl (eV dvI) (eC (2 * m + 2))),
        hAssign dvTmp5 (eAdd (eV dvP0) (eV dvTmp5)),
        hAssign dvAcc1 (eC 0),
        packPreSt1Pass2Inner m,
        hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 2))),
        hStorePair (eV dvTmp1) (eV dvTmp5) (eV dvAcc1) ])

/-- Pass 3 of `hBuildPackSt1Params`: sets empty `chHdr` rows for the `numP * 2` fresh sites. -/
def packPreSt1Pass3 : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvAux2)
    (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvAux3) (eV dvI)),
        hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvTmp1) (eC 2))),
        hStorePair (eV dvTmp1) (eC 0) (eC 0) ])

/-- Parameter builder for `canonPackSt1` (`hBuildMerge` along `P.phase1Map`, `canonPack1Children`).
Reads `dvCurNX`, `dvCurL`, `dvColArrPtr` (`PackColorMem`), and `dvHeap`.
Sets `dvP2 := numV1`, `dvWorkA := piPtr`, `dvWorkB := chHdrPtr`,
`dvHeap := hp0 + packPreSt1HeapSz m nX L''`. -/
def hBuildPackSt1Params (m : ℕ) : MemStmt :=
  mSeqList
    [ packPreSt1PreA m,
      packPreSt1PreB,
      packPreSt1Pass1 m,
      packPreSt1Pass2 m,
      packPreSt1Pass3 ]

private def ppr_st1PreAClobs : List ℕ :=
  [dvWorkG, dvWorkE, dvWorkF, dvWorkH, dvAux0, dvAux1, dvAux2, dvAux3, dvP2]

private def ppr_st1PreBClobs : List ℕ := [dvWorkA, dvWorkB, dvP0, dvP1, dvHeap]

private def ppr_st1P1Clobs : List ℕ :=
  [dvI, dvIBnd, dvE, dvEBnd, dvAcc1,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

private def ppr_st1P2IClobs : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1]

private def ppr_st1P2Clobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvAcc1,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

private def ppr_st1P3Clobs : List ℕ := [dvI, dvIBnd, dvTmp1]

/-- Scalar slots clobbered by `hBuildPackSt1Params`. -/
def packPreSt1Clobs : List ℕ :=
  [dvHeap, dvP0, dvP1, dvP2, dvWorkA, dvWorkB, dvWorkE, dvWorkF, dvWorkG, dvWorkH,
   dvAux0, dvAux1, dvAux2, dvAux3, dvI, dvIBnd, dvJ, dvJBnd, dvE, dvEBnd, dvAcc1,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

/-- Every slot in `packPreSt1Clobs` lies in `[32, 300)`. -/
lemma packPreSt1Clobs_bounds : ∀ x ∈ packPreSt1Clobs, 32 ≤ x ∧ x < 300 := by decide

/-- `packPreSt1Clobs` is disjoint from all persistent scalar slots. -/
lemma packPreSt1Clobs_disjoint :
    ∀ x ∈ packPreSt1Clobs, packPreIsPersistent x = false := by decide

/-- Exact heap words allocated by `hBuildPackSt1Params m`. -/
def packPreSt1HeapSz (m nX L'' : ℕ) : ℕ :=
  3 * packPreNumV0 m nX L'' + 2 * packPreNumV1 m nX L''

/-- Microstep fuel bound for `hBuildPackSt1Params m`. -/
def packPreSt1Cost (m nX L'' w : ℕ) : ℕ :=
  packPreNumV1 m nX L'' * (100 * w + 600 * m + 5500) + (200 * w + 3000)

/-- `AllSlotsLt` for `hBuildPackSt1Params`. -/
lemma hBuildPackSt1Params_allSlotsLt (w m : ℕ) (h32 : 32 ≤ 2 ^ w) (h300 : 300 ≤ 2 ^ w) :
    (hBuildPackSt1Params m).AllSlotsLt (2 ^ w) := by
  have hG := packPre_hGeomSizes_slt w m h32 h300
  have hP := packPre_hParity_slt w (m + 2) h32 h300
  dsimp only [hBuildPackSt1Params, packPreSt1PreA, packPreSt1PreB, packPreSt1Pass1,
    packPreSt1Pass2, packPreSt1Pass2Inner, packPreSt1Pass3, packPreHDecodeNP,
    packPreHEncodeNP, packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_slt
    | with_reducible exact packPre_nop_slt
    | with_reducible exact hG
    | with_reducible exact hP
    | (with_reducible apply packPre_assign_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_store_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_pair_slt h32 h300) <;> rfl
    | (with_reducible apply packPre_if_slt h32 h300); rfl; rfl
    | (with_reducible apply packPre_for_slt h32 h300); rfl; rfl; rfl; rfl; rfl; rfl

/-- `maxConst` bound for `hBuildPackSt1Params`. -/
lemma hBuildPackSt1Params_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackSt1Params m).maxConst < Bnd := by
  have h12 : 12 < Bnd := lt_trans (packColor_twelve_lt_lanePackJ m) hJ
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have hQ : lanePackQ (2 ^ m) < Bnd := lt_trans (packPre_Q_lt_J m) hJ
  have hK : 2 ^ (2 * m + 2) < Bnd := lt_trans (packColor_two_pow_shift_lt_lanePackJ m) hJ
  have hSh : 2 * m + 2 < Bnd := lt_trans (packColor_shift_lt_lanePackJ m) hJ
  have hB : lanePackBits m < Bnd := lt_trans (packPre_bits_lt_J m) hJ
  have hLJ : packPreLogJ m < Bnd := lt_trans (packPre_logJ_lt_J m) hJ
  have hm : m < Bnd := lt_trans (packPre_m_lt_J m) hJ
  have hm2 : m + 2 < Bnd := lt_trans (packPre_m2_lt_J m) hJ
  have hd1 : 2 ^ m - 1 < Bnd := lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (packPre_d_lt_J m) hJ)
  have hJ1 : lanePackJ (2 ^ m) - 1 < Bnd := lt_of_le_of_lt (Nat.sub_le _ _) hJ
  have hG := packPre_hGeomSizes_mc m hJ
  have hP := packPre_hParity_mc (m + 2) h12 hm2
  dsimp only [hBuildPackSt1Params, packPreSt1PreA, packPreSt1PreB, packPreSt1Pass1,
    packPreSt1Pass2, packPreSt1Pass2Inner, packPreSt1Pass3, packPreHDecodeNP,
    packPreHEncodeNP, packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_mc
    | with_reducible exact packPre_nop_mc h0
    | with_reducible exact hG
    | with_reducible exact hP
    | with_reducible apply packPre_assign_mc
    | with_reducible apply packPre_store_mc
    | with_reducible apply hStorePair_maxConst h1
    | with_reducible apply packPre_if_mc
    | with_reducible apply packPre_for_mc h1
    | with_reducible apply packPre_emc_bin
    | with_reducible apply packPre_emc_load
    | with_reducible exact packPre_emc_var h0
    | with_reducible exact packPre_emc_const hQ
    | with_reducible exact packPre_emc_const hK
    | with_reducible exact packPre_emc_const hSh
    | with_reducible exact packPre_emc_const hB
    | with_reducible exact packPre_emc_const hLJ
    | with_reducible exact packPre_emc_const hm
    | with_reducible exact packPre_emc_const hm2
    | with_reducible exact packPre_emc_const hd1
    | with_reducible exact packPre_emc_const hJ1
    | (with_reducible apply packPre_emc_small h12); rfl

/-- `NoStoreOut` for `hBuildPackSt1Params`. -/
lemma hBuildPackSt1Params_noStoreOut (m : ℕ) :
    (hBuildPackSt1Params m).NoStoreOut = true := by
  have hG := packPre_hGeomSizes_nso m
  have hP := packPre_hParity_nso (m + 2)
  dsimp only [hBuildPackSt1Params, packPreSt1PreA, packPreSt1PreB, packPreSt1Pass1,
    packPreSt1Pass2, packPreSt1Pass2Inner, packPreSt1Pass3, packPreHDecodeNP,
    packPreHEncodeNP, packPreHPosBase, mSeqList]
  repeat' first
    | with_reducible apply packPre_seq_nso
    | with_reducible exact hG
    | with_reducible exact hP
    | with_reducible apply hForRange_noStoreOut
    | with_reducible apply hIfZero_noStoreOut
    | with_reducible exact hAssign_noStoreOut _ _
    | with_reducible exact hStore_noStoreOut _ _
    | with_reducible exact hStorePair_noStoreOut _ _ _
    | rfl

private lemma ppr_st1_preA {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {m nX L L'' : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hV1_w : packPreNumV1 m nX L'' < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L) :
    let numNP := packPreNumNP m nX L''
    let numV0 := packPreNumV0 m nX L''
    let numMN := packPreNumP m nX L'' * 2
    packPre_Runs w R A u Dc (packPreSt1PreA m) wm (66 * w + 1590)
      (fun wm' =>
        wm' dvWorkG = L'' ∧ wm' dvWorkE = numNP ∧
        wm' dvWorkH = 2 ^ L'' - 1 ∧ wm' dvAux0 = 2 ^ L - 1 ∧
        wm' dvAux1 = numV0 ∧ wm' dvAux2 = numMN ∧
        wm' dvAux3 = numNP + numV0 ∧ wm' dvP2 = packPreNumV1 m nX L'' ∧
        packPre_Fr ppr_st1PreAClobs (fun _ => False) wm wm') := by
  intro numNP numV0 numMN
  obtain ⟨hLw, hL'w, _, _, _, _, _, hJh, _⟩ := packPre_L_bounds hL h2L
  have hQh : lanePackQ (2 ^ m) < 2 ^ (w - 1) := lt_trans (packPre_Q_lt_J m) hJh
  have hP_w : packPreNumP m nX L'' < 2 ^ w := by dsimp only [packPreNumV1] at hV1_w; omega
  have hB_w : packPreNumB m nX L'' < 2 ^ w :=
    lt_of_le_of_lt (packPre_numB_le_numP m nX L'') hP_w
  have hV0_eq : nX * 2 ^ L = numV0 := by dsimp only [numV0, packPreNumV0]; rw [hL]
  have hV1_eq : numNP + numV0 + numMN = packPreNumV1 m nX L'' := by
    dsimp only [packPreNumV1, numNP, numV0, numMN]; omega
  dsimp only [packPreSt1PreA, mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) :
    480 + (120 + (120 + (120 + (120 + (120 + ((66 * w + 150) +
      (120 + (120 + 120)))))))) ≤ 66 * w + 1590)
  refine packPre_runs_seq hw hwm (packPre_eval_hGeomSizes hw hwm hL h2L hB_w hNX hLm)
    fun w1 hw1 ⟨h1G, h1E, h1F, fr1⟩ => ?_
  have g1 : packPre_Fr ppr_st1PreAClobs (fun _ => False) wm w1 :=
    packPre_fr_mono fr1 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw1 (packPre_r_a_pow2_v hw dvWorkH dvWorkG rfl hw1 h1G hL'w)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_sub_c hw dvWorkH dvWorkH 1 rfl hw2 v2 Nat.one_le_two_pow)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg (packPre_fr_reg g1 f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_pow2_v hw dvAux0 dvCurL rfl hw3 (packPre_fr_getR0 g3 rfl hLm) hLw)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_seq hw hw4
    (packPre_r_a_sub_c hw dvAux0 dvAux0 1 rfl hw4 v4 Nat.one_le_two_pow)
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have g5 := packPre_fr_reg (packPre_fr_reg g3 f4 rfl) f5 rfl
  refine packPre_runs_seq hw hw5
    (packPre_r_a_shl_v hw dvAux1 dvCurNX dvCurL rfl rfl hw5
      (packPre_fr_getR0 g5 rfl hNX) (packPre_fr_getR0 g5 rfl hLm) hLw
      (by rw [hV0_eq]; omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  rw [hV0_eq] at v6
  have r16 : packPre_Fr [dvWorkH, dvAux0, dvAux1] (fun _ => False) w1 w6 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w1) f2 rfl) f3 rfl) f4 rfl) f5 rfl) f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_mul_c hw dvAux2 dvWorkF (lanePackQ (2 ^ m)) rfl hw6
      (packPre_fr_getR0 r16 rfl h1F) hQh hP_w)
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  refine packPre_runs_seq hw hw7
    (packPre_r_a_add_v hw dvAux2 dvAux2 dvAux2 rfl rfl hw7 v7 v7
      (by change packPreNumP m nX L'' + packPreNumP m nX L'' < 2 ^ w
          dsimp only [packPreNumV1] at hV1_w; omega))
    fun w8 hw8 ⟨v8, f8⟩ => ?_
  have v8' : w8 dvAux2 = numMN := by
    rw [v8]; change packPreNumP m nX L'' + packPreNumP m nX L'' = _; dsimp only [numMN]; omega
  have h8E : w8 dvWorkE = numNP :=
    packPre_keep f8 rfl (packPre_keep f7 rfl (packPre_fr_getR0 r16 rfl h1E))
  have h8A1 : w8 dvAux1 = numV0 := packPre_keep f8 rfl (packPre_keep f7 rfl v6)
  refine packPre_runs_seq hw hw8
    (packPre_r_a_add_v hw dvAux3 dvWorkE dvAux1 rfl rfl hw8 h8E h8A1 (by omega))
    fun w9 hw9 ⟨v9, f9⟩ => ?_
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvP2 dvAux3 dvAux2 rfl rfl hw9 v9 (packPre_keep f9 rfl v8')
      (by rw [hV1_eq]; exact hV1_w))
    fun w10 ⟨v10, f10⟩ => ?_
  have r610 : packPre_Fr [dvAux2, dvAux3, dvP2] (fun _ => False) w6 w10 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ w6) f7 rfl) f8 rfl) f9 rfl) f10 rfl
  have g10 := packPre_fr_trans (packPre_fr_reg g5 f6 rfl) r610 rfl (fun _ h => h)
  exact ⟨packPre_fr_getR0 r610 rfl (packPre_fr_getR0 r16 rfl h1G),
    packPre_keep f10 rfl (packPre_keep f9 rfl h8E),
    packPre_fr_getR0 r610 rfl
      (packPre_keep f6 rfl (packPre_keep f5 rfl (packPre_keep f4 rfl v3))),
    packPre_fr_getR0 r610 rfl (packPre_keep f6 rfl v5),
    packPre_fr_getR0 r610 rfl v6,
    packPre_keep f10 rfl (packPre_keep f9 rfl v8'),
    packPre_keep f10 rfl v9, v10.trans hV1_eq, g10⟩

private lemma ppr_st1_preB {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {hp0 numV0 numV1 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hEnd : hp0 + 3 * numV0 + 2 * numV1 < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hA1 : wm dvAux1 = numV0) (hP2 : wm dvP2 = numV1) :
    let chHdr := hp0 + numV0
    let pool0 := chHdr + 2 * numV1
    let pool1 := pool0 + numV0
    packPre_Runs w R A u Dc packPreSt1PreB wm (66 * w + 620)
      (fun wm' =>
        wm' dvWorkA = hp0 ∧ wm' dvWorkB = chHdr ∧
        wm' dvP0 = pool0 ∧ wm' dvP1 = pool1 ∧ wm' dvHeap = pool1 + numV0 ∧
        packPre_Fr ppr_st1PreBClobs (fun _ => False) wm wm') := by
  intro chHdr pool0 pool1
  dsimp only [packPreSt1PreB, mSeqList]
  refine packPre_runs_le ?_
    (le_of_eq (by ring) : 50 + (120 + ((66 * w + 210) + (120 + 120))) ≤ 66 * w + 620)
  refine packPre_runs_seq hw hwm (packPre_r_a_v hw dvWorkA dvHeap rfl hwm hHp)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have g1 := packPre_fr_reg (packPre_fr_refl ppr_st1PreBClobs (fun _ => False) wm) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_v hw dvWorkB dvWorkA dvAux1 rfl rfl hw1 v1
      (packPre_fr_getR0 g1 rfl hA1) (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 := packPre_fr_reg g1 f2 rfl
  refine packPre_runs_seq hw hw2
    (packPre_r_a_add_mul_c hw dvP0 dvWorkB dvP2 2 rfl rfl (by decide) hw2 v2
      (packPre_fr_getR0 g2 rfl hP2) (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have g3 := packPre_fr_reg g2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvP1 dvP0 dvAux1 rfl rfl hw3 v3
      (packPre_fr_getR0 g3 rfl hA1) (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have g4 := packPre_fr_reg g3 f4 rfl
  refine packPre_runs_post
    (packPre_r_a_add_v hw dvHeap dvP1 dvAux1 rfl rfl hw4 v4
      (packPre_fr_getR0 g4 rfl hA1) (by omega))
    fun w5 ⟨v5, f5⟩ => ?_
  exact ⟨packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1))),
    packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2)),
    packPre_keep f5 rfl (packPre_keep f4 rfl v3),
    packPre_keep f5 rfl v4, v5, packPre_fr_reg g4 f5 rfl⟩

private lemma ppr_st1_pass1 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' colP piP chHdr pool1 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hcol300 : 300 ≤ colP) (hcol_le : colP + nX ≤ piP)
    (hpi_le : piP + packPreNumV0 m nX L'' ≤ chHdr)
    (hch_le : chHdr + 2 * (packPreNumNP m nX L'' + packPreNumV0 m nX L'') ≤ pool1)
    (hp1_w : pool1 + packPreNumV0 m nX L'' < 2 ^ w)
    (hLm : wm dvCurL = L) (hCol : wm dvColArrPtr = colP)
    (hWG : wm dvWorkG = L'') (hWE : wm dvWorkE = packPreNumNP m nX L'')
    (hA0 : wm dvAux0 = 2 ^ L - 1) (hA1 : wm dvAux1 = packPreNumV0 m nX L'')
    (hWA : wm dvWorkA = piP) (hWB : wm dvWorkB = chHdr) (hP1 : wm dvP1 = pool1) :
    let numNP := packPreNumNP m nX L''
    let numV0 := packPreNumV0 m nX L''
    let stepC := 66 * w + 600 * (m + 2) + 2300
    packPre_Runs w R A u Dc (packPreSt1Pass1 m) wm (150 + numV0 * (stepC + 174))
      (fun wm' =>
        (∀ v, v < numV0 →
          let ix := v >>> L
          let lane := v &&& (2 ^ L - 1)
          let par := packPre_parity (m + 2) (wm (colP + ix) &&& lane)
          if par = 0 then
            wm' (piP + v) = numNP + v ∧
            wm' (pool1 + v) = v ∧
            wm' (chHdr + 2 * (numNP + v)) = pool1 + v ∧
            wm' (chHdr + 2 * (numNP + v) + 1) = 1
          else
            let j := (lane >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
            let g := lane >>> lanePackBits m
            wm' (piP + v) = (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g ∧
            wm' (chHdr + 2 * (numNP + v)) = 0 ∧
            wm' (chHdr + 2 * (numNP + v) + 1) = 0) ∧
        packPre_Fr ppr_st1P1Clobs
          (fun x => (piP ≤ x ∧ x < piP + numV0) ∨
            (chHdr + 2 * numNP ≤ x ∧ x < chHdr + 2 * (numNP + numV0)) ∨
            (pool1 ≤ x ∧ x < pool1 + numV0)) wm wm') := by
  intro numNP numV0 stepC
  change piP + numV0 ≤ chHdr at hpi_le
  change chHdr + 2 * (numNP + numV0) ≤ pool1 at hch_le
  change pool1 + numV0 < 2 ^ w at hp1_w
  obtain ⟨hLw, hL'w, hBw, hLJw, hShw, hm2w, _, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJw : lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega))
  have h1w : 1 < 2 ^ w := by have := packPre_512 hw; omega
  have h0w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hV0_eq : numV0 = nX * 2 ^ L := by dsimp only [numV0, packPreNumV0]; rw [hL]
  have hNP_w : numNP < 2 ^ w := by dsimp only [numNP]; omega
  let mod : ℕ → Prop := fun x =>
    (piP ≤ x ∧ x < piP + numV0) ∨
      (chHdr + 2 * numNP ≤ x ∧ x < chHdr + 2 * (numNP + numV0)) ∨
      (pool1 ≤ x ∧ x < pool1 + numV0)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by
    dsimp only [mod] at h; rcases h with h | h | h <;> omega
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk v =>
    let ix := v >>> L
    let lane := v &&& (2 ^ L - 1)
    let par := packPre_parity (m + 2) (wm (colP + ix) &&& lane)
    if par = 0 then
      wk (piP + v) = numNP + v ∧ wk (pool1 + v) = v ∧
      wk (chHdr + 2 * (numNP + v)) = pool1 + v ∧ wk (chHdr + 2 * (numNP + v) + 1) = 1
    else
      let j := (lane >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
      let g := lane >>> lanePackBits m
      wk (piP + v) = (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g ∧
      wk (chHdr + 2 * (numNP + v)) = 0 ∧ wk (chHdr + 2 * (numNP + v) + 1) = 0
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ v, v < k → RowOK wk v) ∧ packPre_Fr ppr_st1P1Clobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvI) (eV dvCurL)),
        hAssign dvTmp2 (eAnd (eV dvI) (eV dvAux0)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp1))),
        hAssign dvTmp3 (eAnd (eV dvTmp3) (eV dvTmp2)),
        packPre_hParity (m + 2),
        hAssign dvTmp4 (eAdd (eV dvWorkE) (eV dvI)),
        hAssign dvTmp5 (eAdd (eV dvWorkB) (eMul (eV dvTmp4) (eC 2))),
        hIfZero (eV dvAcc1)
          (mSeqList
            [ hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvTmp4),
              hAssign dvTmp6 (eAdd (eV dvP1) (eV dvI)),
              hStore (eV dvTmp6) (eV dvI),
              hStorePair (eV dvTmp5) (eV dvTmp6) (eC 1) ])
          (mSeqList
            [ hAssign dvTmp6 (eShr (eV dvTmp2) (eC (2 * m + 2))),
              hAssign dvTmp6 (eAnd (eV dvTmp6) (eC (lanePackJ (2 ^ m) - 1))),
              hAssign dvTmp7 (eShr (eV dvTmp2) (eC (lanePackBits m))),
              packPreHEncodeNP m,
              hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvTmp1),
              hStorePair (eV dvTmp5) (eC 0) (eC 0) ]) ]).NoStoreOut = true := by
    have hP := packPre_hParity_nso (m + 2)
    dsimp only [packPreHEncodeNP, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible exact hP
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | with_reducible exact hStorePair_noStoreOut _ _ _
  have hRow_fr : ∀ {wa wb : ℕ → ℕ} {v : ℕ},
      wb (piP + v) = wa (piP + v) → wb (pool1 + v) = wa (pool1 + v) →
      wb (chHdr + 2 * (numNP + v)) = wa (chHdr + 2 * (numNP + v)) →
      wb (chHdr + 2 * (numNP + v) + 1) = wa (chHdr + 2 * (numNP + v) + 1) →
      RowOK wa v → RowOK wb v := by
    intro wa wb v e1 e2 e3 e4 hR
    dsimp only [RowOK] at hR ⊢
    rw [e1, e2, e3, e4]; exact hR
  refine packPre_r_for0_v hw dvI dvIBnd dvAux1 _ numV0 stepC hwm rfl rfl rfl rfl rfl hA1 hNS Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun v hv => hRow_fr (packPre_he_heap he rfl rfl (by omega))
          (packPre_he_heap he rfl rfl (by omega)) (packPre_he_heap he rfl rfl (by omega))
          (packPre_he_heap he rfl rfl (by omega)) (h1 v hv),
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun v hv wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  let ix := v >>> L
  let lane := v &&& (2 ^ L - 1)
  have hix : ix < nX := by
    dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul ((hv.trans_eq hV0_eq).trans_eq (Nat.mul_comm nX (2 ^ L)))
  have hlane : lane < 2 ^ L := by
    dsimp only [lane]; rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos L)
  let bodyC : List ℕ :=
    [dvE, dvEBnd, dvAcc1, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
  let bmod : ℕ → Prop := fun x =>
    x = piP + v ∨ x = pool1 + v ∨
      x = chHdr + 2 * (numNP + v) ∨ x = chHdr + 2 * (numNP + v) + 1
  have hbm300 : ∀ x, bmod x → 300 ≤ x := fun _ h => by
    dsimp only [bmod] at h; rcases h with rfl | rfl | rfl | rfl <;> omega
  have hfinish : ∀ wf, RowOK wf v → packPre_Fr bodyC bmod wk wf →
      wf dvI = v ∧ wf dvIBnd = numV0 ∧ Inv (v + 1) wf := by
    intro wf hRv hbf
    refine ⟨packPre_fr_getR hbf hbm300 rfl hki, packPre_fr_getR hbf hbm300 rfl hkb,
      fun u' hu' => ?_,
      packPre_fr_trans hfr hbf rfl (fun _ h => by dsimp only [bmod, mod] at h ⊢; omega)⟩
    by_cases hlt : u' < v
    · exact hRow_fr
        (packPre_fr_getH hbf rfl (by omega) (by dsimp only [bmod]; omega))
        (packPre_fr_getH hbf rfl (by omega) (by dsimp only [bmod]; omega))
        (packPre_fr_getH hbf rfl (by omega) (by dsimp only [bmod]; omega))
        (packPre_fr_getH hbf rfl (by omega) (by dsimp only [bmod]; omega))
        (hprev u' hlt)
    · have : u' = v := by omega
      subst this; exact hRv
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by dsimp only [stepC]; ring) :
    120 + (120 + (150 + (120 + ((200 + 600 * (m + 2)) +
      (120 + ((66 * w + 210) + (50 + 1210))))))) ≤ stepC)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_shr_v hw dvTmp1 dvI dvCurL rfl rfl hwk hki
      (packPre_fr_getR hfr hm300 rfl hLm) hLw)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have b1 := packPre_fr_reg (packPre_fr_refl bodyC bmod wk) f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_and_v hw dvTmp2 dvI dvAux0 rfl rfl hw1
      (packPre_fr_getR b1 hbm300 rfl hki)
      (packPre_fr_getR b1 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hA0)))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have b2 := packPre_fr_reg b1 f2 rfl
  have hcol_rd : w2 (colP + ix) = wm (colP + ix) :=
    (packPre_fr_getH b2 rfl (by omega) (by dsimp only [bmod]; omega)).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw2
    (packPre_r_a_load_add_v hw dvTmp3 dvColArrPtr dvTmp1 rfl rfl hw2
      (packPre_fr_getR b2 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hCol))
      (packPre_keep f2 rfl v1) (by omega) (by omega) hcol_rd)
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have b3 := packPre_fr_reg b2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_and_v hw dvTmp3 dvTmp3 dvTmp2 rfl rfl hw3 v3 (packPre_keep f3 rfl v2))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have b4 := packPre_fr_reg b3 f4 rfl
  refine packPre_runs_seq hw hw4 (packPre_eval_hParity hw (m + 2) hw4 hm2w v4)
    fun w5 hw5 ⟨v5, fp5⟩ => ?_
  have b5 := packPre_fr_trans b4 fp5 rfl (fun _ h => h.elim)
  refine packPre_runs_seq hw hw5
    (packPre_r_a_add_v hw dvTmp4 dvWorkE dvI rfl rfl hw5
      (packPre_fr_getR b5 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWE))
      (packPre_fr_getR b5 hbm300 rfl hki) (by omega))
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have b6 := packPre_fr_reg b5 f6 rfl
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_mul_c hw dvTmp5 dvWorkB dvTmp4 2 rfl rfl (by decide) hw6
      (packPre_fr_getR b6 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWB)) v6 (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have b7 := packPre_fr_reg b6 f7 rfl
  have r27 : packPre_Fr [dvTmp3, dvAcc1, dvE, dvEBnd, dvTmp8, dvTmp4, dvTmp5]
      (fun _ => False) w2 w7 :=
    packPre_fr_reg (packPre_fr_reg (packPre_fr_trans
      (packPre_fr_reg (packPre_fr_reg (packPre_fr_refl _ _ w2) f3 rfl) f4 rfl)
      fp5 rfl (fun _ h => h)) f6 rfl) f7 rfl
  have h7T1 : w7 dvTmp1 = ix := packPre_fr_getR0 r27 rfl (packPre_keep f2 rfl v1)
  have h7T2 : w7 dvTmp2 = lane := packPre_fr_getR0 r27 rfl v2
  have h7T4 : w7 dvTmp4 = numNP + v := packPre_keep f7 rfl v6
  have h7Acc : w7 dvAcc1 = packPre_parity (m + 2) (wm (colP + ix) &&& lane) :=
    packPre_keep f7 rfl (packPre_keep f6 rfl v5)
  refine packPre_r_ifZero_v hw dvAcc1 rfl hw7 h7Acc ?_ ?_
  · intro hz wa hwa hfa
    have ba := packPre_fr_eq32 b7 hfa
    refine packPre_runs_le ?_ (by decide : 150 + (120 + (80 + 220)) ≤ 1210)
    refine packPre_runs_seq hw hwa
      (packPre_r_s_add_v_v hw dvWorkA dvI dvTmp4 rfl rfl rfl hwa
        (packPre_fr_getR ba hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWA))
        (packPre_fr_getR ba hbm300 rfl hki) (by omega) ((hfa _ (by decide)).trans h7T4))
      fun wb hwb ⟨ub, fb⟩ => ?_
    have bb := packPre_fr_mem ba fb (Or.inl rfl)
    refine packPre_runs_seq hw hwb
      (packPre_r_a_add_v hw dvTmp6 dvP1 dvI rfl rfl hwb
        (packPre_fr_getR bb hbm300 rfl (packPre_fr_getR hfr hm300 rfl hP1))
        (packPre_fr_getR bb hbm300 rfl hki) (by omega))
      fun wc hwc ⟨vc, fc⟩ => ?_
    have bc := packPre_fr_reg bb fc rfl
    refine packPre_runs_seq hw hwc
      (packPre_r_s_v_v hw dvTmp6 dvI rfl rfl hwc vc (packPre_fr_getR bc hbm300 rfl hki))
      fun wd hwd ⟨ud, fd⟩ => ?_
    have bd := packPre_fr_mem bc fd (Or.inr (Or.inl rfl))
    have hdT5 : wd dvTmp5 = chHdr + 2 * (numNP + v) :=
      packPre_keepM fd (by omega) rfl (packPre_keep fc rfl
        (packPre_keepM fb (by omega) rfl ((hfa _ (by decide)).trans v7)))
    refine packPre_runs_post
      (packPre_r_pair_vc hw dvTmp5 dvTmp6 1 rfl rfl hwd hdT5 (by omega) (by omega)
        (packPre_keepM fd (by omega) rfl vc) h1w)
      fun we ⟨ue0, ue1, fpe⟩ => ?_
    have be := packPre_fr_trans bd fpe rfl (fun _ h => Or.inr (Or.inr h))
    refine hfinish we ?_ be
    dsimp only [RowOK]; rw [if_pos hz]
    exact ⟨(packPre_fr_getH fpe rfl (by omega) (by omega)).trans
        ((fd _ (by omega) (by omega)).trans ((packPre_keepH fc rfl (by omega)).trans ub)),
      (packPre_fr_getH fpe rfl (by omega) (by omega)).trans ud, ue0, ue1⟩
  · intro hnz wa hwa hfa
    have ba := packPre_fr_eq32 b7 hfa
    let j := (lane >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
    let g := lane >>> lanePackBits m
    have hj : j < lanePackJ (2 ^ m) := by
      dsimp only [j]; rw [packPre_and_J_eq_mod]
      exact Nat.mod_lt _ (by have := packColor_twelve_lt_lanePackJ m; omega)
    have hg : g < 2 ^ L'' := by
      dsimp only [g]; rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add, ← hL]; exact hlane)
    refine packPre_runs_le ?_ (by decide : 120 + (120 + (120 + (480 + (150 + 220)))) ≤ 1210)
    refine packPre_runs_seq hw hwa
      (packPre_r_a_shr_c hw dvTmp6 dvTmp2 (2 * m + 2) rfl hwa
        ((hfa _ (by decide)).trans h7T2) hShw)
      fun wb hwb ⟨vb, fb⟩ => ?_
    refine packPre_runs_seq hw hwb
      (packPre_r_a_and_c hw dvTmp6 dvTmp6 (lanePackJ (2 ^ m) - 1) rfl hwb vb (by omega))
      fun wc hwc ⟨vc, fc⟩ => ?_
    refine packPre_runs_seq hw hwc
      (packPre_r_a_shr_c hw dvTmp7 dvTmp2 (lanePackBits m) rfl hwc
        (packPre_keep fc rfl (packPre_keep fb rfl ((hfa _ (by decide)).trans h7T2))) hBw)
      fun wd hwd ⟨vd, fd⟩ => ?_
    have bd := packPre_fr_reg (packPre_fr_reg (packPre_fr_reg ba fb rfl) fc rfl) fd rfl
    refine packPre_runs_seq hw hwd
      (packPre_eval_encodeNP hw m hwd hL'w hLJw hix hj hg hNP_w
        (packPre_keep fd rfl (packPre_keep fc rfl (packPre_keep fb rfl
          ((hfa _ (by decide)).trans h7T1))))
        (packPre_keep fd rfl vc) vd
        (packPre_fr_getR bd hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWG)))
      fun we hwe ⟨ve, fe⟩ => ?_
    have be := packPre_fr_trans bd fe rfl (fun _ h => h.elim)
    refine packPre_runs_seq hw hwe
      (packPre_r_s_add_v_v hw dvWorkA dvI dvTmp1 rfl rfl rfl hwe
        (packPre_fr_getR be hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWA))
        (packPre_fr_getR be hbm300 rfl hki) (by omega) ve)
      fun wf hwf ⟨uf, ff⟩ => ?_
    have bf := packPre_fr_mem be ff (Or.inl rfl)
    have hfT5 : wf dvTmp5 = chHdr + 2 * (numNP + v) :=
      packPre_keepM ff (by omega) rfl (packPre_fr_getR0 fe rfl
        (packPre_keep fd rfl (packPre_keep fc rfl (packPre_keep fb rfl
          ((hfa _ (by decide)).trans v7)))))
    refine packPre_runs_post
      (packPre_r_pair_cc hw dvTmp5 0 0 rfl hwf hfT5 (by omega) (by omega) h0w h0w)
      fun wg ⟨ug0, ug1, fpg⟩ => ?_
    have bg := packPre_fr_trans bf fpg rfl (fun _ h => Or.inr (Or.inr h))
    refine hfinish wg ?_ bg
    dsimp only [RowOK]; rw [if_neg hnz]
    exact ⟨(packPre_fr_getH fpg rfl (by omega) (by omega)).trans uf, ug0, ug1⟩

def packPre_candV (m base t : ℕ) : ℕ :=
  base + (t &&& (2 ^ m - 1)) * 2 ^ (m + 2) + (t >>> m)

private lemma ppr_st1_pass2_inner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {piP chP base numNP numV0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hmw : m < w) (hm2w : m + 2 < w) (hKw : 2 ^ (2 * m + 2) < 2 ^ w)
    (hpi300 : 300 ≤ piP) (hpi_le : piP + numV0 ≤ chP)
    (hch_w : chP + 2 ^ (2 * m + 2) < 2 ^ w)
    (hcand : ∀ t, t < 2 ^ (2 * m + 2) → packPre_candV m base t < numV0)
    (hWA : wm dvWorkA = piP) (hWE : wm dvWorkE = numNP)
    (hT4 : wm dvTmp4 = base) (hT5 : wm dvTmp5 = chP) (hAcc : wm dvAcc1 = 0) :
    let K := 2 ^ (2 * m + 2)
    let f : Fin K → Option ℕ := fun t =>
      let v := packPre_candV m base t.val
      if wm (piP + v) < numNP then some v else none
    let out := (List.finRange K).filterMap f
    packPre_Runs w R A u Dc (packPreSt1Pass2Inner m) wm (150 + K * (1140 + 174))
      (fun wm' =>
        wm' dvAcc1 = out.length ∧
        (∀ i : Fin out.length, wm' (chP + i.val) = out[i.val]'i.isLt) ∧
        packPre_Fr ppr_st1P2IClobs (fun x => chP ≤ x ∧ x < chP + K) wm wm') := by
  intro K f out
  change chP + K < 2 ^ w at hch_w
  have hdw : 2 ^ m - 1 < 2 ^ w :=
    lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hmw)
  let mod : ℕ → Prop := fun x => chP ≤ x ∧ x < chP + K
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    let l := packPre_filterPref K f k
    wk dvAcc1 = l.length ∧
    (∀ i : Fin l.length, wk (chP + i.val) = l[i.val]'i.isLt) ∧
    packPre_Fr ppr_st1P2IClobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eShr (eV dvJ) (eC m)),
        hAssign dvTmp2 (eAnd (eV dvJ) (eC (2 ^ m - 1))),
        hAssign dvTmp2 (eShl (eV dvTmp2) (eC (m + 2))),
        hAssign dvTmp2 (eAdd (eV dvTmp4) (eV dvTmp2)),
        hAssign dvTmp2 (eAdd (eV dvTmp2) (eV dvTmp1)),
        hAssign dvTmp3 (eLoad (eAdd (eV dvWorkA) (eV dvTmp2))),
        hIfZero (eUlt (eV dvTmp3) (eV dvWorkE))
          .nop
          (mSeqList
            [ hStore (eAdd (eV dvTmp5) (eV dvAcc1)) (eV dvTmp2),
              hAssign dvAcc1 (eAdd (eV dvAcc1) (eC 1)) ]) ]).NoStoreOut = true := by
    dsimp only [mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | rfl
  refine packPre_runs_post
    (packPre_r_for0_c hw dvJ dvJBnd K _ 1140 hwm rfl rfl rfl hKw hNS Inv
      (fun k wa wb he ⟨h1, h2, h3⟩ =>
        ⟨(he dvAcc1 (by decide) (by decide) (by decide)).symm.trans h1,
          fun i => (packPre_he_heap he rfl rfl (by omega)).trans (h2 i),
          packPre_he_fr he rfl rfl h3⟩)
      ⟨hAcc, fun i => absurd i.isLt (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
      (fun t ht wk hwk hkj hkb ⟨hcnt, hprev, hfr⟩ => ?_))
    (fun wm' hI => by
      dsimp only [Inv] at hI
      have hfull : packPre_filterPref K f K = out := packPre_filterPref_full K f
      rw [hfull] at hI; exact hI)
  let l := packPre_filterPref K f t
  have hllen : l.length ≤ t := packPre_filterPref_len_le K f t
  let v := packPre_candV m base t
  have hv_lt : v < numV0 := hcand t ht
  have hv_def : base + (t &&& (2 ^ m - 1)) * 2 ^ (m + 2) + (t >>> m) = v := rfl
  dsimp only [mSeqList]
  refine packPre_runs_le ?_
    (by decide : 120 + (120 + (120 + (120 + (120 + (150 + (120 + 270)))))) ≤ 1140)
  refine packPre_runs_seq hw hwk (packPre_r_a_shr_c hw dvTmp1 dvJ m rfl hwk hkj hmw)
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  refine packPre_runs_seq hw hw1
    (packPre_r_a_and_c hw dvTmp2 dvJ (2 ^ m - 1) rfl hw1 (packPre_keep f1 rfl hkj) hdw)
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_c hw dvTmp2 dvTmp2 (m + 2) rfl hw2 v2 hm2w (by omega))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  have r3 : packPre_Fr [dvTmp1, dvTmp2, dvTmp3] (fun _ => False) wk w3 :=
    packPre_fr_reg (packPre_fr_reg
      (packPre_fr_reg (packPre_fr_refl _ _ wk) f1 rfl) f2 rfl) f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp2 dvTmp4 dvTmp2 rfl rfl hw3
      (packPre_fr_getR0 r3 rfl (packPre_fr_getR hfr hm300 rfl hT4)) v3 (by omega))
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  refine packPre_runs_seq hw hw4
    (packPre_r_a_add_v hw dvTmp2 dvTmp2 dvTmp1 rfl rfl hw4 v4
      (packPre_keep f4 rfl (packPre_keep f3 rfl (packPre_keep f2 rfl v1))) (by omega))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have r5 := packPre_fr_reg (packPre_fr_reg r3 f4 rfl) f5 rfl
  have hpi_rd : w5 (piP + v) = wm (piP + v) :=
    (packPre_fr_getH r5 rfl (by omega) id).trans
      (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
  refine packPre_runs_seq hw hw5
    (packPre_r_a_load_add_v hw dvTmp3 dvWorkA dvTmp2 rfl rfl hw5
      (packPre_fr_getR0 r5 rfl (packPre_fr_getR hfr hm300 rfl hWA)) v5
      (by omega) (by omega) hpi_rd)
    fun w6 hw6 ⟨v6, f6⟩ => ?_
  have r6 := packPre_fr_reg r5 f6 rfl
  refine packPre_r_ifZero_ult_v hw dvTmp3 dvWorkE rfl rfl hw6 v6
    (packPre_fr_getR0 r6 rfl (packPre_fr_getR hfr hm300 rfl hWE)) ?_ ?_
  · intro hge wa hwa hfa
    refine packPre_runs_le (packPre_runs_post (packPre_r_nop hwa) fun wb hwb => ?_) (Nat.zero_le _)
    subst hwb
    have ra := packPre_fr_eq32 r6 hfa
    have hfn : f ⟨t, ht⟩ = none := by dsimp only [f]; rw [if_neg hge]
    have hstep := packPre_filterPref_succ_none ht hfn
    refine ⟨packPre_fr_getR0 ra rfl hkj, packPre_fr_getR0 ra rfl hkb, ?_⟩
    dsimp only [Inv]; rw [hstep]
    exact ⟨packPre_fr_getR0 ra rfl hcnt,
      fun i => (packPre_fr_getH ra rfl (by omega) id).trans (hprev i),
      packPre_fr_trans hfr ra rfl (fun _ h => h.elim)⟩
  · intro hlt wa hwa hfa
    have ra := packPre_fr_eq32 r6 hfa
    refine packPre_runs_le ?_ (by decide : 150 + 120 ≤ 270)
    have haAcc : wa dvAcc1 = l.length := packPre_fr_getR0 ra rfl hcnt
    have haT2 : wa dvTmp2 = v := (hfa _ (by decide)).trans (packPre_keep f6 rfl v5)
    refine packPre_runs_seq hw hwa
      (packPre_r_s_add_v_v hw dvTmp5 dvAcc1 dvTmp2 rfl rfl rfl hwa
        (packPre_fr_getR0 ra rfl (packPre_fr_getR hfr hm300 rfl hT5)) haAcc (by omega) haT2)
      fun wb hwb ⟨ub, fb⟩ => ?_
    refine packPre_runs_post
      (packPre_r_a_add_c hw dvAcc1 dvAcc1 1 rfl hwb
        (packPre_keepM fb (by omega) rfl haAcc) (by omega))
      fun wc ⟨vc, fc⟩ => ?_
    have hfs : f ⟨t, ht⟩ = some v := by dsimp only [f]; rw [if_pos hlt]
    have hstep := packPre_filterPref_succ_some ht hfs
    refine ⟨packPre_keep fc rfl (packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkj)),
      packPre_keep fc rfl (packPre_keepM fb (by omega) rfl (packPre_fr_getR0 ra rfl hkb)), ?_⟩
    dsimp only [Inv]; rw [hstep]
    refine ⟨by rw [List.length_append, List.length_singleton]; exact vc, fun i => ?_,
      packPre_fr_reg (packPre_fr_mem (packPre_fr_trans hfr ra rfl (fun _ h => h.elim))
        fb ⟨by omega, by omega⟩) fc rfl⟩
    by_cases hi : i.val < l.length
    · rw [List.getElem_append_left hi]
      exact (packPre_keepH fc rfl (by omega)).trans
        ((fb _ (by omega) (by omega)).trans
          ((packPre_fr_getH ra rfl (by omega) id).trans (hprev ⟨i.val, hi⟩)))
    · have hlen' : (packPre_filterPref K f t ++ [v]).length = l.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have hie : i.val = l.length := by have := i.isLt.trans_eq hlen'; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
      simp only [List.getElem_singleton, hie]
      exact (packPre_keepH fc rfl (by omega)).trans ub

private lemma ppr_st1_pass2 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' piP chHdr pool0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hpi300 : 300 ≤ piP) (hpi_le : piP + packPreNumV0 m nX L'' ≤ chHdr)
    (hch_le : chHdr + 2 * packPreNumNP m nX L'' ≤ pool0)
    (hp0_w : pool0 + packPreNumV0 m nX L'' < 2 ^ w)
    (hLm : wm dvCurL = L) (hWG : wm dvWorkG = L'') (hWH : wm dvWorkH = 2 ^ L'' - 1)
    (hWE : wm dvWorkE = packPreNumNP m nX L'') (hWA : wm dvWorkA = piP)
    (hWB : wm dvWorkB = chHdr) (hP0 : wm dvP0 = pool0) :
    let numNP := packPreNumNP m nX L''
    let K := 2 ^ (2 * m + 2)
    let stepC := 66 * w + 1950 + K * 1314
    packPre_Runs w R A u Dc (packPreSt1Pass2 m) wm (150 + numNP * (stepC + 174))
      (fun wm' =>
        (∀ q, q < numNP →
          let g := q &&& (2 ^ L'' - 1)
          let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
          let ix := (q >>> L'') >>> packPreLogJ m
          let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
          let out := (List.finRange K).filterMap fun t =>
            let v := packPre_candV m base t.val
            if wm (piP + v) < numNP then some v else none
          wm' (chHdr + 2 * q) = pool0 + q * K ∧
          wm' (chHdr + 2 * q + 1) = out.length ∧
          ∀ i : Fin out.length, wm' (pool0 + q * K + i.val) = out[i.val]'i.isLt) ∧
        packPre_Fr ppr_st1P2Clobs
          (fun x => (chHdr ≤ x ∧ x < chHdr + 2 * numNP) ∨
            (pool0 ≤ x ∧ x < pool0 + packPreNumV0 m nX L'')) wm wm') := by
  intro numNP K stepC
  let numV0 := packPreNumV0 m nX L''
  change piP + numV0 ≤ chHdr at hpi_le
  change chHdr + 2 * numNP ≤ pool0 at hch_le
  change pool0 + numV0 < 2 ^ w at hp0_w
  obtain ⟨hLw, hL'w, _, hLJw, hShw, hm2w, hmw, hJh, _⟩ := packPre_L_bounds hL h2L
  have hJw : lanePackJ (2 ^ m) < 2 ^ w :=
    lt_of_lt_of_le hJh (Nat.pow_le_pow_right (by decide) (by omega))
  have hKw : K < 2 ^ w := lt_trans (packColor_two_pow_shift_lt_lanePackJ m) hJw
  have hV0_K : numNP * K = numV0 := (packPre_numV0_eq m nX L'').symm
  have hV0_eq : nX * 2 ^ L = numV0 := by dsimp only [numV0, packPreNumV0]; rw [hL]
  let mod : ℕ → Prop := fun x =>
    (chHdr ≤ x ∧ x < chHdr + 2 * numNP) ∨ (pool0 ≤ x ∧ x < pool0 + numV0)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by
    dsimp only [mod] at h; rcases h with h | h <;> omega
  let outOf : ℕ → List ℕ := fun q =>
    let g := q &&& (2 ^ L'' - 1)
    let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
    let ix := (q >>> L'') >>> packPreLogJ m
    let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
    (List.finRange K).filterMap fun t =>
      let v := packPre_candV m base t.val
      if wm (piP + v) < numNP then some v else none
  let RowOK : (ℕ → ℕ) → ℕ → Prop := fun wk q =>
    wk (chHdr + 2 * q) = pool0 + q * K ∧
    wk (chHdr + 2 * q + 1) = (outOf q).length ∧
    ∀ i : Fin (outOf q).length, wk (pool0 + q * K + i.val) = (outOf q)[i.val]'i.isLt
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ q, q < k → RowOK wk q) ∧ packPre_Fr ppr_st1P2Clobs mod wm wk
  have hNS : (mSeqList
      [ packPreHDecodeNP m, packPreHPosBase m,
        hAssign dvTmp5 (eShl (eV dvI) (eC (2 * m + 2))),
        hAssign dvTmp5 (eAdd (eV dvP0) (eV dvTmp5)),
        hAssign dvAcc1 (eC 0),
        packPreSt1Pass2Inner m,
        hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 2))),
        hStorePair (eV dvTmp1) (eV dvTmp5) (eV dvAcc1) ]).NoStoreOut = true := by
    dsimp only [packPreHDecodeNP, packPreHPosBase, packPreSt1Pass2Inner, mSeqList]
    repeat' first
      | with_reducible apply packPre_seq_nso
      | with_reducible apply hForRange_noStoreOut
      | with_reducible apply hIfZero_noStoreOut
      | with_reducible exact hAssign_noStoreOut _ _
      | with_reducible exact hStore_noStoreOut _ _
      | with_reducible exact hStorePair_noStoreOut _ _ _
      | rfl
  refine packPre_r_for0_v hw dvI dvIBnd dvWorkE _ numNP stepC hwm rfl rfl rfl rfl rfl hWE hNS Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun q hq => by
        obtain ⟨r0, r1, ri⟩ := h1 q hq
        exact ⟨(packPre_he_heap he rfl rfl (by omega)).trans r0,
          (packPre_he_heap he rfl rfl (by omega)).trans r1,
          fun i => (packPre_he_heap he rfl rfl (by omega)).trans (ri i)⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun q hq wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  let g := q &&& (2 ^ L'' - 1)
  let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
  let ix := (q >>> L'') >>> packPreLogJ m
  let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
  have hg : g < 2 ^ L'' := by
    dsimp only [g]; rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos L'')
  have hj : j < lanePackJ (2 ^ m) := by
    dsimp only [j]; rw [packPre_and_J_eq_mod]
    exact Nat.mod_lt _ (by have := packColor_twelve_lt_lanePackJ m; omega)
  have hnb : q >>> L'' < nX * lanePackJ (2 ^ m) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hix : ix < nX := by
    dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow, packPre_two_pow_logJ]
    exact Nat.div_lt_of_lt_mul (hnb.trans_eq (Nat.mul_comm _ _))
  have hqK : q * K + K ≤ numV0 := by
    rw [← hV0_K]
    calc q * K + K = (q + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ numNP * K := Nat.mul_le_mul_right K hq
  have hcand : ∀ t, t < K → packPre_candV m base t < numV0 := fun t ht =>
    (packPre_posBase_add_lt hL hix hj hg ht).2.2.trans_eq hV0_eq
  let bodyC : List ℕ :=
    [dvJ, dvJBnd, dvAcc1, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
  let bmod : ℕ → Prop := fun x =>
    (x = chHdr + 2 * q ∨ x = chHdr + 2 * q + 1) ∨
      (pool0 + q * K ≤ x ∧ x < pool0 + q * K + K)
  have hbm300 : ∀ x, bmod x → 300 ≤ x := fun _ h => by
    dsimp only [bmod] at h; rcases h with (rfl | rfl) | h <;> omega
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by dsimp only [stepC]; ring) :
    480 + (600 + (120 + (120 + (50 + ((150 + K * (1140 + 174)) +
      ((66 * w + 210) + 220)))))) ≤ stepC)
  refine packPre_runs_seq hw hwk
    (packPre_eval_decodeNP hw m hwk hL'w hLJw hJw hki
      (packPre_fr_getR hfr hm300 rfl hWG) (packPre_fr_getR hfr hm300 rfl hWH))
    fun w1 hw1 ⟨v1g, v1j, v1x, fd1⟩ => ?_
  have b1 : packPre_Fr bodyC bmod wk w1 := packPre_fr_mono fd1 rfl (fun _ h => h.elim)
  refine packPre_runs_seq hw hw1
    (packPre_eval_posBase hw m hw1 hL hLw hix hj hg (by rw [hV0_eq]; omega)
      v1x v1j v1g (packPre_fr_getR b1 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hLm)))
    fun w2 hw2 ⟨v2, fp2⟩ => ?_
  have b2 := packPre_fr_trans b1 fp2 rfl (fun _ h => h.elim)
  have hqK_w : pool0 + q * K + K < 2 ^ w :=
    lt_of_le_of_lt (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqK pool0) hp0_w
  have hqK_w0 : pool0 + q * K < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hqK_w
  refine packPre_runs_seq hw hw2
    (packPre_r_a_shl_c hw dvTmp5 dvI (2 * m + 2) rfl hw2
      (packPre_fr_getR b2 hbm300 rfl hki) hShw
      (lt_of_le_of_lt (Nat.le_add_left _ _) hqK_w0))
    fun w3 hw3 ⟨v3, f3⟩ => ?_
  change w3 dvTmp5 = q * K at v3
  have b3 := packPre_fr_reg b2 f3 rfl
  refine packPre_runs_seq hw hw3
    (packPre_r_a_add_v hw dvTmp5 dvP0 dvTmp5 rfl rfl hw3
      (packPre_fr_getR b3 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hP0)) v3 hqK_w0)
    fun w4 hw4 ⟨v4, f4⟩ => ?_
  have b4 := packPre_fr_reg b3 f4 rfl
  refine packPre_runs_seq hw hw4 (packPre_r_a_c hw dvAcc1 0 hw4 (Nat.two_pow_pos w))
    fun w5 hw5 ⟨v5, f5⟩ => ?_
  have b5 := packPre_fr_reg b4 f5 rfl
  refine packPre_runs_seq hw hw5
    (ppr_st1_pass2_inner hw m hw5 hmw hm2w hKw hpi300
      (le_trans hpi_le (le_trans (Nat.le_add_right _ _) (le_trans hch_le (Nat.le_add_right _ _))))
      hqK_w hcand
      (packPre_fr_getR b5 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWA))
      (packPre_fr_getR b5 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWE))
      (packPre_keep f5 rfl (packPre_keep f4 rfl (packPre_keep f3 rfl v2)))
      (packPre_keep f5 rfl v4) v5)
    fun w6 hw6 ⟨h6cnt, h6el, fi6⟩ => ?_
  have b6 := packPre_fr_trans b5 fi6 rfl (fun _ h => Or.inr h)
  have hmi6 : ∀ x, pool0 + q * K ≤ x ∧ x < pool0 + q * K + K → 300 ≤ x :=
    fun _ h => by omega
  have h6T5 : w6 dvTmp5 = pool0 + q * K :=
    packPre_fr_getR fi6 hmi6 rfl (packPre_keep f5 rfl v4)
  refine packPre_runs_seq hw hw6
    (packPre_r_a_add_mul_c hw dvTmp1 dvWorkB dvI 2 rfl rfl (by decide) hw6
      (packPre_fr_getR b6 hbm300 rfl (packPre_fr_getR hfr hm300 rfl hWB))
      (packPre_fr_getR b6 hbm300 rfl hki) (by omega))
    fun w7 hw7 ⟨v7, f7⟩ => ?_
  have b7 := packPre_fr_reg b6 f7 rfl
  refine packPre_runs_post
    (packPre_r_pair_vv hw dvTmp1 dvTmp5 dvAcc1 rfl rfl rfl hw7 v7 (by omega) (by omega)
      (packPre_keep f7 rfl h6T5) (packPre_keep f7 rfl h6cnt))
    fun w8 ⟨u0, u1, fp8⟩ => ?_
  have b8 := packPre_fr_trans b7 fp8 rfl (fun _ h => Or.inl h)
  refine ⟨packPre_fr_getR b8 hbm300 rfl hki, packPre_fr_getR b8 hbm300 rfl hkb,
    fun q' hq' => ?_,
    packPre_fr_trans hfr b8 rfl (fun _ h => by dsimp only [bmod, mod] at h ⊢; omega)⟩
  by_cases hlt : q' < q
  · obtain ⟨r0, r1, ri⟩ := hprev q' hlt
    have hq'K : q' * K + K ≤ q * K := by
      calc q' * K + K = (q' + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q * K := Nat.mul_le_mul_right K hlt
    refine ⟨(packPre_fr_getH b8 rfl (by omega) (by dsimp only [bmod]; omega)).trans r0,
      (packPre_fr_getH b8 rfl (by omega) (by dsimp only [bmod]; omega)).trans r1, fun i => ?_⟩
    have hiK : i.val < K := lt_of_lt_of_le i.isLt
      ((List.length_filterMap_le _ _).trans (by simp))
    exact (packPre_fr_getH b8 rfl (by omega) (by dsimp only [bmod]; omega)).trans (ri i)
  · have : q' = q := by omega
    subst this
    have hout_eq : ((List.finRange K).filterMap fun t =>
        if w5 (piP + packPre_candV m base t.val) < numNP then
          some (packPre_candV m base t.val) else none) = outOf q' := by
      refine List.filterMap_congr fun t _ => ?_
      have ht_lt := hcand t.val t.isLt
      have hpi5 : w5 (piP + packPre_candV m base t.val) = wm (piP + packPre_candV m base t.val) :=
        (packPre_fr_getH b5 rfl (by omega) (by dsimp only [bmod]; omega)).trans
          (packPre_fr_getH hfr rfl (by omega) (by dsimp only [mod]; omega))
      rw [hpi5]
    refine ⟨u0, u1.trans (congrArg List.length hout_eq), fun i => ?_⟩
    have hiK : i.val < K := lt_of_lt_of_le i.isLt
      ((List.length_filterMap_le _ _).trans (by simp))
    have h86 : w8 (pool0 + q' * K + i.val) = w6 (pool0 + q' * K + i.val) :=
      (packPre_fr_getH fp8 rfl (by omega) (by omega)).trans (packPre_keepH f7 rfl (by omega))
    have htr : ∀ (L1 : List ℕ) (hL1 : L1 = outOf q')
        (hel : ∀ j' : Fin L1.length, w6 (pool0 + q' * K + j'.val) = L1[j'.val]'j'.isLt),
        w6 (pool0 + q' * K + i.val) = (outOf q')[i.val]'i.isLt := by
      rintro _ rfl hel; exact hel i
    exact h86.trans (htr _ hout_eq h6el)

private lemma ppr_st1_pass3 {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {chHdr off numMN : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hch300 : 300 ≤ chHdr) (hch_w : chHdr + 2 * (off + numMN) < 2 ^ w)
    (hWB : wm dvWorkB = chHdr) (hA3 : wm dvAux3 = off) (hA2 : wm dvAux2 = numMN) :
    packPre_Runs w R A u Dc packPreSt1Pass3 wm (150 + numMN * (66 * w + 550 + 174))
      (fun wm' =>
        (∀ t, t < numMN →
          wm' (chHdr + 2 * (off + t)) = 0 ∧ wm' (chHdr + 2 * (off + t) + 1) = 0) ∧
        packPre_Fr ppr_st1P3Clobs
          (fun x => chHdr + 2 * off ≤ x ∧ x < chHdr + 2 * (off + numMN)) wm wm') := by
  have h0w : 0 < 2 ^ w := Nat.two_pow_pos w
  let mod : ℕ → Prop := fun x => chHdr + 2 * off ≤ x ∧ x < chHdr + 2 * (off + numMN)
  have hm300 : ∀ x, mod x → 300 ≤ x := fun _ h => by dsimp only [mod] at h; omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun k wk =>
    (∀ t, t < k → wk (chHdr + 2 * (off + t)) = 0 ∧ wk (chHdr + 2 * (off + t) + 1) = 0) ∧
    packPre_Fr ppr_st1P3Clobs mod wm wk
  have hNS : (mSeqList
      [ hAssign dvTmp1 (eAdd (eV dvAux3) (eV dvI)),
        hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvTmp1) (eC 2))),
        hStorePair (eV dvTmp1) (eC 0) (eC 0) ]).NoStoreOut = true :=
    packPre_seq_nso (hAssign_noStoreOut _ _)
      (packPre_seq_nso (hAssign_noStoreOut _ _) (hStorePair_noStoreOut _ _ _))
  refine packPre_r_for0_v hw dvI dvIBnd dvAux2 _ numMN (66 * w + 550) hwm
    rfl rfl rfl rfl rfl hA2 hNS Inv
    (fun k wa wb he ⟨h1, h2⟩ =>
      ⟨fun t ht => ⟨(packPre_he_heap he rfl rfl (by omega)).trans (h1 t ht).1,
          (packPre_he_heap he rfl rfl (by omega)).trans (h1 t ht).2⟩,
        packPre_he_fr he rfl rfl h2⟩)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), packPre_fr_refl _ _ wm⟩
    (fun t ht wk hwk hki hkb ⟨hprev, hfr⟩ => ?_)
  dsimp only [mSeqList]
  refine packPre_runs_le ?_ (le_of_eq (by ring) : 120 + ((66 * w + 210) + 220) ≤ 66 * w + 550)
  refine packPre_runs_seq hw hwk
    (packPre_r_a_add_v hw dvTmp1 dvAux3 dvI rfl rfl hwk
      (packPre_fr_getR hfr hm300 rfl hA3) hki (by omega))
    fun w1 hw1 ⟨v1, f1⟩ => ?_
  have g1 := packPre_fr_reg hfr f1 rfl
  refine packPre_runs_seq hw hw1
    (packPre_r_a_add_mul_c hw dvTmp1 dvWorkB dvTmp1 2 rfl rfl (by decide) hw1
      (packPre_fr_getR g1 hm300 rfl hWB) v1 (by omega))
    fun w2 hw2 ⟨v2, f2⟩ => ?_
  have g2 := packPre_fr_reg g1 f2 rfl
  refine packPre_runs_post
    (packPre_r_pair_cc hw dvTmp1 0 0 rfl hw2 v2 (by omega) (by omega) h0w h0w)
    fun w3 ⟨u0, u1, fp3⟩ => ?_
  have hmp : ∀ x, x = chHdr + 2 * (off + t) ∨ x = chHdr + 2 * (off + t) + 1 → 300 ≤ x :=
    fun _ h => by rcases h with rfl | rfl <;> omega
  refine ⟨packPre_fr_getR fp3 hmp rfl (packPre_keep f2 rfl (packPre_keep f1 rfl hki)),
    packPre_fr_getR fp3 hmp rfl (packPre_keep f2 rfl (packPre_keep f1 rfl hkb)),
    fun j hj => ?_,
    packPre_fr_trans g2 fp3 rfl (fun _ h => by dsimp only [mod]; omega)⟩
  by_cases hlt : j < t
  · obtain ⟨r0, r1⟩ := hprev j hlt
    exact ⟨(packPre_fr_getH fp3 rfl (by omega) (by omega)).trans
        ((packPre_keepH f2 rfl (by omega)).trans ((packPre_keepH f1 rfl (by omega)).trans r0)),
      (packPre_fr_getH fp3 rfl (by omega) (by omega)).trans
        ((packPre_keepH f2 rfl (by omega)).trans ((packPre_keepH f1 rfl (by omega)).trans r1))⟩
  · have : j = t := by omega
    subst this; exact ⟨u0, u1⟩

private lemma ppr_st1_cost_le (m nX L'' w : ℕ) :
    let numNP := packPreNumNP m nX L''
    let numV0 := packPreNumV0 m nX L''
    let numMN := packPreNumP m nX L'' * 2
    let K := 2 ^ (2 * m + 2)
    (66 * w + 1590) + ((66 * w + 620) +
      ((150 + numV0 * (66 * w + 600 * (m + 2) + 2300 + 174)) +
        ((150 + numNP * (66 * w + 1950 + K * 1314 + 174)) +
          (150 + numMN * (66 * w + 550 + 174))))) ≤
      packPreSt1Cost m nX L'' w := by
  intro numNP numV0 numMN K
  have hVK : numNP * K = numV0 := (packPre_numV0_eq m nX L'').symm
  have hlhs : (66 * w + 1590) + ((66 * w + 620) +
      ((150 + numV0 * (66 * w + 600 * (m + 2) + 2300 + 174)) +
        ((150 + numNP * (66 * w + 1950 + K * 1314 + 174)) +
          (150 + numMN * (66 * w + 550 + 174))))) =
      numNP * (66 * w + 2124) + numV0 * (66 * w + 600 * m + 4988) +
        numMN * (66 * w + 724) + (132 * w + 2660) := by
    rw [← hVK]; ring
  rw [hlhs]
  have h1 : numNP * (66 * w + 2124) ≤ numNP * (100 * w + 600 * m + 5500) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : numV0 * (66 * w + 600 * m + 4988) ≤ numV0 * (100 * w + 600 * m + 5500) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : numMN * (66 * w + 724) ≤ numMN * (100 * w + 600 * m + 5500) :=
    Nat.mul_le_mul_left _ (by omega)
  have hrhs : packPreSt1Cost m nX L'' w =
      numNP * (100 * w + 600 * m + 5500) + numV0 * (100 * w + 600 * m + 5500) +
        numMN * (100 * w + 600 * m + 5500) + (200 * w + 3000) := by
    dsimp only [packPreSt1Cost, packPreNumV1, numNP, numV0, numMN]; ring
  have h4 : 132 * w + 2660 ≤ 200 * w + 3000 :=
    Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
  rw [hrhs]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private lemma ppr_st1_children_inl_eq (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (q : Fin (cf.nX * lanePackJ (2 ^ m) * 2 ^ L''))
    (piFn : ℕ → ℕ)
    (hpi : ∀ v : Fin (cf.nX * 2 ^ cf.G.L),
      piFn v.val = ((packPhase1PosEquiv (canonPackSetup cf.G hd hL cf.eX) cf.eX).symm
        ((canonPackSetup cf.G hd hL cf.eX).phase1Map (canonPosEquiv cf v))).val) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let p := packNewPosEquiv P cf.eX q
    let g := q.val &&& (2 ^ L'' - 1)
    let j := (q.val >>> L'') &&& (lanePackJ (2 ^ m) - 1)
    let ix := (q.val >>> L'') >>> packPreLogJ m
    let base := ix * 2 ^ cf.G.L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
    ((List.finRange (2 ^ (2 * m + 2))).filterMap fun t =>
      let v := packPre_candV m base t.val
      if piFn v < packPreNumNP m cf.nX L'' then some v else none) =
    (canonPack1Children P (Sum.inl p)).map (fun z => ((canonPosEquiv cf).symm z.1).val) := by
  intro P p g j ix base
  obtain ⟨hg_eq, hj_eq, hix_eq⟩ := packPre_packNewPos_decode P cf.eX q
  have hix_eq' : (cf.eX.symm p.1.1).val = ix := hix_eq
  have hj_eq' : ((canonTagEquiv P.m).symm p.1.2).val = j := hj_eq
  have hg_eq' : (finVecEquiv P.L' p.2).val = g := hg_eq
  have hix_lt : ix < cf.nX := hix_eq' ▸ (cf.eX.symm p.1.1).isLt
  have hj_lt : j < lanePackJ (2 ^ m) := hj_eq' ▸ ((canonTagEquiv P.m).symm p.1.2).isLt
  have hg_lt : g < 2 ^ L'' := hg_eq' ▸ (finVecEquiv P.L' p.2).isLt
  have hp_j : canonTagEquiv P.m ⟨j, hj_lt⟩ = p.1.2 := by
    have h : (⟨j, hj_lt⟩ : Fin (lanePackJ (2 ^ P.m))) = (canonTagEquiv P.m).symm p.1.2 :=
      Fin.ext hj_eq'.symm
    rw [h, Equiv.apply_symm_apply]
  have hp_g : natToVec P.L' g = p.2 := by
    change (finVecEquiv P.L').symm ⟨g, hg_lt⟩ = p.2
    have h : (⟨g, hg_lt⟩ : Fin (2 ^ P.L')) = finVecEquiv P.L' p.2 := Fin.ext hg_eq'.symm
    rw [h, Equiv.symm_apply_apply]
  dsimp only [canonPack1Children, filterSubList]
  have hfm : (allBoolZModVecs (P.m + 2)).flatMap (fun U =>
      (allBoolZModVecs P.m).map fun s => (p.1.1, P.laneEquiv.symm (U, s, p.1.2, p.2))) =
      (List.finRange (2 ^ (2 * m + 2))).map (fun t =>
        (p.1.1, P.laneEquiv.symm (natToVec (m + 2) (t.val >>> m),
          natToVec m (t.val &&& (2 ^ m - 1)), p.1.2, p.2))) :=
    packPre_allBool_flatMap m (fun U s => (p.1.1, P.laneEquiv.symm (U, s, p.1.2, p.2)))
  rw [hfm, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  dsimp only [Function.comp_def]
  obtain ⟨hu, hs, hv_lt⟩ := packPre_posBase_add_lt hL hix_lt hj_lt hg_lt t.isLt
  let U := natToVec (m + 2) (t.val >>> m)
  let s := natToVec m (t.val &&& (2 ^ m - 1))
  let pos : cf.G.Pos := (p.1.1, P.laneEquiv.symm (U, s, p.1.2, p.2))
  have hlane_val : (finVecEquiv cf.G.L pos.2).val =
      (t.val >>> m) + (t.val &&& (2 ^ m - 1)) * 2 ^ (m + 2) +
        j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m := by
    have h0 := packPre_laneEquiv_symm_val P hu hs hj_lt hg_lt
    change (finVecEquiv cf.G.L (P.laneEquiv.symm
      (U, s, canonTagEquiv P.m ⟨j, hj_lt⟩, natToVec P.L' g))).val = _ at h0
    rw [hp_j, hp_g] at h0; exact h0
  have hpos_idx : ((canonPosEquiv cf).symm pos).val = packPre_candV m base t.val := by
    have h0 := canonPosEquiv_symm cf (cf.eX.symm p.1.1) (finVecEquiv cf.G.L pos.2)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h0
    change ((canonPosEquiv cf).symm pos).val = _ at h0
    rw [h0, hlane_val]
    have hix' : (cf.eX.symm p.1.1).val = ix := hix_eq
    rw [hix']; dsimp only [packPre_candV, base]; omega
  have hpos_eq : canonPosEquiv cf ⟨packPre_candV m base t.val, hv_lt⟩ = pos := by
    apply (canonPosEquiv cf).symm.injective
    rw [Equiv.symm_apply_apply]; exact Fin.ext hpos_idx.symm
  have hpi_t : piFn (packPre_candV m base t.val) < packPreNumNP m cf.nX L'' ↔ P.thick pos := by
    have h0 := hpi ⟨packPre_candV m base t.val, hv_lt⟩
    dsimp only at h0
    rw [hpos_eq] at h0
    rw [h0]
    exact packPre_cV1_phase1Map_lt_iff P cf.eX pos
  have hhost : P.thickHost pos = p := by
    dsimp only [LanePackSetup.thickHost, pos]
    rw [P.laneEquiv.apply_symm_apply]
  have hmap_iff : P.phase1Map pos = Sum.inl p ↔ P.thick pos := by
    unfold LanePackSetup.phase1Map
    by_cases hth : P.thick pos
    · rw [if_pos hth, hhost]; exact ⟨fun _ => hth, fun _ => rfl⟩
    · rw [if_neg hth]; exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h hth⟩
  by_cases hth : P.thick pos
  · rw [if_pos (hpi_t.mpr hth), dif_pos (hmap_iff.mpr hth)]
    exact congrArg some hpos_idx.symm
  · rw [if_neg (fun h => hth (hpi_t.mp h)), dif_neg (fun h => hth (hmap_iff.mp h))]
    rfl

private lemma ppr_st1_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (m : ℕ) {nX L L'' colP hp0 : ℕ} {wm : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hL : L = lanePackBits m + L'') (h2L : 2 ^ L < 2 ^ w)
    (hcol300 : 300 ≤ colP) (hColHi : colP + nX ≤ hp0)
    (hEnd : hp0 + packPreSt1HeapSz m nX L'' < 2 ^ w)
    (hNX : wm dvCurNX = nX) (hLm : wm dvCurL = L)
    (hCol : wm dvColArrPtr = colP) (hHp : wm dvHeap = hp0) :
    let nNP := packPreNumNP m nX L''
    let nV0 := packPreNumV0 m nX L''
    let nMN := packPreNumP m nX L'' * 2
    let nV1 := packPreNumV1 m nX L''
    let K := 2 ^ (2 * m + 2)
    let chHdr := hp0 + nV0
    let pool0 := chHdr + 2 * nV1
    let pool1 := pool0 + nV0
    let hpEnd := pool1 + nV0
    packPre_Runs w R A u Dc (hBuildPackSt1Params m) wm (packPreSt1Cost m nX L'' w)
      (fun wm' =>
        wm' dvHeap = hpEnd ∧ wm' dvP2 = nV1 ∧ wm' dvWorkA = hp0 ∧ wm' dvWorkB = chHdr ∧
        (∀ v, v < nV0 →
          let ix := v >>> L
          let lane := v &&& (2 ^ L - 1)
          let par := packPre_parity (m + 2) (wm (colP + ix) &&& lane)
          if par = 0 then
            wm' (hp0 + v) = nNP + v ∧ wm' (pool1 + v) = v ∧
            wm' (chHdr + 2 * (nNP + v)) = pool1 + v ∧ wm' (chHdr + 2 * (nNP + v) + 1) = 1
          else
            let j := (lane >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)
            let g := lane >>> lanePackBits m
            wm' (hp0 + v) = (ix * lanePackJ (2 ^ m) + j) * 2 ^ L'' + g ∧
            wm' (chHdr + 2 * (nNP + v)) = 0 ∧ wm' (chHdr + 2 * (nNP + v) + 1) = 0) ∧
        (∀ q, q < nNP →
          let g := q &&& (2 ^ L'' - 1)
          let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
          let ix := (q >>> L'') >>> packPreLogJ m
          let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
          let out := (List.finRange K).filterMap fun t =>
            let v := packPre_candV m base t.val
            if wm' (hp0 + v) < nNP then some v else none
          wm' (chHdr + 2 * q) = pool0 + q * K ∧
          wm' (chHdr + 2 * q + 1) = out.length ∧
          ∀ i : Fin out.length, wm' (pool0 + q * K + i.val) = out[i.val]'i.isLt) ∧
        (∀ t, t < nMN →
          wm' (chHdr + 2 * (nNP + nV0 + t)) = 0 ∧ wm' (chHdr + 2 * (nNP + nV0 + t) + 1) = 0) ∧
        packPre_Fr packPreSt1Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm wm') := by
  intro nNP nV0 nMN nV1 K chHdr pool0 pool1 hpEnd
  have h_v1 : nV1 = nNP + (nV0 + nMN) := rfl
  have h_ch : chHdr = hp0 + nV0 := rfl
  have h_p0 : pool0 = chHdr + 2 * nV1 := rfl
  have h_p1 : pool1 = pool0 + nV0 := rfl
  have h_end : hpEnd = pool1 + nV0 := rfl
  have hEnd' : hp0 + 3 * nV0 + 2 * nV1 < 2 ^ w := by
    dsimp only [packPreSt1HeapSz] at hEnd; omega
  clear hEnd
  have hhp300 : 300 ≤ hp0 := le_trans hcol300 (le_trans (Nat.le_add_right _ _) hColHi)
  have hV0_L : nX * 2 ^ L = nV0 := by dsimp only [nV0, packPreNumV0]; rw [hL]
  have hV1_w : nV1 < 2 ^ w := by omega
  have h_pi_ch : hp0 + nV0 ≤ chHdr := le_of_eq h_ch.symm
  have h_ch_np_p0 : chHdr + 2 * nNP ≤ pool0 := by omega
  have h_ch_p1 : chHdr + 2 * (nNP + nV0) ≤ pool1 := by omega
  have h_ch_mn_p0 : chHdr + 2 * (nNP + nV0 + nMN) ≤ pool0 := by omega
  have h_p0_w : pool0 + nV0 < 2 ^ w := by omega
  have h_p1_w : pool1 + nV0 < 2 ^ w := by omega
  have h_ch_mn_w : chHdr + 2 * (nNP + nV0 + nMN) < 2 ^ w := by omega
  have h_ch300 : 300 ≤ chHdr := by omega
  dsimp only [hBuildPackSt1Params, mSeqList]
  refine packPre_runs_le ?_ (ppr_st1_cost_le m nX L'' w)
  refine packPre_runs_seq hw hwm (ppr_st1_preA hw hwm hL h2L hV1_w hNX hLm)
    fun w1 hw1 ⟨rG, rE, rH, rA0, rA1, rA2, rA3, rP2, fr1⟩ => ?_
  change w1 dvWorkE = nNP at rE; change w1 dvAux1 = nV0 at rA1
  change w1 dvAux2 = nMN at rA2; change w1 dvAux3 = nNP + nV0 at rA3
  change w1 dvP2 = nV1 at rP2
  refine packPre_runs_seq hw hw1
    (ppr_st1_preB hw hw1 hEnd' (packPre_fr_getR0 fr1 rfl hHp) rA1 rP2)
    fun w2 hw2 ⟨rWA, rWB, rP0, rP1, rHp, fr2⟩ => ?_
  change w2 dvWorkB = chHdr at rWB; change w2 dvP0 = pool0 at rP0
  change w2 dvP1 = pool1 at rP1; change w2 dvHeap = hpEnd at rHp
  have fr12 : packPre_Fr (ppr_st1PreAClobs ++ ppr_st1PreBClobs) (fun _ => False) wm w2 :=
    packPre_fr_transB (packPre_fr_monoB fr1 rfl (fun _ h => h)) fr2 rfl (fun _ h => h)
  refine packPre_runs_seq hw hw2
    (ppr_st1_pass1 hw m hw2 hL h2L hcol300 hColHi h_pi_ch h_ch_p1 h_p1_w
      (packPre_fr_getR0 fr12 rfl hLm) (packPre_fr_getR0 fr12 rfl hCol)
      (packPre_fr_getR0 fr2 rfl rG) (packPre_fr_getR0 fr2 rfl rE)
      (packPre_fr_getR0 fr2 rfl rA0) (packPre_fr_getR0 fr2 rfl rA1) rWA rWB rP1)
    fun w3 hw3 ⟨hp1, fr3⟩ => ?_
  change packPre_Fr ppr_st1P1Clobs (fun x => (hp0 ≤ x ∧ x < hp0 + nV0) ∨
      (chHdr + 2 * nNP ≤ x ∧ x < chHdr + 2 * (nNP + nV0)) ∨
      (pool1 ≤ x ∧ x < pool1 + nV0)) w2 w3 at fr3
  have hm3 : ∀ x, (hp0 ≤ x ∧ x < hp0 + nV0) ∨
      (chHdr + 2 * nNP ≤ x ∧ x < chHdr + 2 * (nNP + nV0)) ∨
      (pool1 ≤ x ∧ x < pool1 + nV0) → 300 ≤ x := by
    rintro x (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans hhp300 h
    · exact le_trans h_ch300 (le_trans (Nat.le_add_right _ _) h)
    · exact le_trans h_ch300 (le_trans (Nat.le_add_right _ _) (le_trans h_ch_p1 h))
  refine packPre_runs_seq hw hw3
    (ppr_st1_pass2 hw m hw3 hL h2L hhp300 h_pi_ch h_ch_np_p0 h_p0_w
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr12 rfl hLm))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rG))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rH))
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rE))
      (packPre_fr_getR fr3 hm3 rfl rWA) (packPre_fr_getR fr3 hm3 rfl rWB)
      (packPre_fr_getR fr3 hm3 rfl rP0))
    fun w4 hw4 ⟨hp2, fr4⟩ => ?_
  change packPre_Fr ppr_st1P2Clobs (fun x => (chHdr ≤ x ∧ x < chHdr + 2 * nNP) ∨
      (pool0 ≤ x ∧ x < pool0 + nV0)) w3 w4 at fr4
  have hm4 : ∀ x, (chHdr ≤ x ∧ x < chHdr + 2 * nNP) ∨
      (pool0 ≤ x ∧ x < pool0 + nV0) → 300 ≤ x := by
    rintro x (⟨h, _⟩ | ⟨h, _⟩)
    · exact le_trans h_ch300 h
    · exact le_trans h_ch300 (le_trans (Nat.le_add_right _ _) (le_trans h_ch_np_p0 h))
  refine packPre_runs_post
    (ppr_st1_pass3 hw hw4 h_ch300 h_ch_mn_w
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl rWB))
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rA3)))
      (packPre_fr_getR fr4 hm4 rfl (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rA2))))
    fun w5 ⟨hp3, fr5⟩ => ?_
  have hm5 : ∀ x, chHdr + 2 * (nNP + nV0) ≤ x ∧ x < chHdr + 2 * (nNP + nV0 + nMN) → 300 ≤ x :=
    fun _ h => le_trans h_ch300 (le_trans (Nat.le_add_right _ _) h.1)
  have h54_ok : ∀ x, 300 ≤ x →
      (x < chHdr + 2 * (nNP + nV0) ∨ pool0 ≤ x) → w5 x = w4 x :=
    fun x hx hd' => packPre_fr_getH fr5 rfl hx (fun h => hd'.elim
      (fun hl => Nat.not_le_of_lt hl h.1)
      (fun hg => Nat.not_lt_of_ge (le_trans h_ch_mn_p0 hg) h.2))
  have h43_ok : ∀ x, 300 ≤ x →
      (x < chHdr ∨ (chHdr + 2 * nNP ≤ x ∧ x < pool0) ∨ pool1 ≤ x) → w4 x = w3 x :=
    fun x hx hd' => packPre_fr_getH fr4 rfl hx (fun h => by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hd' with h1 | ⟨h1, h2⟩ | h1
      · exact Nat.not_le_of_lt h1 ha
      · exact Nat.not_lt_of_ge h1 hb
      · exact Nat.not_lt_of_ge (le_trans h_ch_np_p0 (le_trans (Nat.le_add_right _ _) h1)) hb
      · exact Nat.not_le_of_lt (lt_of_lt_of_le h1 (le_trans (Nat.le_add_right _ _) h_ch_np_p0)) ha
      · exact Nat.not_le_of_lt h2 ha
      · exact Nat.not_lt_of_ge h1 (hb.trans_eq h_p1.symm))
  have hpi53 : ∀ v, v < nV0 → w5 (hp0 + v) = w3 (hp0 + v) := fun v hv => by
    have hlt : hp0 + v < chHdr := (Nat.add_lt_add_left hv hp0).trans_eq h_ch.symm
    have h3 : 300 ≤ hp0 + v := le_trans hhp300 (Nat.le_add_right _ _)
    exact (h54_ok _ h3 (Or.inl (lt_of_lt_of_le hlt (Nat.le_add_right _ _)))).trans
      (h43_ok _ h3 (Or.inl hlt))
  have fr_all : packPre_Fr packPreSt1Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm w5 := by
    have t2 : packPre_Fr packPreSt1Clobs (fun x => hp0 ≤ x ∧ x < hpEnd) wm w2 :=
      packPre_fr_monoB fr12 rfl (fun _ h => h.elim)
    have hp0_ch : hp0 ≤ chHdr := Nat.le_add_right _ _
    have hp0_p0 : hp0 ≤ pool0 := le_trans hp0_ch (Nat.le_add_right _ _)
    have hp0_p1 : hp0 ≤ pool1 := le_trans hp0_p0 (Nat.le_add_right _ _)
    have hp0_end : pool0 ≤ hpEnd := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have t3 := packPre_fr_transB t2 fr3 rfl (fun _ h => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a, lt_of_lt_of_le b (le_trans h_pi_ch (le_trans (Nat.le_add_right _ _) hp0_end))⟩
      · exact ⟨le_trans hp0_ch (le_trans (Nat.le_add_right _ _) a),
          lt_of_lt_of_le b (le_trans h_ch_p1 (Nat.le_add_right _ _))⟩
      · exact ⟨le_trans hp0_p1 a, b⟩)
    have t4 := packPre_fr_transB t3 fr4 rfl (fun _ h => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨le_trans hp0_ch a, lt_of_lt_of_le b (le_trans h_ch_np_p0 hp0_end)⟩
      · exact ⟨le_trans hp0_p0 a, lt_of_lt_of_le b (Nat.le_add_right _ _)⟩)
    exact packPre_fr_transB t4 fr5 rfl (fun _ ⟨a, b⟩ =>
      ⟨le_trans hp0_ch (le_trans (Nat.le_add_right _ _) a),
        lt_of_lt_of_le b (le_trans h_ch_mn_p0 hp0_end)⟩)
  refine ⟨packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR fr4 hm4 rfl
      (packPre_fr_getR fr3 hm3 rfl rHp)),
    packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR fr4 hm4 rfl
      (packPre_fr_getR fr3 hm3 rfl (packPre_fr_getR0 fr2 rfl rP2))),
    packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR fr4 hm4 rfl
      (packPre_fr_getR fr3 hm3 rfl rWA)),
    packPre_fr_getR fr5 hm5 rfl (packPre_fr_getR fr4 hm4 rfl
      (packPre_fr_getR fr3 hm3 rfl rWB)),
    fun v hv => ?_, fun q hq => ?_, hp3, fr_all⟩
  · have h1 := hp1 v hv
    have hcol2 : w2 (colP + (v >>> L)) = wm (colP + (v >>> L)) :=
      packPre_fr_getH fr12 rfl (le_trans hcol300 (Nat.le_add_right _ _)) id
    have hp1_3 : 300 ≤ pool1 + v :=
      le_trans h_ch300 (le_trans (Nat.le_add_right _ _) (le_trans h_ch_p1 (Nat.le_add_right _ _)))
    have hp1_53 : w5 (pool1 + v) = w3 (pool1 + v) :=
      (h54_ok _ hp1_3 (Or.inr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).trans
        (h43_ok _ hp1_3 (Or.inr (Or.inr (Nat.le_add_right _ _))))
    have hc53 : ∀ d < 2, w5 (chHdr + 2 * (nNP + v) + d) = w3 (chHdr + 2 * (nNP + v) + d) := by
      intro d hd'
      have h3 : 300 ≤ chHdr + 2 * (nNP + v) + d :=
        le_trans h_ch300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hlo : chHdr + 2 * nNP ≤ chHdr + 2 * (nNP + v) + d :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) _)
          (Nat.le_add_right _ _)
      have hhi : chHdr + 2 * (nNP + v) + d < chHdr + 2 * (nNP + nV0) :=
        packPre_idx_lt (Nat.add_lt_add_left hv nNP) hd' le_rfl
      have hhi' : chHdr + 2 * (nNP + v) + d < pool0 :=
        lt_of_lt_of_le hhi (le_trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) _) h_ch_mn_p0)
      exact (h54_ok _ h3 (Or.inl hhi)).trans (h43_ok _ h3 (Or.inr (Or.inl ⟨hlo, hhi'⟩)))
    dsimp only at h1 ⊢
    rw [hcol2] at h1
    rw [hpi53 v hv, hp1_53,
      show w5 (chHdr + 2 * (nNP + v)) = w3 (chHdr + 2 * (nNP + v)) from hc53 0 (by decide),
      hc53 1 (by decide)]
    exact h1
  · obtain ⟨u0, u1, ui⟩ := hp2 q hq
    let g := q &&& (2 ^ L'' - 1)
    let j := (q >>> L'') &&& (lanePackJ (2 ^ m) - 1)
    let ix := (q >>> L'') >>> packPreLogJ m
    let base := ix * 2 ^ L + j * 2 ^ (2 * m + 2) + g * 2 ^ lanePackBits m
    have hg : g < 2 ^ L'' := by
      dsimp only [g]; rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos L'')
    have hj : j < lanePackJ (2 ^ m) := by
      dsimp only [j]; rw [packPre_and_J_eq_mod]
      exact Nat.mod_lt _ (lt_trans (by decide : 0 < 12) (packColor_twelve_lt_lanePackJ m))
    have hnb : q >>> L'' < nX * lanePackJ (2 ^ m) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
    have hix : ix < nX := by
      dsimp only [ix]; rw [Nat.shiftRight_eq_div_pow, packPre_two_pow_logJ]
      exact Nat.div_lt_of_lt_mul (hnb.trans_eq (Nat.mul_comm _ _))
    have hout_eq : ((List.finRange K).filterMap fun t =>
        if w3 (hp0 + packPre_candV m base t.val) < nNP then
          some (packPre_candV m base t.val) else none) =
        ((List.finRange K).filterMap fun t =>
          if w5 (hp0 + packPre_candV m base t.val) < nNP then
            some (packPre_candV m base t.val) else none) := by
      refine List.filterMap_congr fun t _ => ?_
      have hv_lt : packPre_candV m base t.val < nV0 :=
        (packPre_posBase_add_lt hL hix hj hg t.isLt).2.2.trans_eq hV0_L
      rw [hpi53 _ hv_lt]
    have hq_lt : ∀ d < 2, chHdr + 2 * q + d < chHdr + 2 * (nNP + nV0) := fun d hd' =>
      packPre_idx_lt (lt_of_lt_of_le hq (Nat.le_add_right _ _)) hd' le_rfl
    refine ⟨(h54_ok _ (le_trans h_ch300 (Nat.le_add_right _ _))
        (Or.inl (hq_lt 0 (by decide)))).trans u0,
      (h54_ok _ (le_trans h_ch300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (Or.inl (hq_lt 1 (by decide)))).trans (u1.trans (congrArg List.length hout_eq)),
      fun i => ?_⟩
    have hp0_3 : 300 ≤ pool0 + q * K + i.val :=
      le_trans h_ch300 (le_trans (Nat.le_add_right _ _)
        (le_trans h_ch_np_p0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    have h54 : w5 (pool0 + q * K + i.val) = w4 (pool0 + q * K + i.val) :=
      h54_ok _ hp0_3 (Or.inr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have htr : ∀ (L1 L2 : List ℕ) (h12 : L1 = L2)
        (hel : ∀ i' : Fin L1.length, w4 (pool0 + q * K + i'.val) = L1[i'.val]'i'.isLt)
        (i2 : Fin L2.length), w4 (pool0 + q * K + i2.val) = L2[i2.val]'i2.isLt := by
      rintro _ _ rfl hel i2; exact hel i2
    exact h54.trans (htr _ _ hout_eq ui i)

/-- Correctness, cost, heap, and frame theorem for `hBuildPackSt1Params`. -/
lemma evalMemStmt_hBuildPackSt1Params {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'')
    {colP phiP hpLo hp0 : ℕ} {wm om : ℕ → ℕ}
    (h2L_w : 2 ^ cf.G.L < 2 ^ w)
    (h300 : 300 ≤ hpLo) (hHp0 : hpLo ≤ hp0)
    (hColLo : hpLo ≤ colP) (hColHi : colP + cf.nX ≤ hp0)
    (hPC : PackColorMem wm colP phiP cf hd hL)
    (hEnd : hp0 + packPreSt1HeapSz m cf.nX L'' < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hLm : wm dvCurL = cf.G.L)
    (hCol : wm dvColArrPtr = colP) (hHp : wm dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w) {rem : ℕ}
    (hrem : packPreSt1Cost m cf.nX L'' w ≤ rem) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let cV0 := canonPosEquiv cf
    let cV1 := packPhase1PosEquiv P cf.eX
    let numV0 := cf.nX * 2 ^ cf.G.L
    let numV1 := cf.nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (cf.nX * 2 ^ cf.G.L +
        cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)
    let piPtr := hp0
    let chHdrPtr := hp0 + numV0
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackSt1Params m) wm om rem = some (wm', om, rem') ∧
      rem - packPreSt1Cost m cf.nX L'' w ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packPreSt1HeapSz m cf.nX L'' ∧
      wm' dvHeap = hp0 + packPreSt1HeapSz m cf.nX L'' ∧
      wm' dvP2 = numV1 ∧ wm' dvWorkA = piPtr ∧ wm' dvWorkB = chHdrPtr ∧
      300 ≤ piPtr ∧ piPtr + numV0 ≤ wm' dvHeap ∧
      300 ≤ chHdrPtr ∧ chHdrPtr + 2 * numV1 ≤ wm' dvHeap ∧
      (∀ vIdx : Fin numV0, wm' (piPtr + vIdx.val) = (cV1.symm (P.phase1Map (cV0 vIdx))).val) ∧
      (∀ wIdx : Fin numV1,
        let ch := canonPack1Children P (cV1 wIdx)
        let chP := wm' (chHdrPtr + 2 * wIdx.val)
        wm' (chHdrPtr + 2 * wIdx.val + 1) = ch.length ∧
        (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
        ∀ i : Fin ch.length, wm' (chP + i.val) = (cV0.symm (ch[i.val]'i.isLt).1).val) ∧
      (∀ x, 32 ≤ x → x ∉ packPreSt1Clobs → (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro P cV0 cV1 numV0 numV1 piPtr chHdrPtr
  let nNP := packPreNumNP m cf.nX L''
  let nV0 := packPreNumV0 m cf.nX L''
  let nMN := packPreNumP m cf.nX L'' * 2
  let nV1 := packPreNumV1 m cf.nX L''
  let K := 2 ^ (2 * m + 2)
  have hV0_eq : numV0 = nV0 := by dsimp only [numV0, nV0, packPreNumV0]; rw [hL]
  have hV1_eq : numV1 = nV1 := by
    dsimp only [numV1, nV1, packPreNumV1, packPreNumNP, packPreNumV0, packPreNumP, packPreNumB,
      P, canonPackSetup_m, canonPackSetup_L']
    rw [hd, hL]
  have hV1_sum : nV1 = nNP + (nV0 + nMN) := rfl
  let chHdr := hp0 + nV0
  let pool0 := chHdr + 2 * nV1
  let pool1 := pool0 + nV0
  let hpEnd := pool1 + nV0
  have hEnd_eq : hpEnd = hp0 + packPreSt1HeapSz m cf.nX L'' := by
    dsimp only [hpEnd, pool1, pool0, chHdr, packPreSt1HeapSz, nV0, nV1]; omega
  have hhp300 : 300 ≤ hp0 := le_trans h300 hHp0
  have hcol300 : 300 ≤ colP := le_trans h300 hColLo
  obtain ⟨wm', rem', hev, hrem', hwm', hhp', hp2', hwa', hwb', hp1, hp2, hp3, hfr⟩ :=
    ppr_st1_run hw m hwm hL h2L_w hcol300 hColHi hEnd hNX hLm hCol hHp om rem hrem
  have hch_eq : chHdrPtr = chHdr := by dsimp only [chHdrPtr, chHdr]; rw [hV0_eq]
  have hhp_eq : wm' dvHeap = hp0 + packPreSt1HeapSz m cf.nX L'' := hhp'.trans hEnd_eq
  have hpos_thick : ∀ vIdx : Fin numV0,
      let ix : Fin cf.nX := ⟨vIdx.val >>> cf.G.L, by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (vIdx.isLt.trans_eq (Nat.mul_comm _ _))⟩
      let ig : Fin (2 ^ cf.G.L) := ⟨vIdx.val &&& (2 ^ cf.G.L - 1), by
        rw [packPre_and_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      cV0 vIdx = (cf.eX ix, (finVecEquiv cf.G.L).symm ig) ∧
      (packPre_parity (m + 2) (wm (colP + ix.val) &&& ig.val) = 0 ↔ ¬ P.thick (cV0 vIdx)) := by
    intro vIdx ix ig
    have hv_eq : vIdx.val = ix.val * 2 ^ cf.G.L + ig.val := by
      dsimp only [ix, ig]; rw [Nat.shiftRight_eq_div_pow, packPre_and_mask_eq_mod]
      exact (Nat.div_add_mod' vIdx.val (2 ^ cf.G.L)).symm
    have hc : cV0 vIdx = (cf.eX ix, (finVecEquiv cf.G.L).symm ig) := by
      have h0 := canonPosEquiv_apply cf ix ig
      have hf : vIdx = ⟨ix.val * 2 ^ cf.G.L + ig.val, by rw [← hv_eq]; exact vIdx.isLt⟩ :=
        Fin.ext hv_eq
      rw [hf]; exact h0
    refine ⟨hc, ?_⟩
    rw [hc, pack_thick_iff, packColorMem_col_eq hPC ix]
    have hU : (P.laneEquiv ((finVecEquiv cf.G.L).symm ig)).1 = natToVec (m + 2) ig.val := by
      change (P.laneEquiv (natToVec cf.G.L ig.val)).1 = _
      rw [packPre_laneEquiv_natToVec]; rfl
    rw [hU]
    have hdot : LanePackSetup.dot (natToVec (m + 2) (wm (colP + ix.val)))
        (natToVec (m + 2) ig.val) = 1 ↔
        packPre_parity (m + 2) (wm (colP + ix.val) &&& ig.val) = 1 :=
      packPre_dot_one_iff_parity (m + 2) (wm (colP + ix.val)) ig.val
    change packPre_parity (m + 2) (wm (colP + ix.val) &&& ig.val) = 0 ↔
      ¬ LanePackSetup.dot (natToVec (m + 2) (wm (colP + ix.val))) (natToVec (m + 2) ig.val) = 1
    rw [hdot]
    have hlt2 := packPre_parity_lt_two (m + 2) (wm (colP + ix.val) &&& ig.val)
    omega
  have hPi_ok : ∀ vIdx : Fin numV0,
      wm' (hp0 + vIdx.val) = (cV1.symm (P.phase1Map (cV0 vIdx))).val := by
    intro vIdx
    obtain ⟨hc, hth_iff⟩ := hpos_thick vIdx
    have h1 := hp1 vIdx.val (vIdx.isLt.trans_eq hV0_eq)
    dsimp only at h1 hth_iff
    rw [pack_phase1Map_idx]
    by_cases hpz : packPre_parity (m + 2)
        (wm (colP + (vIdx.val >>> cf.G.L)) &&& (vIdx.val &&& (2 ^ cf.G.L - 1))) = 0
    · rw [if_pos hpz] at h1
      rw [if_neg (hth_iff.mp hpz), h1.1, hc]
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      change nNP + vIdx.val = nNP + ((vIdx.val >>> cf.G.L) * 2 ^ cf.G.L +
        (vIdx.val &&& (2 ^ cf.G.L - 1)))
      rw [Nat.shiftRight_eq_div_pow, packPre_and_mask_eq_mod, Nat.div_add_mod']
    · rw [if_neg hpz] at h1
      have hth : P.thick (cV0 vIdx) := Classical.byContradiction fun h => hpz (hth_iff.mpr h)
      rw [if_pos hth, h1.1, hc]
      dsimp only [LanePackSetup.thickHost]
      rw [packPre_packNewPos_symm_val, Equiv.symm_apply_apply,
        packPre_laneEquiv_j_val, packPre_laneEquiv_g_val, Equiv.apply_symm_apply]
      rfl
  refine ⟨wm', rem', hev, hrem', hwm', by omega, le_of_eq hhp_eq, hhp_eq, hp2'.trans hV1_eq.symm,
    hwa', hwb'.trans hch_eq.symm, hhp300,
    by dsimp only [piPtr]; rw [hhp']; omega,
    by dsimp only [chHdrPtr]; omega,
    by dsimp only [chHdrPtr]; rw [hhp']; omega,
    hPi_ok, fun wIdx => ?_,
    fun x hx hn hrg => hfr x hx hn (by rw [hhp'] at hrg; omega)⟩
  rw [hch_eq]
  by_cases h1 : wIdx.val < nNP
  · let q : Fin nNP := ⟨wIdx.val, h1⟩
    let p := packNewPosEquiv P cf.eX q
    have hw_eq : cV1 wIdx = Sum.inl p :=
      padZeroArcEquiv_apply_lt (packNewPosEquiv P cf.eX) _ q
    obtain ⟨u0, u1, ui⟩ := hp2 wIdx.val h1
    have hch_l := ppr_st1_children_inl_eq cf hd hL q (fun v => wm' (hp0 + v)) hPi_ok
    dsimp only at hch_l u1 ui
    have hlen : (canonPack1Children P (cV1 wIdx)).length =
        ((canonPack1Children P (Sum.inl p)).map fun z => (cV0.symm z.1).val).length := by
      rw [hw_eq, List.length_map]
    have hqK : wIdx.val * K + K ≤ nV0 := by
      rw [show nV0 = nNP * K from packPre_numV0_eq m cf.nX L'']
      calc wIdx.val * K + K = (wIdx.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ nNP * K := Nat.mul_le_mul_right K h1
    have hlen_le : (canonPack1Children P (cV1 wIdx)).length ≤ K := by
      have := canonPack1Children_length_le P (cV1 wIdx)
      rwa [packPre_bigK_eq_pow] at this
    refine ⟨u1.trans ((congrArg List.length hch_l).trans hlen.symm), fun _ => ?_, fun i => ?_⟩
    · rw [u0, hhp']
      refine ⟨by omega, ?_⟩
      change pool0 + wIdx.val * K + (canonPack1Children P (cV1 wIdx)).length ≤ pool0 + nV0 + nV0
      rw [Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left
        (le_trans (Nat.add_le_add_left hlen_le _) hqK) pool0) (Nat.le_add_right _ _)
    · rw [u0]
      have htr : ∀ (L1 : List ℕ)
          (hL1 : L1 = (canonPack1Children P (Sum.inl p)).map fun z => (cV0.symm z.1).val)
          (hel : ∀ j' : Fin L1.length, wm' (pool0 + wIdx.val * K + j'.val) = L1[j'.val]'j'.isLt)
          (k : ℕ) (hk : k < (canonPack1Children P (Sum.inl p)).length),
          wm' (pool0 + wIdx.val * K + k) =
            (cV0.symm ((canonPack1Children P (Sum.inl p))[k]'hk).1).val := by
        rintro _ rfl hel k hk
        have := hel ⟨k, by simpa using hk⟩
        simpa using this
      have htr2 : ∀ (x : P.Phase1Pos) (hx : x = Sum.inl p)
          (k : ℕ) (hk : k < (canonPack1Children P x).length),
          wm' (pool0 + wIdx.val * K + k) =
            (cV0.symm ((canonPack1Children P x)[k]'hk).1).val := by
        rintro _ rfl k hk; exact htr _ hch_l ui k hk
      exact htr2 (cV1 wIdx) hw_eq i.val i.isLt
  · by_cases h2 : wIdx.val < nNP + nV0
    · have hv : wIdx.val - nNP < nV0 := by omega
      let vIdx : Fin numV0 := ⟨wIdx.val - nNP, hV0_eq.symm ▸ hv⟩
      have hw_eq : cV1 wIdx = Sum.inr (Sum.inl (cV0 vIdx)) := by
        apply cV1.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        rw [packPhase1PosEquiv_symm_inr_inl]
        obtain ⟨hc, _⟩ := hpos_thick vIdx
        rw [hc]; simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        change wIdx.val = nNP + ((vIdx.val >>> cf.G.L) * 2 ^ cf.G.L +
          (vIdx.val &&& (2 ^ cf.G.L - 1)))
        rw [Nat.shiftRight_eq_div_pow, packPre_and_mask_eq_mod, Nat.div_add_mod']
        dsimp only [vIdx]; omega
      obtain ⟨_, hth_iff⟩ := hpos_thick vIdx
      have hr := hp1 vIdx.val hv
      have hwv : wIdx.val = nNP + vIdx.val := by dsimp only [vIdx]; omega
      dsimp only at hr hth_iff
      by_cases hpz : packPre_parity (m + 2)
          (wm (colP + (vIdx.val >>> cf.G.L)) &&& (vIdx.val &&& (2 ^ cf.G.L - 1))) = 0
      · rw [if_pos hpz] at hr
        have hnt : ¬ P.thick (cV0 vIdx) := hth_iff.mp hpz
        have htr : ∀ (x : P.Phase1Pos) (hx : x = Sum.inr (Sum.inl (cV0 vIdx))),
            let ch := canonPack1Children P x
            let chP := wm' (chHdr + 2 * wIdx.val)
            wm' (chHdr + 2 * wIdx.val + 1) = ch.length ∧
            (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
            ∀ i : Fin ch.length, wm' (chP + i.val) = (cV0.symm (ch[i.val]'i.isLt).1).val := by
          rintro _ rfl
          dsimp only
          rw [pack_children1_inr_inl_thin P (cV0 vIdx) hnt]
          refine ⟨by rw [hwv]; exact hr.2.2.2, fun _ => ?_, fun i => ?_⟩
          · rw [hwv, hr.2.2.1, hhp', List.length_singleton]
            dsimp only [vIdx]; exact ⟨by omega, by omega⟩
          · have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
            simp only [hi0, Nat.add_zero, List.getElem_cons_zero, Equiv.symm_apply_apply]
            rw [hwv, hr.2.2.1, hr.2.1]
        exact htr (cV1 wIdx) hw_eq
      · rw [if_neg hpz] at hr
        have hth : P.thick (cV0 vIdx) := Classical.byContradiction fun h => hpz (hth_iff.mpr h)
        have htr : ∀ (x : P.Phase1Pos) (hx : x = Sum.inr (Sum.inl (cV0 vIdx))),
            let ch := canonPack1Children P x
            let chP := wm' (chHdr + 2 * wIdx.val)
            wm' (chHdr + 2 * wIdx.val + 1) = ch.length ∧
            (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
            ∀ i : Fin ch.length, wm' (chP + i.val) = (cV0.symm (ch[i.val]'i.isLt).1).val := by
          rintro _ rfl
          dsimp only
          rw [pack_children1_inr_inl_thick P (cV0 vIdx) hth]
          exact ⟨by rw [hwv]; exact hr.2.2, fun h => absurd h (Nat.lt_irrefl 0),
            fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
        exact htr (cV1 wIdx) hw_eq
    · have ht : wIdx.val - (nNP + nV0) < nMN := by have := wIdx.isLt; omega
      have hMN_eq : cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' *
          lanePackQ (2 ^ P.m) * 2 = nMN := by
        dsimp only [nMN, packPreNumP, packPreNumB, P, canonPackSetup_m, canonPackSetup_L']
        rw [hd]
      let eMN := pureFinProdEquiv (by decide : 0 < 2) (packPieceEquiv P cf.eX)
        (Equiv.refl (Fin 2))
      let z := eMN ⟨wIdx.val - (nNP + nV0), hMN_eq.symm ▸ ht⟩
      have hw_eq : cV1 wIdx = Sum.inr (Sum.inr z) := by
        apply cV1.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        rw [packPhase1PosEquiv_symm_inr_inr]
        have hzs : (eMN.symm z).val = wIdx.val - (nNP + nV0) :=
          congrArg Fin.val (eMN.symm_apply_apply _)
        change wIdx.val = nNP + (numV0 + (eMN.symm z).val)
        rw [hzs, hV0_eq]; omega
      obtain ⟨_, u1⟩ := hp3 (wIdx.val - (nNP + nV0)) ht
      have hwv : wIdx.val = nNP + nV0 + (wIdx.val - (nNP + nV0)) := by omega
      have htr : ∀ (x : P.Phase1Pos) (hx : x = Sum.inr (Sum.inr z)),
          let ch := canonPack1Children P x
          let chP := wm' (chHdr + 2 * wIdx.val)
          wm' (chHdr + 2 * wIdx.val + 1) = ch.length ∧
          (0 < ch.length → 300 ≤ chP ∧ chP + ch.length ≤ wm' dvHeap) ∧
          ∀ i : Fin ch.length, wm' (chP + i.val) = (cV0.symm (ch[i.val]'i.isLt).1).val := by
        rintro _ rfl
        dsimp only [canonPack1Children]
        exact ⟨by rw [hwv]; exact u1, fun h => absurd h (Nat.lt_irrefl 0),
          fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
      exact htr (cV1 wIdx) hw_eq

end MemStmtDiag

end Superlinear.CompressionBridge
