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

public import Superlinear.CompressionBridge.CompressionDiagCanonEquiv
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag RAM Compiler for `canonColFin` and `canonPhiFin`

Compiles the deterministic greedy vertex coloring `canonColFin` and greedy tag-offset
assignment `canonPhiFin` of `canonPackSetup` into `MemStmt` programs running in time linear
in `cf.nX` (specifically `O(nX * lanePackJ (2 ^ m))`, independent of word width `w`).

Because `LanePackSetup.phiTag` simply extracts the `log₂ (lanePackJ (2 ^ m))`-bit tag slice
starting at bit `2 * m + 2` of `G.displ`, neither `slotEquiv` nor `CanonEquivMemOK` is needed.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Pure Characterizations of `findFinFalse`, `greedyFinRec`, and Tag Arithmetic -/

section PackColorPure

private lemma findFinFalseAux_lt_true {K : ℕ} (f : Fin K → Bool)
    (k : ℕ) (hk : k ≤ K) (hprev : ∀ i : Fin K, i.val < k → f i = true)
    (hex : ∃ c : Fin K, f c = false) (j : Fin K)
    (hj : j.val < (findFinFalseAux f k hk hprev hex).1.val) :
    f j = true := by
  unfold findFinFalseAux at hj
  by_cases hlt : k < K
  · rw [dif_pos hlt] at hj
    by_cases hf : f ⟨k, hlt⟩ = false
    · rw [dif_pos hf] at hj
      exact hprev j hj
    · rw [dif_neg hf] at hj
      exact findFinFalseAux_lt_true f (k + 1) hlt _ hex j hj
  · exfalso
    obtain ⟨c, hc⟩ := hex
    have hct := hprev c (by omega)
    rw [hct] at hc
    cases hc
termination_by K - k

/-- Every index strictly below `findFinFalse f hex` evaluates `f` to `true`. -/
lemma findFinFalse_lt_true {K : ℕ} (f : Fin K → Bool)
    (hex : ∃ c : Fin K, f c = false) (j : Fin K)
    (hj : j.val < (findFinFalse f hex).1.val) : f j = true :=
  findFinFalseAux_lt_true f 0 (Nat.zero_le K)
    (fun _ h => absurd h (Nat.not_lt_zero _)) hex j hj

/-- `findFinFalse f hex` is at most every `c : Fin K` with `f c = false`. -/
lemma findFinFalse_le_of_false {K : ℕ} (f : Fin K → Bool)
    (hex : ∃ c : Fin K, f c = false) (c : Fin K) (hc : f c = false) :
    (findFinFalse f hex).1.val ≤ c.val := by
  by_contra h
  have ht := findFinFalse_lt_true f hex c (by omega)
  rw [ht] at hc
  cases hc

/-- Uniqueness characterization of `findFinFalse` as the smallest `false` index. -/
lemma findFinFalse_eq_of_min {K : ℕ} (f : Fin K → Bool)
    (hex : ∃ c : Fin K, f c = false) (c : Fin K) (hc : f c = false)
    (hmin : ∀ j : Fin K, j.val < c.val → f j = true) :
    (findFinFalse f hex).1 = c := by
  apply Fin.ext
  have hle : (findFinFalse f hex).1.val ≤ c.val := findFinFalse_le_of_false f hex c hc
  by_contra hne
  have ht := hmin (findFinFalse f hex).1 (by omega)
  have hf := (findFinFalse f hex).2
  rw [ht] at hf
  cases hf

/-- Natural-number form of `findFinFalse_eq_of_min`. -/
lemma findFinFalse_val_eq_of_min {K : ℕ} (f : Fin K → Bool)
    (hex : ∃ c : Fin K, f c = false) {b : ℕ} (hb : b < K)
    (hf : f ⟨b, hb⟩ = false)
    (hmin : ∀ j (hj : j < b), f ⟨j, lt_trans hj hb⟩ = true) :
    (findFinFalse f hex).1.val = b :=
  congrArg Fin.val (findFinFalse_eq_of_min f hex ⟨b, hb⟩ hf fun j hj => hmin j.val hj)

/-- Step-by-step unfolding of `greedyFinRec` in terms of any prefix matching it on `< i`. -/
lemma greedyFinRec_eq_findFinFalse {n K : ℕ}
    (isBad : (i : Fin n) → ((j : Fin i.val) → Fin K) → Fin K → Bool)
    (hex : ∀ i prev, ∃ c : Fin K, isBad i prev c = false)
    (i : Fin n) (prev : (j : Fin i.val) → Fin K)
    (hprev : ∀ j : Fin i.val,
      prev j = greedyFinRec isBad hex ⟨j.val, lt_trans j.isLt i.isLt⟩) :
    greedyFinRec isBad hex i = (findFinFalse (isBad i prev) (hex i prev)).1 := by
  have hi : i.val + 1 ≤ n := i.isLt
  have h1 : greedyFinRec isBad hex i =
      greedyPrefix isBad hex (i.val + 1) hi ⟨i.val, Nat.lt_succ_self _⟩ :=
    greedyPrefix_lt isBad hex le_rfl hi ⟨i.val, Nat.lt_succ_self _⟩
  have hlast : greedyPrefix isBad hex (i.val + 1) hi ⟨i.val, Nat.lt_succ_self _⟩ =
      (findFinFalse (isBad i (greedyPrefix isBad hex i.val (Nat.le_of_succ_le hi)))
        (hex i (greedyPrefix isBad hex i.val (Nat.le_of_succ_le hi)))).1 := by
    change (if h : i.val < i.val then _ else _) = _
    rw [dif_neg (Nat.lt_irrefl _)]
  have hpeq : greedyPrefix isBad hex i.val (Nat.le_of_succ_le hi) = prev := by
    funext j
    rw [hprev j]
    exact (greedyPrefix_lt isBad hex le_rfl (Nat.le_of_succ_le hi) j).symm
  rw [h1, hlast, hpeq]

/-- `greedyFinRec i` equals `b` whenever `b` is the smallest non-bad value against `prev`. -/
lemma greedyFinRec_val_eq_of_min {n K : ℕ}
    (isBad : (i : Fin n) → ((j : Fin i.val) → Fin K) → Fin K → Bool)
    (hex : ∀ i prev, ∃ c : Fin K, isBad i prev c = false)
    (i : Fin n) (prev : (j : Fin i.val) → Fin K)
    (hprev : ∀ j : Fin i.val,
      prev j = greedyFinRec isBad hex ⟨j.val, lt_trans j.isLt i.isLt⟩)
    {b : ℕ} (hb : b < K) (hf : isBad i prev ⟨b, hb⟩ = false)
    (hmin : ∀ j (hj : j < b), isBad i prev ⟨j, lt_trans hj hb⟩ = true) :
    (greedyFinRec isBad hex i).val = b := by
  rw [greedyFinRec_eq_findFinFalse isBad hex i prev hprev]
  exact findFinFalse_val_eq_of_min (isBad i prev) (hex i prev) hb hf hmin

/-- `lanePackJ d` equals `2 ^ Nat.log 2 (lanePackJ d)`. -/
lemma packColor_lanePackJ_eq_pow (d : ℕ) :
    lanePackJ d = 2 ^ Nat.log 2 (lanePackJ d) := by
  rw [lanePackJ_log]
  rfl

private lemma packColor_poly_lt_lanePackJ (m : ℕ) :
    2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m < lanePackJ (2 ^ m) := by
  have hgt := lanePackJ_gt (2 ^ m)
  have heq : lanePackTagBound (2 ^ m) =
      2 * (2 ^ m) ^ 3 + 6 * (2 ^ m) ^ 2 + 4 * 2 ^ m := by
    unfold lanePackTagBound
    ring
  omega

/-- `12 < lanePackJ (2 ^ m)` for every `m`. -/
lemma packColor_twelve_lt_lanePackJ (m : ℕ) : 12 < lanePackJ (2 ^ m) := by
  have hp := packColor_poly_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  nlinarith

/-- `2 ^ (m + 2) < lanePackJ (2 ^ m)` for every `m`. -/
lemma packColor_two_pow_add_two_lt_lanePackJ (m : ℕ) :
    2 ^ (m + 2) < lanePackJ (2 ^ m) := by
  have hp := packColor_poly_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  nlinarith

/-- `2 ^ (2 * m + 2) < lanePackJ (2 ^ m)` for every `m`. -/
lemma packColor_two_pow_shift_lt_lanePackJ (m : ℕ) :
    2 ^ (2 * m + 2) < lanePackJ (2 ^ m) := by
  have hp := packColor_poly_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (2 * m + 2) = 4 * (2 ^ m) ^ 2 := by
    rw [pow_add, pow_mul']
    ring
  nlinarith

/-- `2 * m + 2 < lanePackJ (2 ^ m)` for every `m`. -/
lemma packColor_shift_lt_lanePackJ (m : ℕ) : 2 * m + 2 < lanePackJ (2 ^ m) :=
  lt_trans Nat.lt_two_pow_self (packColor_two_pow_shift_lt_lanePackJ m)

private lemma packColor_shift_lt_w {m w : ℕ} (hJ : lanePackJ (2 ^ m) < 2 ^ w) :
    2 * m + 2 < w :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (packColor_two_pow_shift_lt_lanePackJ m) hJ)

private lemma packColor_xor_lt_J {m a b : ℕ}
    (ha : a < lanePackJ (2 ^ m)) (hb : b < lanePackJ (2 ^ m)) :
    a ^^^ b < lanePackJ (2 ^ m) := by
  rw [packColor_lanePackJ_eq_pow] at ha hb ⊢
  exact Nat.xor_lt_two_pow ha hb

/-- Bit-slice extraction of the `LaneTag (2 ^ m)` field from a little-endian lane word. -/
def packTagOfDispl (m disp : ℕ) : ℕ :=
  (disp >>> (2 * m + 2)) &&& (lanePackJ (2 ^ m) - 1)

/-- Division/modulo form of `packTagOfDispl`. -/
lemma packTagOfDispl_eq_mod (m disp : ℕ) :
    packTagOfDispl m disp = (disp / 2 ^ (2 * m + 2)) % lanePackJ (2 ^ m) := by
  unfold packTagOfDispl
  rw [packColor_lanePackJ_eq_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- `packTagOfDispl m disp` is strictly less than `lanePackJ (2 ^ m)`. -/
lemma packTagOfDispl_lt (m disp : ℕ) : packTagOfDispl m disp < lanePackJ (2 ^ m) := by
  rw [packTagOfDispl_eq_mod]
  exact Nat.mod_lt _ (by have := packColor_twelve_lt_lanePackJ m; omega)

/-- `(canonTagEquiv m).symm` computes `vecToNat`. -/
lemma canonTagEquiv_symm_val (m : ℕ) (t : LaneTag (2 ^ m)) :
    ((canonTagEquiv m).symm t).val = vecToNat t := rfl

/-- `(canonTagEquiv m).symm` maps `0` to `0`. -/
lemma canonTagEquiv_symm_zero (m : ℕ) :
    ((canonTagEquiv m).symm 0).val = 0 := by
  rw [canonTagEquiv_symm_val]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_cases hk : k < Nat.log 2 (lanePackJ (2 ^ m))
  · exact (vecToNat_testBit (0 : LaneTag (2 ^ m)) ⟨k, hk⟩).trans
      (decide_eq_false (by change (0 : ZMod 2) ≠ 1; decide))
  · exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

/-- `(canonTagEquiv m).symm` maps `LaneTag` addition to bitwise XOR. -/
lemma canonTagEquiv_symm_add (m : ℕ) (a b : LaneTag (2 ^ m)) :
    ((canonTagEquiv m).symm (a + b)).val =
      ((canonTagEquiv m).symm a).val ^^^ ((canonTagEquiv m).symm b).val :=
  finVecEquiv_add a b

/-- Exact `ℕ` formula for `P.phiTag a` under `(canonTagEquiv P.m).symm`. -/
lemma canonTagEquiv_symm_phiTag {G : LaneBaseGraph} (P : LanePackSetup G) (a : G.BaseArc) :
    ((canonTagEquiv P.m).symm (P.phiTag a)).val =
      packTagOfDispl P.m (finVecEquiv G.L (G.displ a)).val := by
  rw [canonTagEquiv_symm_val, packTagOfDispl]
  conv_rhs => rw [packColor_lanePackJ_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < Nat.log 2 (lanePackJ (2 ^ P.m))
  · rw [decide_eq_true hk, Bool.and_true]
    have hidx : 2 * P.m + 2 + k < G.L := by
      have hL := P.hL
      omega
    have hlhs := vecToNat_testBit (P.phiTag a) ⟨k, hk⟩
    have hrhs := vecToNat_testBit (G.displ a) ⟨2 * P.m + 2 + k, hidx⟩
    change (vecToNat (P.phiTag a)).testBit k =
      (vecToNat (G.displ a)).testBit (2 * P.m + 2 + k)
    rw [hlhs, hrhs]
    have hbit : P.phiTag a ⟨k, hk⟩ = G.displ a ⟨2 * P.m + 2 + k, hidx⟩ := by
      change G.displ a (Fin.cast P.hL.symm
        (Fin.castAdd P.L' (Fin.natAdd (P.m + 2 + P.m) ⟨k, hk⟩))) = _
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      omega
    rw [hbit]
  · rw [decide_eq_false hk, Bool.and_false]
    exact vecToNat_testBit_ge _ (Nat.le_of_not_lt hk)

/-- Exact `ℕ` formula for `P.phiIncTag x (Sum.inl h)`. -/
lemma canonTagEquiv_symm_phiIncTag_inl {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h : Fin G.d) :
    ((canonTagEquiv P.m).symm (P.phiIncTag x (Sum.inl h))).val =
      packTagOfDispl P.m (finVecEquiv G.L (G.displ (x, h))).val :=
  canonTagEquiv_symm_phiTag P (x, h)

/-- Exact `ℕ` formula for `P.phiIncTag x (Sum.inr h)`. -/
lemma canonTagEquiv_symm_phiIncTag_inr {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h : Fin G.d) :
    ((canonTagEquiv P.m).symm (P.phiIncTag x (Sum.inr h))).val =
      packTagOfDispl P.m (finVecEquiv G.L (G.displ (G.inBase x h))).val :=
  canonTagEquiv_symm_phiTag P (G.inBase x h)

/-- Exact `ℕ` formula for `P.phiOptTag x none`. -/
lemma canonTagEquiv_symm_phiOptTag_none {G : LaneBaseGraph} (P : LanePackSetup G) (x : G.X) :
    ((canonTagEquiv P.m).symm (P.phiOptTag x none)).val = 0 :=
  canonTagEquiv_symm_zero P.m

/-- Exact `ℕ` formula for `P.phiOptTag x (some h)`. -/
lemma canonTagEquiv_symm_phiOptTag_some {G : LaneBaseGraph} (P : LanePackSetup G)
    (x : G.X) (h : Fin G.d) :
    ((canonTagEquiv P.m).symm (P.phiOptTag x (some h))).val =
      packTagOfDispl P.m (finVecEquiv G.L (G.displ (x, h))).val :=
  canonTagEquiv_symm_phiTag P (x, h)

/-- Integer tag displacement of outgoing base arc `(cf.eX ix, h)`. -/
noncomputable def packOutTagNat (cf : CanonCfg) (m : ℕ)
    (ix : Fin cf.nX) (h : Fin cf.G.d) : ℕ :=
  packTagOfDispl m (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val

/-- Integer tag displacement of incoming base arc `cf.G.inBase (cf.eX ix) h`. -/
noncomputable def packInTagNat (cf : CanonCfg) (m : ℕ)
    (ix : Fin cf.nX) (h : Fin cf.G.d) : ℕ :=
  packTagOfDispl m (finVecEquiv cf.G.L (cf.G.displ (cf.G.inBase (cf.eX ix) h))).val

/-- Integer optional outgoing tag: `0` for `a = 0`, else `packOutTagNat` at slot `a - 1`. -/
noncomputable def packOptTagNat (cf : CanonCfg) (m : ℕ)
    (ix : Fin cf.nX) (a : ℕ) : ℕ :=
  if a = 0 then 0
  else if ha : a - 1 < cf.G.d then packOutTagNat cf m ix ⟨a - 1, ha⟩
  else 0

lemma packOutTagNat_lt (cf : CanonCfg) (m : ℕ) (ix : Fin cf.nX) (h : Fin cf.G.d) :
    packOutTagNat cf m ix h < lanePackJ (2 ^ m) :=
  packTagOfDispl_lt m _

lemma packInTagNat_lt (cf : CanonCfg) (m : ℕ) (ix : Fin cf.nX) (h : Fin cf.G.d) :
    packInTagNat cf m ix h < lanePackJ (2 ^ m) :=
  packTagOfDispl_lt m _

lemma packOptTagNat_lt (cf : CanonCfg) (m : ℕ) (ix : Fin cf.nX) (a : ℕ) :
    packOptTagNat cf m ix a < lanePackJ (2 ^ m) := by
  unfold packOptTagNat
  split_ifs
  · have := packColor_twelve_lt_lanePackJ m; omega
  · exact packOutTagNat_lt cf m ix _
  · have := packColor_twelve_lt_lanePackJ m; omega

private lemma packOptTagNat_zero (cf : CanonCfg) (m : ℕ) (ix : Fin cf.nX) :
    packOptTagNat cf m ix 0 = 0 := by
  simp [packOptTagNat]

private lemma packOptTagNat_succ (cf : CanonCfg) (m : ℕ) (ix : Fin cf.nX) (h : Fin cf.G.d) :
    packOptTagNat cf m ix (h.val + 1) = packOutTagNat cf m ix h := by
  simp [packOptTagNat, h.isLt]

private def packOptToNat {d : ℕ} : Option (Fin d) → ℕ
  | none => 0
  | some h => h.val + 1

private lemma packOptTagNat_eq_phiOptTag {cf : CanonCfg} (P : LanePackSetup cf.G)
    (ix : Fin cf.nX) (o : Option (Fin cf.G.d)) :
    ((canonTagEquiv P.m).symm (P.phiOptTag (cf.eX ix) o)).val =
      packOptTagNat cf P.m ix (packOptToNat o) := by
  cases o with
  | none => rw [canonTagEquiv_symm_phiOptTag_none, packOptToNat, packOptTagNat_zero]
  | some h => rw [canonTagEquiv_symm_phiOptTag_some, packOptToNat, packOptTagNat_succ]; rfl

private lemma canonTagEquiv_eq_iff_val {m : ℕ} (c : Fin (lanePackJ (2 ^ m)))
    (t : LaneTag (2 ^ m)) :
    canonTagEquiv m c = t ↔ c.val = ((canonTagEquiv m).symm t).val := by
  constructor
  · intro h
    rw [← h, Equiv.symm_apply_apply]
  · intro h
    have hc : c = (canonTagEquiv m).symm t := Fin.ext h
    rw [hc, Equiv.apply_symm_apply]

private lemma zmod2_vec_add_eq_out {k : ℕ} (g p t u v : Fin k → ZMod 2) :
    g + p = t + u + v ↔ g = (p + t) + u + v := by
  have key : ∀ a b c d e : ZMod 2, a + b = c + d + e ↔ a = (b + c) + d + e := by decide
  constructor <;> intro h <;> funext i
  · exact (key _ _ _ _ _).mp (congrFun h i)
  · exact (key _ _ _ _ _).mpr (congrFun h i)

private lemma zmod2_vec_add_eq_in {k : ℕ} (g p t u v : Fin k → ZMod 2) :
    p + g = t + u + v ↔ g = (p + t) + v + u := by
  have key : ∀ a b c d e : ZMod 2, b + a = c + d + e ↔ a = (b + c) + e + d := by decide
  constructor <;> intro h <;> funext i
  · exact (key _ _ _ _ _).mp (congrFun h i)
  · exact (key _ _ _ _ _).mpr (congrFun h i)

/-- Exact `ℕ` characterization of `isBadCol`. -/
lemma isBadCol_eq_true_iff (cf : CanonCfg) (m : ℕ)
    (i : Fin cf.nX) (prev : (j : Fin i.val) → Fin (2 ^ (m + 2)))
    (c : Fin (2 ^ (m + 2))) :
    isBadCol cf.G m cf.eX i prev c = true ↔
      c.val = 0 ∨
      ∃ h : Fin cf.G.d,
        (∃ hj : (cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val,
          c.val = (prev ⟨_, hj⟩).val) ∨
        (∃ hj : (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val,
          c.val = (prev ⟨_, hj⟩).val) := by
  unfold isBadCol
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
  refine or_congr Iff.rfl (exists_congr fun h => or_congr ?_ ?_)
  · by_cases hj : (cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val
    · rw [dif_pos hj, decide_eq_true_eq]
      exact ⟨fun heq => ⟨hj, (congrArg Fin.val heq).symm⟩,
        fun ⟨_, heq⟩ => Fin.ext heq.symm⟩
    · rw [dif_neg hj]
      exact ⟨fun hf => Bool.noConfusion hf, fun ⟨h', _⟩ => absurd h' hj⟩
  · by_cases hj : (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val
    · rw [dif_pos hj, decide_eq_true_eq]
      exact ⟨fun heq => ⟨hj, (congrArg Fin.val heq).symm⟩,
        fun ⟨_, heq⟩ => Fin.ext heq.symm⟩
    · rw [dif_neg hj]
      exact ⟨fun hf => Bool.noConfusion hf, fun ⟨h', _⟩ => absurd h' hj⟩

private def packNatToOpt {d : ℕ} (a : ℕ) (ha : a < d + 1) : Option (Fin d) :=
  if h0 : a = 0 then none else some ⟨a - 1, by omega⟩

private lemma packOptToNat_lt {d : ℕ} (o : Option (Fin d)) : packOptToNat o < d + 1 := by
  cases o with
  | none => exact Nat.zero_lt_succ d
  | some h => exact Nat.succ_lt_succ h.isLt

private lemma packOptToNat_natToOpt {d : ℕ} (a : ℕ) (ha : a < d + 1) :
    packOptToNat (packNatToOpt a ha) = a := by
  unfold packNatToOpt
  split_ifs with h0
  · exact h0.symm
  · dsimp only [packOptToNat]; omega

private lemma packOpt_mem_list {d : ℕ} (o : Option (Fin d)) :
    o ∈ (none :: (List.finRange d).map some) := by
  cases o with
  | none => exact List.mem_cons_self
  | some h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩)

/-- Exact `ℕ` XOR characterization of `isBadPhi` (using `packOutTagNat`, `packInTagNat`,
and `packOptTagNat`). -/
lemma isBadPhi_eq_true_iff (cf : CanonCfg) (P : LanePackSetup cf.G)
    (i : Fin cf.nX) (prev : (j : Fin i.val) → Fin (lanePackJ (2 ^ P.m)))
    (c : Fin (lanePackJ (2 ^ P.m))) :
    isBadPhi P cf.eX i prev c = true ↔
      (∃ h1 h2 : Fin cf.G.d,
        c.val = packOutTagNat cf P.m i h1 ^^^ packOutTagNat cf P.m i h2 ∨
        c.val = packInTagNat cf P.m i h1 ^^^ packOutTagNat cf P.m i h2) ∨
      (∃ h : Fin cf.G.d,
        (∃ hj : (cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val,
          ∃ a < cf.G.d + 1, ∃ b < cf.G.d + 1,
            c.val = ((prev ⟨_, hj⟩).val ^^^ packOutTagNat cf P.m i h) ^^^
              packOptTagNat cf P.m i a ^^^
              packOptTagNat cf P.m (cf.eX.symm (cf.G.dst (cf.eX i, h))) b) ∨
        (∃ hj : (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val,
          ∃ a < cf.G.d + 1, ∃ b < cf.G.d + 1,
            c.val = ((prev ⟨_, hj⟩).val ^^^ packInTagNat cf P.m i h) ^^^
              packOptTagNat cf P.m i a ^^^
              packOptTagNat cf P.m (cf.eX.symm (cf.G.inBase (cf.eX i) h).1) b)) := by
  have hself :
      (((List.finRange cf.G.d).map Sum.inl ++ (List.finRange cf.G.d).map Sum.inr).any fun p1 =>
        (List.finRange cf.G.d).any fun p2 =>
          decide (canonTagEquiv P.m c = P.phiIncTag (cf.eX i) p1 + P.phiTag (cf.eX i, p2))) =
        true ↔
      ∃ h1 h2 : Fin cf.G.d,
        c.val = packOutTagNat cf P.m i h1 ^^^ packOutTagNat cf P.m i h2 ∨
        c.val = packInTagNat cf P.m i h1 ^^^ packOutTagNat cf P.m i h2 := by
    simp only [List.any_eq_true, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p1, ⟨h1, rfl⟩ | ⟨h1, rfl⟩, h2, heq⟩
      · rw [canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_phiIncTag_inl, canonTagEquiv_symm_phiTag] at heq
        exact ⟨h1, h2, Or.inl heq⟩
      · rw [canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_phiIncTag_inr, canonTagEquiv_symm_phiTag] at heq
        exact ⟨h1, h2, Or.inr heq⟩
    · rintro ⟨h1, h2, heq | heq⟩
      · refine ⟨Sum.inl h1, Or.inl ⟨h1, rfl⟩, h2, ?_⟩
        rw [canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_phiIncTag_inl, canonTagEquiv_symm_phiTag]
        exact heq
      · refine ⟨Sum.inr h1, Or.inr ⟨h1, rfl⟩, h2, ?_⟩
        rw [canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_phiIncTag_inr, canonTagEquiv_symm_phiTag]
        exact heq
  have hout : ∀ h : Fin cf.G.d,
      (if hj : (cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val then
        (none :: (List.finRange cf.G.d).map some).any fun a =>
          (none :: (List.finRange cf.G.d).map some).any fun b =>
            decide (canonTagEquiv P.m c + canonTagEquiv P.m (prev ⟨_, hj⟩) =
              P.phiTag (cf.eX i, h) + P.phiOptTag (cf.eX i) a +
                P.phiOptTag (cf.G.dst (cf.eX i, h)) b)
      else false) = true ↔
      ∃ hj : (cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val,
        ∃ a < cf.G.d + 1, ∃ b < cf.G.d + 1,
          c.val = ((prev ⟨_, hj⟩).val ^^^ packOutTagNat cf P.m i h) ^^^
            packOptTagNat cf P.m i a ^^^
            packOptTagNat cf P.m (cf.eX.symm (cf.G.dst (cf.eX i, h))) b := by
    intro h
    set j := cf.eX.symm (cf.G.dst (cf.eX i, h))
    have hdj : cf.G.dst (cf.eX i, h) = cf.eX j := (cf.eX.apply_symm_apply _).symm
    by_cases hj : j.val < i.val
    · rw [dif_pos hj]
      simp only [List.any_eq_true, decide_eq_true_eq]
      have hconv : ∀ a b : Option (Fin cf.G.d),
          (canonTagEquiv P.m c + canonTagEquiv P.m (prev ⟨j.val, hj⟩) =
            P.phiTag (cf.eX i, h) + P.phiOptTag (cf.eX i) a +
              P.phiOptTag (cf.G.dst (cf.eX i, h)) b) ↔
          c.val = ((prev ⟨j.val, hj⟩).val ^^^ packOutTagNat cf P.m i h) ^^^
            packOptTagNat cf P.m i (packOptToNat a) ^^^
            packOptTagNat cf P.m j (packOptToNat b) := by
        intro a b
        rw [zmod2_vec_add_eq_out, canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_add, canonTagEquiv_symm_add, Equiv.symm_apply_apply,
          canonTagEquiv_symm_phiTag, hdj, packOptTagNat_eq_phiOptTag,
          packOptTagNat_eq_phiOptTag]
        rfl
      constructor
      · rintro ⟨a, _, b, _, heq⟩
        exact ⟨hj, packOptToNat a, packOptToNat_lt a, packOptToNat b, packOptToNat_lt b,
          (hconv a b).mp heq⟩
      · rintro ⟨_, a, ha, b, hb, heq⟩
        refine ⟨packNatToOpt a ha, packOpt_mem_list _, packNatToOpt b hb, packOpt_mem_list _, ?_⟩
        rw [hconv, packOptToNat_natToOpt, packOptToNat_natToOpt]
        exact heq
    · rw [dif_neg hj]
      exact ⟨fun hf => Bool.noConfusion hf, fun ⟨h', _⟩ => absurd h' hj⟩
  have hin : ∀ h : Fin cf.G.d,
      (if hj : (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val then
        (none :: (List.finRange cf.G.d).map some).any fun a =>
          (none :: (List.finRange cf.G.d).map some).any fun b =>
            decide (canonTagEquiv P.m (prev ⟨_, hj⟩) + canonTagEquiv P.m c =
              P.phiTag (cf.G.inBase (cf.eX i) h) +
                P.phiOptTag (cf.G.inBase (cf.eX i) h).1 a +
                P.phiOptTag (cf.G.dst (cf.G.inBase (cf.eX i) h)) b)
      else false) = true ↔
      ∃ hj : (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val,
        ∃ a < cf.G.d + 1, ∃ b < cf.G.d + 1,
          c.val = ((prev ⟨_, hj⟩).val ^^^ packInTagNat cf P.m i h) ^^^
            packOptTagNat cf P.m i a ^^^
            packOptTagNat cf P.m (cf.eX.symm (cf.G.inBase (cf.eX i) h).1) b := by
    intro h
    set j := cf.eX.symm (cf.G.inBase (cf.eX i) h).1
    have hsj : (cf.G.inBase (cf.eX i) h).1 = cf.eX j := (cf.eX.apply_symm_apply _).symm
    have hdi : cf.G.dst (cf.G.inBase (cf.eX i) h) = cf.eX i := cf.G.dst_inBase (cf.eX i) h
    by_cases hj : j.val < i.val
    · rw [dif_pos hj]
      simp only [List.any_eq_true, decide_eq_true_eq]
      have hconv : ∀ a b : Option (Fin cf.G.d),
          (canonTagEquiv P.m (prev ⟨j.val, hj⟩) + canonTagEquiv P.m c =
            P.phiTag (cf.G.inBase (cf.eX i) h) +
              P.phiOptTag (cf.G.inBase (cf.eX i) h).1 a +
              P.phiOptTag (cf.G.dst (cf.G.inBase (cf.eX i) h)) b) ↔
          c.val = ((prev ⟨j.val, hj⟩).val ^^^ packInTagNat cf P.m i h) ^^^
            packOptTagNat cf P.m i (packOptToNat b) ^^^
            packOptTagNat cf P.m j (packOptToNat a) := by
        intro a b
        rw [zmod2_vec_add_eq_in, canonTagEquiv_eq_iff_val, canonTagEquiv_symm_add,
          canonTagEquiv_symm_add, canonTagEquiv_symm_add, Equiv.symm_apply_apply,
          canonTagEquiv_symm_phiTag, hsj, hdi, packOptTagNat_eq_phiOptTag,
          packOptTagNat_eq_phiOptTag]
        rfl
      constructor
      · rintro ⟨a, _, b, _, heq⟩
        exact ⟨hj, packOptToNat b, packOptToNat_lt b, packOptToNat a, packOptToNat_lt a,
          (hconv a b).mp heq⟩
      · rintro ⟨_, a, ha, b, hb, heq⟩
        refine ⟨packNatToOpt b hb, packOpt_mem_list _, packNatToOpt a ha, packOpt_mem_list _, ?_⟩
        rw [hconv, packOptToNat_natToOpt, packOptToNat_natToOpt]
        exact heq
    · rw [dif_neg hj]
      exact ⟨fun hf => Bool.noConfusion hf, fun ⟨h', _⟩ => absurd h' hj⟩
  unfold isBadPhi
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true, or_assoc, hself, List.any_eq_true, List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro (⟨h, _, hh⟩ | ⟨h, _, hh⟩)
    · exact ⟨h, Or.inl ((hout h).mp hh)⟩
    · exact ⟨h, Or.inr ((hin h).mp hh)⟩
  · rintro ⟨h, hh | hh⟩
    · exact Or.inl ⟨h, List.mem_finRange h, (hout h).mpr hh⟩
    · exact Or.inr ⟨h, List.mem_finRange h, (hin h).mpr hh⟩

end PackColorPure

/-! ### §2: Memory Invariants `PackGraphTblMem` and `PackColorMem` -/

section MemStmtDiag

/-- The base-graph adjacency-table clause of `SymGraphMem` (`6` words per `(ix, h)`). -/
def PackGraphTblMem (wm : ℕ → ℕ) (graphP : ℕ) (cf : CanonCfg) : Prop :=
  ∀ (ix : Fin cf.nX) (h : Fin cf.G.d),
    let x := cf.eX ix
    let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
    let inA := cf.G.inBase x h
    wm entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
    wm (entry + 1) = (cf.G.inSlot (x, h)).val ∧
    wm (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (x, h))).val ∧
    wm (entry + 3) = (cf.eX.symm inA.1).val ∧
    wm (entry + 4) = inA.2.val ∧
    wm (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val

private lemma packEntry_idx_lt {nX d ix h : ℕ} (hix : ix < nX) (hh : h < d) :
    ix * d + h < nX * d := by
  have h1 : (ix + 1) * d ≤ nX * d := Nat.mul_le_mul_right d hix
  nlinarith

/-- Frame lemma for `PackGraphTblMem`. -/
lemma packGraphTblMem_frame {wm wm' : ℕ → ℕ} {graphP : ℕ} {cf : CanonCfg}
    (hG : PackGraphTblMem wm graphP cf)
    (hfr : ∀ x, graphP ≤ x → x < graphP + 6 * (cf.nX * cf.G.d) → wm' x = wm x) :
    PackGraphTblMem wm' graphP cf := by
  intro ix h
  have hlt := packEntry_idx_lt ix.isLt h.isLt
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG ix h
  have he : ∀ k < 6, wm' (graphP + 6 * (ix.val * cf.G.d + h.val) + k) =
      wm (graphP + 6 * (ix.val * cf.G.d + h.val) + k) :=
    fun k hk => hfr _ (by omega) (by omega)
  exact ⟨(he 0 (by decide)).trans g0, (he 1 (by decide)).trans g1,
    (he 2 (by decide)).trans g2, (he 3 (by decide)).trans g3,
    (he 4 (by decide)).trans g4, (he 5 (by decide)).trans g5⟩

/-- Extract `PackGraphTblMem` from `SymGraphMem`. -/
lemma packGraphTblMem_of_symGraphMem {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) :
    PackGraphTblMem wm (wm dvCurGraph) cf :=
  hS.2.2.2.2.2.2.2.2.1

/-- Memory invariant for the compiled `canonColFin` and `canonPhiFin` arrays. -/
def PackColorMem (wm : ℕ → ℕ) (colPtr phiPtr : ℕ) (cf : CanonCfg) {m L'' : ℕ}
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') : Prop :=
  (∀ i : Fin cf.nX,
    wm (colPtr + i.val) = (canonColFin cf.G m hd cf.eX (cf.eX i)).val) ∧
  (∀ i : Fin cf.nX,
    wm (phiPtr + i.val) =
      (canonPhiFin (canonPackSetup0 cf.G hd hL cf.eX) cf.eX (cf.eX i)).val)

/-- Frame lemma for `PackColorMem`. -/
lemma packColorMem_frame {wm wm' : ℕ → ℕ} {colPtr phiPtr : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colPtr phiPtr cf hd hL)
    (hCol : ∀ x, colPtr ≤ x → x < colPtr + cf.nX → wm' x = wm x)
    (hPhi : ∀ x, phiPtr ≤ x → x < phiPtr + cf.nX → wm' x = wm x) :
    PackColorMem wm' colPtr phiPtr cf hd hL :=
  ⟨fun i => (hCol _ (by omega) (by have := i.isLt; omega)).trans (hPC.1 i),
   fun i => (hPhi _ (by omega) (by have := i.isLt; omega)).trans (hPC.2 i)⟩

/-- Each stored color word is strictly less than `2 ^ (m + 2)`. -/
lemma packColorMem_col_lt {wm : ℕ → ℕ} {colPtr phiPtr : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colPtr phiPtr cf hd hL) (i : Fin cf.nX) :
    wm (colPtr + i.val) < 2 ^ (m + 2) := by
  rw [hPC.1 i]
  exact (canonColFin cf.G m hd cf.eX (cf.eX i)).isLt

/-- Each stored `phi` word is strictly less than `lanePackJ (2 ^ m)`. -/
lemma packColorMem_phi_lt {wm : ℕ → ℕ} {colPtr phiPtr : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colPtr phiPtr cf hd hL) (i : Fin cf.nX) :
    wm (phiPtr + i.val) < lanePackJ (2 ^ m) := by
  rw [hPC.2 i]
  exact (canonPhiFin (canonPackSetup0 cf.G hd hL cf.eX) cf.eX (cf.eX i)).isLt

/-- Decoding `colPtr + i` yields `(canonPackSetup ...).col (cf.eX i)`. -/
lemma packColorMem_col_eq {wm : ℕ → ℕ} {colPtr phiPtr : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colPtr phiPtr cf hd hL) (i : Fin cf.nX) :
    (canonPackSetup cf.G hd hL cf.eX).col (cf.eX i) =
      natToVec (m + 2) (wm (colPtr + i.val)) := by
  rw [canonPackSetup_col, hPC.1 i]
  rfl

/-- Decoding `phiPtr + i` yields `(canonPackSetup ...).phi (cf.eX i)`. -/
lemma packColorMem_phi_eq {wm : ℕ → ℕ} {colPtr phiPtr : ℕ} {cf : CanonCfg} {m L'' : ℕ}
    {hd : cf.G.d = 2 ^ m} {hL : cf.G.L = lanePackBits m + L''}
    (hPC : PackColorMem wm colPtr phiPtr cf hd hL) (i : Fin cf.nX) :
    (canonPackSetup cf.G hd hL cf.eX).phi (cf.eX i) =
      canonTagEquiv m ⟨wm (phiPtr + i.val), packColorMem_phi_lt hPC i⟩ := by
  rw [canonPackSetup_phi]
  change canonTagEquiv m (canonPhiFin (canonPackSetup0 cf.G hd hL cf.eX) cf.eX (cf.eX i)) = _
  exact congrArg (canonTagEquiv m) (Fin.ext (hPC.2 i).symm)

/-! ### §3: `MemStmt` Definitions, Slot Clobbers, and Cost/Heap Formulas -/

/-- `HExpr` extracting the `LaneTag (2 ^ m)` slice `(e >>> (2 * m + 2)) &&& (J - 1)`. -/
def ePackExtractTag (m : ℕ) (e : HExpr) : HExpr :=
  eAnd (eShr e (eC (2 * m + 2))) (eC (lanePackJ (2 ^ m) - 1))

/-- Computes `dst := dvCurGraph + 6 * (ixSlot * 2 ^ m + hSlot)` using shifts and adds only. -/
def hPackSetEntry (m dst ixSlot hSlot : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dst (eAdd (eShl (eV ixSlot) (eC m)) (eV hSlot)),
      hAssign dst (eAdd (eV dvCurGraph)
        (eAdd (eShl (eV dst) (eC 2)) (eShl (eV dst) (eC 1)))) ]

/-- Loads `packOptTagNat cf m v a` into `dst` (`0` if `a = 0`, else outgoing tag at `a - 1`). -/
def hPackLoadOptTag (m dst vSlot aSlot : ℕ) : MemStmt :=
  hIfZero (eV aSlot)
    (hAssign dst (eC 0))
    (mSeqList
      [ hAssign dst (eSub (eV aSlot) (eC 1)),
        hPackSetEntry m dst vSlot dst,
        hAssign dst (ePackExtractTag m (eLoad (eAdd (eV dst) (eC 2)))) ])

/-- Zeros `mark[0..K)` where `mark = wm dvP0`. -/
def hPackZeroMark (K : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC K)
    (hStore (eAdd (eV dvP0) (eV dvJ)) (eC 0))

/-- Scans `c = K - 1, ..., 0` and stores the smallest `c` with `mark[c] = 0` in `dvTmp1`. -/
def hPackScanMinZero (K : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eC K),
      hForRange dvJ dvJBnd (eC 0) (eC K)
        (mSeqList
          [ hAssign dvTmp2 (eSub (eC (K - 1)) (eV dvJ)),
            hIfZero (eLoad (eAdd (eV dvP0) (eV dvTmp2)))
              (hAssign dvTmp1 (eV dvTmp2))
              .nop ]) ]

/-- Marks `col[j]` when `j = load (dvTmp1 + off) < dvI`. -/
def hPackMarkColSide (off : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC off))),
      hIfZero (eUlt (eV dvTmp2) (eV dvI))
        .nop
        (hStore (eAdd (eV dvP0) (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp2)))) (eC 1)) ]

/-- Marks all colors of earlier outgoing and incoming neighbors of `dvI`. -/
def hPackMarkCol (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
    (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hPackMarkColSide 0,
        hPackMarkColSide 3 ])

/-- Fills `col[0..nX)` (at `dvColArrPtr`) with `canonColFin`, using scratch `mark` at `dvP0`. -/
def hBuildCanonCol (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX)
    (mSeqList
      [ hPackZeroMark (2 ^ (m + 2)),
        hStore (eV dvP0) (eC 1),
        hPackMarkCol m,
        hPackScanMinZero (2 ^ (m + 2)),
        hStore (eAdd (eV dvColArrPtr) (eV dvI)) (eV dvTmp1) ])

/-- Inner loop of `hPackMarkPhiSelf`: marks `dvTmp2 ^^^ outTag(i, h2)` and
`dvTmp3 ^^^ outTag(i, h2)` for all `h2 < 2 ^ m`. -/
def hPackMarkPhiSelfInner (m : ℕ) : MemStmt :=
  hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m))
    (mSeqList
      [ hPackSetEntry m dvTmp4 dvI dvQ,
        hAssign dvTmp4 (ePackExtractTag m (eLoad (eAdd (eV dvTmp4) (eC 2)))),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp2) (eV dvTmp4))) (eC 1),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp3) (eV dvTmp4))) (eC 1) ])

/-- Marks all self-forbidden tag offsets for vertex `dvI`. -/
def hPackMarkPhiSelf (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
    (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hAssign dvTmp2 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 2)))),
        hAssign dvTmp3 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 5)))),
        hPackMarkPhiSelfInner m ])

/-- Inner loop of `hPackMarkPhiPair`: marks `dvTmp3 ^^^ dvTmp4 ^^^ optTag(dvTmp2, b)`. -/
def hPackMarkPhiPairInner (m : ℕ) : MemStmt :=
  hForRange dvE dvEBnd (eC 0) (eC (2 ^ m + 1))
    (mSeqList
      [ hPackLoadOptTag m dvTmp5 dvTmp2 dvE,
        hStore (eAdd (eV dvP0)
          (eXor (eXor (eV dvTmp3) (eV dvTmp4)) (eV dvTmp5))) (eC 1) ])

/-- Marks `dvTmp3 ^^^ optTag(dvI, a) ^^^ optTag(dvTmp2, b)` for all `a, b < 2 ^ m + 1`. -/
def hPackMarkPhiPair (m : ℕ) : MemStmt :=
  hForRange dvQ dvQBnd (eC 0) (eC (2 ^ m + 1))
    (mSeqList
      [ hPackLoadOptTag m dvTmp4 dvI dvQ,
        hPackMarkPhiPairInner m ])

/-- Marks pair-forbidden tags for one incident arc `(nbrOff, displOff)` of `dvTmp1`. -/
def hPackMarkPhiNbr (m nbrOff displOff : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC nbrOff))),
      hIfZero (eUlt (eV dvTmp2) (eV dvI))
        .nop
        (mSeqList
          [ hAssign dvTmp3 (eXor (eLoad (eAdd (eV dvPhiArrPtr) (eV dvTmp2)))
              (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC displOff))))),
            hPackMarkPhiPair m ]) ]

/-- Marks pair-forbidden tags for all earlier outgoing and incoming neighbors of `dvI`. -/
def hPackMarkPhiNbrs (m : ℕ) : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eC (2 ^ m))
    (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hPackMarkPhiNbr m 0 2,
        hPackMarkPhiNbr m 3 5 ])

/-- Fills `phi[0..nX)` (at `dvPhiArrPtr`) with `canonPhiFin`, using scratch `mark` at `dvP0`. -/
def hBuildCanonPhi (m : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNX)
    (mSeqList
      [ hPackZeroMark (lanePackJ (2 ^ m)),
        hPackMarkPhiSelf m,
        hPackMarkPhiNbrs m,
        hPackScanMinZero (lanePackJ (2 ^ m)),
        hStore (eAdd (eV dvPhiArrPtr) (eV dvI)) (eV dvTmp1) ])

/-- Allocates `col`, `phi`, and reusable `mark` scratch on `dvHeap`, then populates both
`canonColFin` and `canonPhiFin`. -/
def hBuildPackColor (m : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvColArrPtr (eV dvHeap),
      hAssign dvPhiArrPtr (eAdd (eV dvColArrPtr) (eV dvCurNX)),
      hAssign dvP0 (eAdd (eV dvPhiArrPtr) (eV dvCurNX)),
      hAssign dvHeap (eAdd (eV dvP0) (eC (lanePackJ (2 ^ m)))),
      hBuildCanonCol m,
      hBuildCanonPhi m ]

/-- Scalar slots (in `[32, 294)`) clobbered by `hBuildCanonCol`. -/
def buildCanonColClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2]

/-- Scalar slots (in `[32, 294)`) clobbered by `hBuildCanonPhi`. -/
def buildCanonPhiClobs : List ℕ :=
  [dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]

/-- Scalar slots (in `[32, 294)`) clobbered by `hBuildPackColor`. -/
def packColorClobs : List ℕ :=
  [dvHeap, dvColArrPtr, dvPhiArrPtr, dvP0,
   dvI, dvIBnd, dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd,
   dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]

/-- Every slot in `packColorClobs` lies in `[32, 294)`. -/
lemma packColorClobs_bounds : ∀ x ∈ packColorClobs, 32 ≤ x ∧ x < 294 := by
  decide

/-- Heap words allocated by `hBuildPackColor m` for `nX` base vertices. -/
def packColorHeapSz (nX m : ℕ) : ℕ :=
  2 * nX + lanePackJ (2 ^ m)

/-- `packColorHeapSz` equals `2 * nX + max (2 ^ (m + 2)) (lanePackJ (2 ^ m))`. -/
lemma packColorHeapSz_eq_max (nX m : ℕ) :
    packColorHeapSz nX m = 2 * nX + max (2 ^ (m + 2)) (lanePackJ (2 ^ m)) := by
  rw [packColorHeapSz, max_eq_right (Nat.le_of_lt (packColor_two_pow_add_two_lt_lanePackJ m))]

private def packZeroCost (K : ℕ) : ℕ := 350 * K + 150
private def packScanCost (K : ℕ) : ℕ := 500 * K + 200
private def packMarkColCost (m : ℕ) : ℕ := 1700 * 2 ^ m + 150
private def packSelfInnerCost (m : ℕ) : ℕ := 1450 * 2 ^ m + 150
private def packSelfCost (m : ℕ) : ℕ := 2 ^ m * (1450 * 2 ^ m + 1400) + 150
private def packPairInnerCost (m : ℕ) : ℕ := 1500 * (2 ^ m + 1) + 150
private def packPairCost (m : ℕ) : ℕ := (2 ^ m + 1) * (1500 * (2 ^ m + 1) + 1350) + 150
private def packNbrCost (m : ℕ) : ℕ := packPairCost m + 800
private def packNbrsCost (m : ℕ) : ℕ := 2 ^ m * (2 * packPairCost m + 2300) + 150

/-- Microstep fuel bound for `hBuildCanonCol m`. -/
def buildCanonColCost (nX m : ℕ) : ℕ :=
  nX * (5200 * 2 ^ m + 1000) + 200

/-- Microstep fuel bound for `hBuildCanonPhi m`. -/
def buildCanonPhiCost (nX m : ℕ) : ℕ :=
  nX * (3500 * lanePackJ (2 ^ m)) + 200

/-- Microstep fuel bound for `hBuildPackColor m` (linear in `nX`, independent of `w`). -/
def packColorCost (nX m : ℕ) : ℕ :=
  nX * (5000 * lanePackJ (2 ^ m)) + 1000

private lemma packPhi_step_cost_le (m : ℕ) :
    packZeroCost (lanePackJ (2 ^ m)) + packSelfCost m + packNbrsCost m +
      packScanCost (lanePackJ (2 ^ m)) + 160 + 174 ≤ 3500 * lanePackJ (2 ^ m) := by
  have hp := packColor_poly_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  dsimp only [packZeroCost, packSelfCost, packNbrsCost, packPairCost, packScanCost]
  nlinarith

private lemma packColor_total_cost_le (nX m : ℕ) :
    500 + buildCanonColCost nX m + buildCanonPhiCost nX m ≤ packColorCost nX m := by
  have hp := packColor_poly_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hcol : 5200 * 2 ^ m + 1000 ≤ 1500 * lanePackJ (2 ^ m) := by nlinarith
  have hmul : nX * (5200 * 2 ^ m + 1000) ≤ nX * (1500 * lanePackJ (2 ^ m)) :=
    Nat.mul_le_mul_left nX hcol
  dsimp only [buildCanonColCost, buildCanonPhiCost, packColorCost]
  nlinarith

/-! ### §4: Syntactic Properties (`AllSlotsLt`, `maxConst`, `NoStoreOut`) -/

private lemma packVIn {w s : ℕ} (h294 : 294 ≤ 2 ^ w) (h1 : 32 ≤ s) (h2 : s < 294) :
    (eV s).VarsIn 32 (2 ^ w) :=
  ⟨h1, lt_of_lt_of_le h2 h294⟩

private lemma packSLt {w s : ℕ} (h294 : 294 ≤ 2 ^ w) (h : s < 294) : s < 2 ^ w :=
  lt_of_lt_of_le h h294

private lemma pack_512_le {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

private lemma hPackSetEntry_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m dst ixSlot hSlot : ℕ) (hd : 32 ≤ dst ∧ dst < 294)
    (hix : 32 ≤ ixSlot ∧ ixSlot < 294) (hh : 32 ≤ hSlot ∧ hSlot < 294) :
    (hPackSetEntry m dst ixSlot hSlot).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dst _ (packSLt h294 hd.2) h32 (by simp [HExpr.depth])
      ⟨⟨packVIn h294 hix.1 hix.2, trivial⟩, packVIn h294 hh.1 hh.2⟩
  · exact hAssign_allSlotsLt w dst _ (packSLt h294 hd.2) h32 (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide),
        ⟨⟨packVIn h294 hd.1 hd.2, trivial⟩, ⟨packVIn h294 hd.1 hd.2, trivial⟩⟩⟩

private lemma hPackLoadOptTag_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m dst vSlot aSlot : ℕ) (hd : 32 ≤ dst ∧ dst < 294)
    (hv : 32 ≤ vSlot ∧ vSlot < 294) (ha : 32 ≤ aSlot ∧ aSlot < 294) :
    (hPackLoadOptTag m dst vSlot aSlot).AllSlotsLt (2 ^ w) := by
  refine hIfZero_allSlotsLt w _ _ _ h32 (by simp [HExpr.depth]) (packVIn h294 ha.1 ha.2)
    (hAssign_allSlotsLt w dst _ (packSLt h294 hd.2) h32 (by simp [HExpr.depth]) trivial) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dst _ (packSLt h294 hd.2) h32 (by simp [HExpr.depth])
      ⟨packVIn h294 ha.1 ha.2, trivial⟩
  · exact hPackSetEntry_allSlotsLt w h32 h294 m dst vSlot dst hd hv hd
  · exact hAssign_allSlotsLt w dst _ (packSLt h294 hd.2) h32
      (by simp [ePackExtractTag, HExpr.depth])
      ⟨⟨⟨packVIn h294 hd.1 hd.2, trivial⟩, trivial⟩, trivial⟩

private lemma hPackZeroMark_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (K : ℕ) : (hPackZeroMark K).AllSlotsLt (2 ^ w) :=
  hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial
    (hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩ trivial)

private lemma hPackScanMinZero_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (K : ℕ) : (hPackScanMinZero K).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp1 _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth]) trivial
  · refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
      (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp2 _ (packSLt h294 (by decide)) h32
        (by simp [HExpr.depth]) ⟨trivial, packVIn h294 (by decide) (by decide)⟩
    · exact hIfZero_allSlotsLt w _ _ .nop h32 (by simp [HExpr.depth])
        ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
        (hAssign_allSlotsLt w dvTmp1 _ (packSLt h294 (by decide)) h32
          (by simp [HExpr.depth]) (packVIn h294 (by decide) (by decide))) trivial

private lemma hPackMarkColSide_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (off : ℕ) : (hPackMarkColSide off).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp2 _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth]) ⟨packVIn h294 (by decide) (by decide), trivial⟩
  · exact hIfZero_allSlotsLt w _ .nop _ h32 (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩ trivial
      (hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
        ⟨packVIn h294 (by decide) (by decide),
          ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩ trivial)

private lemma hPackMarkCol_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkCol m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hPackSetEntry_allSlotsLt w h32 h294 m dvTmp1 dvI dvJ
      (by decide) (by decide) (by decide)
  · exact hPackMarkColSide_allSlotsLt w h32 h294 0
  · exact hPackMarkColSide_allSlotsLt w h32 h294 3

/-- All slots referenced by `hBuildCanonCol m` are strictly below `2 ^ w`. -/
lemma hBuildCanonCol_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (m : ℕ) :
    (hBuildCanonCol m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial
    (packVIn h294 (by decide) (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hPackZeroMark_allSlotsLt w h32 h294 _
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (packVIn h294 (by decide) (by decide)) trivial
  · exact hPackMarkCol_allSlotsLt w h32 h294 m
  · exact hPackScanMinZero_allSlotsLt w h32 h294 _
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      (packVIn h294 (by decide) (by decide))

private lemma hPackMarkPhiSelfInner_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkPhiSelfInner m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvQ dvQBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hPackSetEntry_allSlotsLt w h32 h294 m dvTmp4 dvI dvQ
      (by decide) (by decide) (by decide)
  · exact hAssign_allSlotsLt w dvTmp4 _ (packSLt h294 (by decide)) h32
      (by simp [ePackExtractTag, HExpr.depth])
      ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide),
        ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩ trivial
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide),
        ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩ trivial

private lemma hPackMarkPhiSelf_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkPhiSelf m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hPackSetEntry_allSlotsLt w h32 h294 m dvTmp1 dvI dvJ
      (by decide) (by decide) (by decide)
  · exact hAssign_allSlotsLt w dvTmp2 _ (packSLt h294 (by decide)) h32
      (by simp [ePackExtractTag, HExpr.depth])
      ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩
  · exact hAssign_allSlotsLt w dvTmp3 _ (packSLt h294 (by decide)) h32
      (by simp [ePackExtractTag, HExpr.depth])
      ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩
  · exact hPackMarkPhiSelfInner_allSlotsLt w h32 h294 m

private lemma hPackMarkPhiPairInner_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkPhiPairInner m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvE dvEBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hPackLoadOptTag_allSlotsLt w h32 h294 m dvTmp5 dvTmp2 dvE
      (by decide) (by decide) (by decide)
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide),
        ⟨⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩,
          packVIn h294 (by decide) (by decide)⟩⟩ trivial

private lemma hPackMarkPhiPair_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkPhiPair m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvQ dvQBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hPackLoadOptTag_allSlotsLt w h32 h294 m dvTmp4 dvI dvQ
      (by decide) (by decide) (by decide)
  · exact hPackMarkPhiPairInner_allSlotsLt w h32 h294 m

private lemma hPackMarkPhiNbr_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m nbrOff displOff : ℕ) : (hPackMarkPhiNbr m nbrOff displOff).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hAssign_allSlotsLt w dvTmp2 _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth]) ⟨packVIn h294 (by decide) (by decide), trivial⟩
  · refine hIfZero_allSlotsLt w _ .nop _ h32 (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩ trivial ?_
    refine hAllSlotsLt_mSeqList _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hAssign_allSlotsLt w dvTmp3 _ (packSLt h294 (by decide)) h32
        (by simp [ePackExtractTag, HExpr.depth])
        ⟨⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩,
          ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩⟩
    · exact hPackMarkPhiPair_allSlotsLt w h32 h294 m

private lemma hPackMarkPhiNbrs_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m : ℕ) : (hPackMarkPhiNbrs m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvJ dvJBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hPackSetEntry_allSlotsLt w h32 h294 m dvTmp1 dvI dvJ
      (by decide) (by decide) (by decide)
  · exact hPackMarkPhiNbr_allSlotsLt w h32 h294 m 0 2
  · exact hPackMarkPhiNbr_allSlotsLt w h32 h294 m 3 5

/-- All slots referenced by `hBuildCanonPhi m` are strictly below `2 ^ w`. -/
lemma hBuildCanonPhi_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (m : ℕ) :
    (hBuildCanonPhi m).AllSlotsLt (2 ^ w) := by
  refine hForRange_allSlotsLt w dvI dvIBnd _ _ _ h32
    (packVIn h294 (by decide) (by decide)) (packSLt h294 (by decide))
    (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial
    (packVIn h294 (by decide) (by decide)) ?_
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hPackZeroMark_allSlotsLt w h32 h294 _
  · exact hPackMarkPhiSelf_allSlotsLt w h32 h294 m
  · exact hPackMarkPhiNbrs_allSlotsLt w h32 h294 m
  · exact hPackScanMinZero_allSlotsLt w h32 h294 _
  · exact hStore_allSlotsLt w _ _ h32 (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      (packVIn h294 (by decide) (by decide))

/-- All slots referenced by `hBuildPackColor m` are strictly below `2 ^ w`. -/
lemma hBuildPackColor_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (m : ℕ) :
    (hBuildPackColor m).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvColArrPtr _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth]) (packVIn h294 (by decide) (by decide))
  · exact hAssign_allSlotsLt w dvPhiArrPtr _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
  · exact hAssign_allSlotsLt w dvP0 _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
  · exact hAssign_allSlotsLt w dvHeap _ (packSLt h294 (by decide)) h32
      (by simp [HExpr.depth]) ⟨packVIn h294 (by decide) (by decide), trivial⟩
  · exact hBuildCanonCol_allSlotsLt w h32 h294 m
  · exact hBuildCanonPhi_allSlotsLt w h32 h294 m

private lemma hPackSetEntry_maxConst {Bnd : ℕ} (m dst ixSlot hSlot : ℕ)
    (hm : m < Bnd) (h2 : 2 < Bnd) :
    (hPackSetEntry m dst ixSlot hSlot).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp only [hAssign_maxConst, HExpr.maxConst] <;> omega

private lemma hPackLoadOptTag_maxConst {Bnd : ℕ} (m dst vSlot aSlot : ℕ)
    (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackLoadOptTag m dst vSlot aSlot).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hsh := packColor_shift_lt_lanePackJ m
  simp only [hPackLoadOptTag, hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst]
  have helse : (mSeqList
      [ hAssign dst (eSub (eV aSlot) (eC 1)),
        hPackSetEntry m dst vSlot dst,
        hAssign dst (ePackExtractTag m (eLoad (eAdd (eV dst) (eC 2)))) ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst]; omega
    · exact hPackSetEntry_maxConst m dst vSlot dst (by omega) (by omega)
    · simp only [hAssign_maxConst, ePackExtractTag, HExpr.maxConst]; omega
  omega

private lemma hPackZeroMark_maxConst {Bnd : ℕ} (K : ℕ) (hK : K < Bnd) (h1 : 1 < Bnd) :
    (hPackZeroMark K).maxConst < Bnd := by
  simp only [hPackZeroMark, hForRange_maxConst, hStore_maxConst, HExpr.maxConst]
  omega

private lemma hPackScanMinZero_maxConst {Bnd : ℕ} (K : ℕ) (hK : K < Bnd) (h1 : 1 < Bnd) :
    (hPackScanMinZero K).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hForRange_maxConst, HExpr.maxConst]
    have hb : (mSeqList
        [ hAssign dvTmp2 (eSub (eC (K - 1)) (eV dvJ)),
          hIfZero (eLoad (eAdd (eV dvP0) (eV dvTmp2)))
            (hAssign dvTmp1 (eV dvTmp2)) .nop ]).maxConst < Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [hAssign_maxConst, HExpr.maxConst]; omega
      · simp only [hIfZero_maxConst, hAssign_maxConst, MemStmt.maxConst, HExpr.maxConst]; omega
    omega

private lemma hPackMarkColSide_maxConst {Bnd : ℕ} (off : ℕ) (ho : off < Bnd) (h1 : 1 < Bnd) :
    (hPackMarkColSide off).maxConst < Bnd := by
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hIfZero_maxConst, hStore_maxConst, MemStmt.maxConst, HExpr.maxConst]; omega

private lemma hPackMarkCol_maxConst {Bnd : ℕ} (m : ℕ) (hK : 2 ^ (m + 2) < Bnd) :
    (hPackMarkCol m).maxConst < Bnd := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  simp only [hPackMarkCol, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hPackMarkColSide 0,
        hPackMarkColSide 3 ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hPackSetEntry_maxConst m _ _ _ (by omega) (by omega)
    · exact hPackMarkColSide_maxConst 0 (by omega) (by omega)
    · exact hPackMarkColSide_maxConst 3 (by omega) (by omega)
  omega

/-- Every literal constant in `hBuildCanonCol m` is strictly below `Bnd` when
`2 ^ (m + 2) < Bnd`. -/
lemma hBuildCanonCol_maxConst {Bnd : ℕ} (m : ℕ) (hK : 2 ^ (m + 2) < Bnd) :
    (hBuildCanonCol m).maxConst < Bnd := by
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hBuildCanonCol, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackZeroMark (2 ^ (m + 2)),
        hStore (eV dvP0) (eC 1),
        hPackMarkCol m,
        hPackScanMinZero (2 ^ (m + 2)),
        hStore (eAdd (eV dvColArrPtr) (eV dvI)) (eV dvTmp1) ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hPackZeroMark_maxConst _ hK (by omega)
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
    · exact hPackMarkCol_maxConst m hK
    · exact hPackScanMinZero_maxConst _ hK (by omega)
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
  omega

private lemma hPackMarkPhiSelfInner_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackMarkPhiSelfInner m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hsh := packColor_shift_lt_lanePackJ m
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hPackMarkPhiSelfInner, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackSetEntry m dvTmp4 dvI dvQ,
        hAssign dvTmp4 (ePackExtractTag m (eLoad (eAdd (eV dvTmp4) (eC 2)))),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp2) (eV dvTmp4))) (eC 1),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp3) (eV dvTmp4))) (eC 1) ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hPackSetEntry_maxConst m _ _ _ (by omega) (by omega)
    · simp only [hAssign_maxConst, ePackExtractTag, HExpr.maxConst]; omega
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
  omega

private lemma hPackMarkPhiSelf_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackMarkPhiSelf m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hsh := packColor_shift_lt_lanePackJ m
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hPackMarkPhiSelf, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hAssign dvTmp2 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 2)))),
        hAssign dvTmp3 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 5)))),
        hPackMarkPhiSelfInner m ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hPackSetEntry_maxConst m _ _ _ (by omega) (by omega)
    · simp only [hAssign_maxConst, ePackExtractTag, HExpr.maxConst]; omega
    · simp only [hAssign_maxConst, ePackExtractTag, HExpr.maxConst]; omega
    · exact hPackMarkPhiSelfInner_maxConst m hJ
  omega

private lemma hPackMarkPhiPairInner_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackMarkPhiPairInner m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hPackMarkPhiPairInner, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackLoadOptTag m dvTmp5 dvTmp2 dvE,
        hStore (eAdd (eV dvP0)
          (eXor (eXor (eV dvTmp3) (eV dvTmp4)) (eV dvTmp5))) (eC 1) ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hPackLoadOptTag_maxConst m _ _ _ hJ
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
  omega

private lemma hPackMarkPhiPair_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackMarkPhiPair m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hPackMarkPhiPair, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackLoadOptTag m dvTmp4 dvI dvQ,
        hPackMarkPhiPairInner m ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hPackLoadOptTag_maxConst m _ _ _ hJ
    · exact hPackMarkPhiPairInner_maxConst m hJ
  omega

private lemma hPackMarkPhiNbr_maxConst {Bnd : ℕ} (m nbrOff displOff : ℕ)
    (hJ : lanePackJ (2 ^ m) < Bnd) (hn : nbrOff < Bnd) (hd : displOff < Bnd) :
    (hPackMarkPhiNbr m nbrOff displOff).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hsh := packColor_shift_lt_lanePackJ m
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hIfZero_maxConst, MemStmt.maxConst, HExpr.maxConst]
    have helse : (mSeqList
        [ hAssign dvTmp3 (eXor (eLoad (eAdd (eV dvPhiArrPtr) (eV dvTmp2)))
            (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC displOff))))),
          hPackMarkPhiPair m ]).maxConst < Bnd := by
      refine mSeqList_maxConst_lt _ (by omega) fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [hAssign_maxConst, ePackExtractTag, HExpr.maxConst]; omega
      · exact hPackMarkPhiPair_maxConst m hJ
    omega

private lemma hPackMarkPhiNbrs_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hPackMarkPhiNbrs m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hsh := packColor_shift_lt_lanePackJ m
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  simp only [hPackMarkPhiNbrs, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hPackMarkPhiNbr m 0 2,
        hPackMarkPhiNbr m 3 5 ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hPackSetEntry_maxConst m _ _ _ (by omega) (by omega)
    · exact hPackMarkPhiNbr_maxConst m 0 2 hJ (by omega) (by omega)
    · exact hPackMarkPhiNbr_maxConst m 3 5 hJ (by omega) (by omega)
  omega

/-- Every literal constant in `hBuildCanonPhi m` is strictly below `Bnd` when
`lanePackJ (2 ^ m) < Bnd`. -/
lemma hBuildCanonPhi_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildCanonPhi m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  simp only [hBuildCanonPhi, hForRange_maxConst, HExpr.maxConst]
  have hb : (mSeqList
      [ hPackZeroMark (lanePackJ (2 ^ m)),
        hPackMarkPhiSelf m,
        hPackMarkPhiNbrs m,
        hPackScanMinZero (lanePackJ (2 ^ m)),
        hStore (eAdd (eV dvPhiArrPtr) (eV dvI)) (eV dvTmp1) ]).maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hPackZeroMark_maxConst _ hJ (by omega)
    · exact hPackMarkPhiSelf_maxConst m hJ
    · exact hPackMarkPhiNbrs_maxConst m hJ
    · exact hPackScanMinZero_maxConst _ hJ (by omega)
    · simp only [hStore_maxConst, HExpr.maxConst]; omega
  omega

/-- Every literal constant in `hBuildPackColor m` is strictly below `Bnd` when
`lanePackJ (2 ^ m) < Bnd`. -/
lemma hBuildPackColor_maxConst {Bnd : ℕ} (m : ℕ) (hJ : lanePackJ (2 ^ m) < Bnd) :
    (hBuildPackColor m).maxConst < Bnd := by
  have h12 := packColor_twelve_lt_lanePackJ m
  have hK := lt_trans (packColor_two_pow_add_two_lt_lanePackJ m) hJ
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hBuildCanonCol_maxConst m hK
  · exact hBuildCanonPhi_maxConst m hJ

private lemma hPackSetEntry_noStoreOut (m dst ixSlot hSlot : ℕ) :
    (hPackSetEntry m dst ixSlot hSlot).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact hAssign_noStoreOut _ _

private lemma hPackLoadOptTag_noStoreOut (m dst vSlot aSlot : ℕ) :
    (hPackLoadOptTag m dst vSlot aSlot).NoStoreOut = true :=
  hIfZero_noStoreOut _ (hAssign_noStoreOut _ _)
    (MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hPackSetEntry_noStoreOut _ _ _ _
      · exact hAssign_noStoreOut _ _)

private lemma hPackZeroMark_noStoreOut (K : ℕ) : (hPackZeroMark K).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (hStore_noStoreOut _ _)

private lemma hPackScanMinZero_noStoreOut (K : ℕ) : (hPackScanMinZero K).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) rfl)

private lemma hPackMarkColSide_noStoreOut (off : ℕ) : (hPackMarkColSide off).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hIfZero_noStoreOut _ rfl (hStore_noStoreOut _ _)

private lemma hPackMarkCol_noStoreOut (m : ℕ) : (hPackMarkCol m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hPackSetEntry_noStoreOut _ _ _ _
    · exact hPackMarkColSide_noStoreOut 0
    · exact hPackMarkColSide_noStoreOut 3)

/-- `hBuildCanonCol m` never writes to `outMem`. -/
lemma hBuildCanonCol_noStoreOut (m : ℕ) : (hBuildCanonCol m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hPackZeroMark_noStoreOut _
    · exact hStore_noStoreOut _ _
    · exact hPackMarkCol_noStoreOut m
    · exact hPackScanMinZero_noStoreOut _
    · exact hStore_noStoreOut _ _)

private lemma hPackMarkPhiSelfInner_noStoreOut (m : ℕ) :
    (hPackMarkPhiSelfInner m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hPackSetEntry_noStoreOut _ _ _ _
    · exact hAssign_noStoreOut _ _
    · exact hStore_noStoreOut _ _
    · exact hStore_noStoreOut _ _)

private lemma hPackMarkPhiSelf_noStoreOut (m : ℕ) : (hPackMarkPhiSelf m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hPackSetEntry_noStoreOut _ _ _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hPackMarkPhiSelfInner_noStoreOut m)

private lemma hPackMarkPhiPairInner_noStoreOut (m : ℕ) :
    (hPackMarkPhiPairInner m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hPackLoadOptTag_noStoreOut _ _ _ _
    · exact hStore_noStoreOut _ _)

private lemma hPackMarkPhiPair_noStoreOut (m : ℕ) : (hPackMarkPhiPair m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hPackLoadOptTag_noStoreOut _ _ _ _
    · exact hPackMarkPhiPairInner_noStoreOut m)

private lemma hPackMarkPhiNbr_noStoreOut (m nbrOff displOff : ℕ) :
    (hPackMarkPhiNbr m nbrOff displOff).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hIfZero_noStoreOut _ rfl (MemStmt.noStoreOut_mSeqList _ fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hAssign_noStoreOut _ _
        · exact hPackMarkPhiPair_noStoreOut m)

private lemma hPackMarkPhiNbrs_noStoreOut (m : ℕ) : (hPackMarkPhiNbrs m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hPackSetEntry_noStoreOut _ _ _ _
    · exact hPackMarkPhiNbr_noStoreOut m 0 2
    · exact hPackMarkPhiNbr_noStoreOut m 3 5)

/-- `hBuildCanonPhi m` never writes to `outMem`. -/
lemma hBuildCanonPhi_noStoreOut (m : ℕ) : (hBuildCanonPhi m).NoStoreOut = true :=
  hForRange_noStoreOut _ _ _ _ (MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hPackZeroMark_noStoreOut _
    · exact hPackMarkPhiSelf_noStoreOut m
    · exact hPackMarkPhiNbrs_noStoreOut m
    · exact hPackScanMinZero_noStoreOut _
    · exact hStore_noStoreOut _ _)

/-- `hBuildPackColor m` never writes to `outMem`. -/
lemma hBuildPackColor_noStoreOut (m : ℕ) : (hBuildPackColor m).NoStoreOut = true :=
  MemStmt.noStoreOut_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hAssign_noStoreOut _ _
    · exact hBuildCanonCol_noStoreOut m
    · exact hBuildCanonPhi_noStoreOut m

/-! ### §5: Reusable Loop and Primitive Semantics -/

private lemma packRem2 {r0 r1 r2 c1 c2 c : ℕ}
    (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (hc : c1 + c2 ≤ c) : r0 - c ≤ r2 := by omega

private lemma packRem3 {r0 r1 r2 r3 c1 c2 c3 c : ℕ}
    (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3)
    (hc : c1 + c2 + c3 ≤ c) : r0 - c ≤ r3 := by omega

private lemma packRem4 {r0 r1 r2 r3 r4 c1 c2 c3 c4 c : ℕ}
    (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4)
    (hc : c1 + c2 + c3 + c4 ≤ c) : r0 - c ≤ r4 := by omega

private lemma packRem5 {r0 r1 r2 r3 r4 r5 c1 c2 c3 c4 c5 c : ℕ}
    (h1 : r0 - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4)
    (h5 : r4 - c5 ≤ r5) (hc : c1 + c2 + c3 + c4 + c5 ≤ c) : r0 - c ≤ r5 := by omega

private lemma hPackForZero_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 2 ^ w) (hbnd : 32 ≤ bnd ∧ bnd < 2 ^ w)
    (hne : idx ≠ bnd) (hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ)
    (hns : sBody.NoStoreOut = true) (hhi_d : hiE.depth ≤ 32)
    (hhi_v : hiE.VarsIn 32 (2 ^ w)) (hhi_c : hExprCost w hiE ≤ 24)
    (wm om : ℕ → ℕ) (rem hi : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idx → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k wm₁ wm₂, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm₁ a = wm₂ a) →
      P k wm₁ → P k wm₂)
    (hP_init : P 0 wm)
    (hStep : ∀ k wm' om' rem', k < hi → wm' idx = k → wm' bnd = hi → P k wm' →
      (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = hi ∧ P (k + 1) wm1)
    (hrem : hi * (stepCost + 174) + 126 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) hiE sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (hi * (stepCost + 174) + 126) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      P hi wm' := by
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ hi ∧ wm' idx = hi - n ∧ wm' bnd = hi ∧ P (hi - n) wm'
  have hInv_fr : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂ := by
    intro n wm₁ wm₂ heq ⟨hn, hi1, hb1, hP⟩
    exact ⟨hn, (heq idx hidx.1).symm.trans hi1, (heq bnd hbnd.1).symm.trans hb1,
      hP_fr (hi - n) wm₁ wm₂ (fun a ha _ _ => heq a ha) hP⟩
  have hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
      Function.update (Function.update wm idx 0) bnd hi a) → Inv (hi - 0) wm2 := by
    intro wm2 heq
    rw [Nat.sub_zero]
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · rw [heq idx hidx.1, Function.update_of_ne hne, Function.update_self, Nat.sub_self]
    · rw [heq bnd hbnd.1, Function.update_self]
    · rw [Nat.sub_self]
      refine hP_fr 0 wm wm2 (fun a ha hai hab => ?_) hP_init
      rw [heq a ha, Function.update_of_ne hab, Function.update_of_ne hai]
  have hInv_lo : ∀ n wm', Inv n wm' →
      wm' bnd = hi ∧ wm' idx = hi - n ∧ (0 < n → wm' idx < hi) :=
    fun n wm' ⟨hn, hi1, hb1, _⟩ => ⟨hb1, hi1, fun hpos => by omega⟩
  have hStep' : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepCost ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = wm' idx ∧ wm1 bnd = wm' bnd ∧
        Inv (n - 1) (Function.update wm1 idx (wm' idx + 1)) := by
    intro n wm' om' rem' hpos ⟨hn, hi1, hb1, hP⟩ hwm' hrem'
    obtain ⟨wm1, rem1, hev, hr, hwi, hwb, hP1⟩ :=
      hStep (hi - n) wm' om' rem' (by omega) hi1 hb1 hP hwm' hrem'
    have hsucc : hi - (n - 1) = hi - n + 1 := by omega
    refine ⟨wm1, om', rem1, hev, hr, hwi.trans hi1.symm, hwb.trans hb1.symm,
      by omega, ?_, ?_, ?_⟩
    · rw [Function.update_self, hi1, hsucc]
    · rw [Function.update_of_ne hne.symm, hwb]
    · rw [hsucc]
      exact hP_fr _ wm1 _ (fun a _ hai _ => (Function.update_of_ne hai _ _).symm) hP1
  have hcost : (hExprCost w (eC 0) + 24) + (hExprCost w hiE + 24) +
      ((hi - 0) * (stepCost + 174) + 36) ≤ hi * (stepCost + 174) + 126 := by
    rw [Nat.sub_zero]
    dsimp only [hExprCost]
    omega
  obtain ⟨wm', om', rem', hev, hrem', hIF⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc)
      hw idx bnd hidx hbnd hne (eC 0) hiE sBody stepCost
      (by simp [HExpr.depth]) hhi_d trivial hhi_v wm om rem 0 hi hwm trivial
      (evalHExpr_const (Nat.two_pow_pos w)) hhi_ev (Nat.zero_le _) hhi_w
      Inv hInv_fr hInv_init hInv_lo hStep' (le_trans hcost hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq hw hns hev
  rw [hom] at hev
  have hwm' := (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem' hev hwm).2
  have hPfin : P hi wm' := by
    have h := hIF.2.2.2
    rwa [Nat.sub_zero] at h
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hrem', hwm', hPfin⟩

private lemma hPackForZeroConst {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd : ℕ) (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : 32 ≤ bnd ∧ bnd < 294)
    (hne : idx ≠ bnd) (hi : ℕ) (sBody : MemStmt) (stepCost : ℕ)
    (hns : sBody.NoStoreOut = true)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hhi_w : hi < 2 ^ w)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k wm₁ wm₂, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → wm₁ a = wm₂ a) →
      P k wm₁ → P k wm₂)
    (hP_init : P 0 wm)
    (hStep : ∀ k wm' om' rem', k < hi → wm' idx = k → wm' bnd = hi → P k wm' →
      (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om', rem1) ∧
        rem' - stepCost ≤ rem1 ∧ wm1 idx = k ∧ wm1 bnd = hi ∧ P (k + 1) wm1)
    (hrem : hi * (stepCost + 174) + 126 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hForRange idx bnd (eC 0) (eC hi) sBody) wm om rem =
        some (wm', om, rem') ∧
      rem - (hi * (stepCost + 174) + 126) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      P hi wm' := by
  have h294 : 294 ≤ 2 ^ w := le_trans (by decide) (pack_512_le hw)
  exact hPackForZero_run (by omega) idx bnd (packVIn h294 hidx.1 hidx.2)
    (packVIn h294 hbnd.1 hbnd.2) hne (eC hi) sBody stepCost hns (by simp [HExpr.depth])
    trivial (by dsimp [hExprCost]; omega) wm om rem hi hwm hhi_w
    (fun _ _ => ⟨trivial, evalHExpr_const hhi_w⟩) P hP_fr hP_init hStep hrem

private lemma evalHExpr_ePackExtractTag {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ}
    {m v : ℕ} {e : HExpr} (hJ : lanePackJ (2 ^ m) < 2 ^ w)
    (he : evalHExpr w R A Dc wm e = some v) (hv : v < 2 ^ w) :
    evalHExpr w R A Dc wm (ePackExtractTag m e) = some (packTagOfDispl m v) := by
  have hsh_w : 2 * m + 2 < w := packColor_shift_lt_w hJ
  have hsh_lt : 2 * m + 2 < 2 ^ w := lt_trans hsh_w Nat.lt_two_pow_self
  have hmask_lt : lanePackJ (2 ^ m) - 1 < 2 ^ w := by omega
  exact evalHExpr_band (evalHExpr_shr he (evalHExpr_const hsh_lt) hsh_w hv)
    (evalHExpr_const hmask_lt)

private lemma evalHExpr_var_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ}
    (h : wm s = v) : evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr_var, h]

private lemma evalMemStmt_hPackSetEntry {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {m dst ixSlot hSlot graphP nX ix h : ℕ}
    (hdst : 32 ≤ dst ∧ dst < 294) (hdst_g : dst ≠ dvCurGraph)
    (hixS : 32 ≤ ixSlot ∧ ixSlot < 294) (hhS : 32 ≤ hSlot ∧ hSlot < 294)
    (hm_w : m < w) (hix : ix < nX) (hh : h < 2 ^ m)
    (hGp_w : graphP + 6 * (nX * 2 ^ m) < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hI : wm ixSlot = ix) (hH : wm hSlot = h)
    (hrem : 500 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackSetEntry m dst ixSlot hSlot) wm om rem =
        some (wm', om, rem') ∧
      rem - 500 ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = graphP + 6 * (ix * 2 ^ m + h) ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have ht_lt : ix * 2 ^ m + h < nX * 2 ^ m := packEntry_idx_lt hix hh
  have hm_lt : m < 2 ^ w := lt_trans hm_w Nat.lt_two_pow_self
  have he_shl : evalHExpr w R A Dc wm (eShl (eV ixSlot) (eC m)) = some (ix * 2 ^ m) :=
    hEvalHExpr_shl (evalHExpr_var_eq hI) (evalHExpr_const hm_lt) hm_w (by omega)
  have he1 : evalHExpr w R A Dc wm (eAdd (eShl (eV ixSlot) (eC m)) (eV hSlot)) =
      some (ix * 2 ^ m + h) :=
    evalHExpr_add he_shl (evalHExpr_var_eq hH) (by omega)
  obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dst) (e := eAdd (eShl (eV ixSlot) (eC m)) (eV hSlot))
      (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
      ⟨⟨packVIn h294 hixS.1 hixS.2, trivial⟩, packVIn h294 hhS.1 hhS.2⟩
      hwm ⟨⟨trivial, trivial⟩, trivial⟩ he1 (by dsimp [hExprCost]; omega)
  have hG1 : wm1 dvCurGraph = graphP :=
    (hfr1 dvCurGraph (by decide) hdst_g.symm).trans hG
  set t := ix * 2 ^ m + h
  have hs2 : evalHExpr w R A Dc wm1 (eShl (eV dst) (eC 2)) = some (t * 2 ^ 2) :=
    hEvalHExpr_shl (evalHExpr_var_eq hv1) (evalHExpr_const (by omega)) (by omega) (by omega)
  have hs1 : evalHExpr w R A Dc wm1 (eShl (eV dst) (eC 1)) = some (t * 2 ^ 1) :=
    hEvalHExpr_shl (evalHExpr_var_eq hv1) (evalHExpr_const (by omega)) (by omega) (by omega)
  have h6 : t * 2 ^ 2 + t * 2 ^ 1 = 6 * t := by ring
  have hadd6 : evalHExpr w R A Dc wm1
      (eAdd (eShl (eV dst) (eC 2)) (eShl (eV dst) (eC 1))) = some (6 * t) := by
    rw [← h6]; exact evalHExpr_add hs2 hs1 (by omega)
  have he2 : evalHExpr w R A Dc wm1
      (eAdd (eV dvCurGraph) (eAdd (eShl (eV dst) (eC 2)) (eShl (eV dst) (eC 1)))) =
      some (graphP + 6 * t) :=
    evalHExpr_add (evalHExpr_var_eq hG1) hadd6 (by omega)
  obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dst)
      (e := eAdd (eV dvCurGraph) (eAdd (eShl (eV dst) (eC 2)) (eShl (eV dst) (eC 1))))
      (om := om) (rem := rem1) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide),
        ⟨⟨packVIn h294 hdst.1 hdst.2, trivial⟩, ⟨packVIn h294 hdst.1 hdst.2, trivial⟩⟩⟩
      hwm1 ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩ he2
      (by dsimp [hExprCost] at hr1 ⊢; omega)
  refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 hev2, ?_, hwm2, hv2,
    fun x hx hne => (hfr2 x hx hne).trans (hfr1 x hx hne)⟩
  dsimp only [hExprCost] at hr1 hr2
  rw [Nat.sub_le_iff_le_add] at hr1 hr2 ⊢
  linarith

private lemma evalMemStmt_hPackLoadOptTag {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m dst vSlot aSlot graphP a : ℕ} (hd : cf.G.d = 2 ^ m)
    (hdst : 32 ≤ dst ∧ dst < 294) (hdst_g : dst ≠ dvCurGraph) (hdst_v : dst ≠ vSlot)
    (hvS : 32 ≤ vSlot ∧ vSlot < 294) (haS : 32 ≤ aSlot ∧ aSlot < 294)
    (hJ : lanePackJ (2 ^ m) < 2 ^ w) (hGp300 : 300 ≤ graphP)
    (hGp_w : graphP + 6 * (cf.nX * cf.G.d) < 2 ^ w)
    (v : Fin cf.nX) (ha : a < 2 ^ m + 1)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ x, wm x < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hV : wm vSlot = v.val) (hA : wm aSlot = a) (hrem : 1000 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackLoadOptTag m dst vSlot aSlot) wm om rem =
        some (wm', om, rem') ∧
      rem - 1000 ≤ rem' ∧
      (∀ x, wm' x < 2 ^ w) ∧
      wm' dst = packOptTagNat cf m v a ∧
      (∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  obtain ⟨wm0, rem0, hif, hr0, hwm0, hfr0⟩ :=
    hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (e := eV aSlot)
      (sThen := hAssign dst (eC 0))
      (sElse := mSeqList
        [ hAssign dst (eSub (eV aSlot) (eC 1)),
          hPackSetEntry m dst vSlot dst,
          hAssign dst (ePackExtractTag m (eLoad (eAdd (eV dst) (eC 2)))) ])
      (om := om) (rem := rem) (by simp [HExpr.depth]) (packVIn h294 haS.1 haS.2)
      hwm trivial (evalHExpr_var_eq hA) (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr0
  by_cases ha0 : a = 0
  · rw [if_pos ha0] at hif
    obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
        (dst := dst) (e := eC 0) (om := om) (rem := rem0) (by omega)
        (by simp [HExpr.depth]) trivial hwm0 trivial (evalHExpr_const (by omega))
        (by dsimp [hExprCost]; omega)
    dsimp only [hExprCost] at hr1
    refine ⟨wm1, rem1, hif.trans hev1, by omega, hwm1, ?_,
      fun x hx hne => (hfr1 x hx hne).trans (hfr0 x hx)⟩
    rw [hv1, ha0, packOptTagNat_zero]
  · rw [if_neg ha0] at hif
    have hA0 : wm0 aSlot = a := (hfr0 aSlot haS.1).trans hA
    have ha_w : a < 2 ^ w := hA ▸ hwm aSlot
    have he_sub : evalHExpr w R A Dc wm0 (eSub (eV aSlot) (eC 1)) = some (a - 1) :=
      evalHExpr_sub (evalHExpr_var_eq hA0) (evalHExpr_const (by omega)) ha_w (by omega) (by omega)
    obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
        (dst := dst) (e := eSub (eV aSlot) (eC 1)) (om := om) (rem := rem0) (by omega)
        (by simp [HExpr.depth]) ⟨packVIn h294 haS.1 haS.2, trivial⟩ hwm0 ⟨trivial, trivial⟩
        he_sub (by dsimp [hExprCost]; omega)
    dsimp only [hExprCost] at hr1
    have hG1 : wm1 dvCurGraph = graphP :=
      (hfr1 dvCurGraph (by decide) hdst_g.symm).trans ((hfr0 dvCurGraph (by decide)).trans hG)
    have hV1 : wm1 vSlot = v.val :=
      (hfr1 vSlot hvS.1 hdst_v.symm).trans ((hfr0 vSlot hvS.1).trans hV)
    have hsh_w := packColor_shift_lt_w hJ
    obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
      evalMemStmt_hPackSetEntry (R := R) (A := A) (u := u) (Dc := Dc)
        hw hdst hdst_g hvS hdst (by omega) v.isLt
        (by omega : a - 1 < 2 ^ m) (by rwa [← hd]) wm1 om rem1 hwm1 hG1 hV1 hv1 (by omega)
    let hf : Fin cf.G.d := ⟨a - 1, by omega⟩
    have hidx_lt : v.val * cf.G.d + hf.val < cf.nX * cf.G.d := packEntry_idx_lt v.isLt hf.isLt
    set entry := graphP + 6 * (v.val * 2 ^ m + (a - 1))
    have hent_eq : entry = graphP + 6 * (v.val * cf.G.d + hf.val) := by
      dsimp only [entry, hf]; rw [hd]
    have haddr_ev : evalHExpr w R A Dc wm2 (eAdd (eV dst) (eC 2)) = some (entry + 2) :=
      evalHExpr_add (evalHExpr_var_eq hv2) (evalHExpr_const (by omega)) (by omega)
    have hload_ev : evalHExpr w R A Dc wm2 (eLoad (eAdd (eV dst) (eC 2))) =
        some (wm2 (entry + 2)) := evalHExpr_load haddr_ev
    have htag_ev := evalHExpr_ePackExtractTag hJ hload_ev (hwm2 (entry + 2))
    obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
        (dst := dst) (e := ePackExtractTag m (eLoad (eAdd (eV dst) (eC 2))))
        (om := om) (rem := rem2) (by omega) (by simp [ePackExtractTag, HExpr.depth])
        ⟨⟨⟨packVIn h294 hdst.1 hdst.2, trivial⟩, trivial⟩, trivial⟩ hwm2
        ⟨⟨⟨⟨trivial, trivial⟩, entry + 2, haddr_ev, by omega⟩, trivial⟩, trivial⟩
        htag_ev (by dsimp [ePackExtractTag, hExprCost]; omega)
    dsimp only [ePackExtractTag, hExprCost] at hr3
    have hmem2 : wm2 (entry + 2) = wm (entry + 2) :=
      (hfr2 _ (by omega) (by omega)).trans
        ((hfr1 _ (by omega) (by omega)).trans (hfr0 _ (by omega)))
    have hdisp : wm (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX v, hf))).val := by
      rw [hent_eq]; exact (hTbl v hf).2.2.1
    have hseq := hMemStmt_seq_eq (by omega) hwm0 hev1
      (hMemStmt_seq_eq (by omega) hwm1 hev2 hev3)
    refine ⟨wm3, rem3, hif.trans hseq, packRem4 hr0 hr1 hr2 hr3 (by norm_num), hwm3, ?_,
      fun x hx hne =>
      (hfr3 x hx hne).trans ((hfr2 x hx hne).trans ((hfr1 x hx hne).trans (hfr0 x hx)))⟩
    rw [hv3, hmem2, hdisp]
    have ha_eq : a = hf.val + 1 := by dsimp only [hf]; omega
    conv_rhs => rw [ha_eq]
    rw [packOptTagNat_succ]
    rfl

private lemma evalMemStmt_hPackZeroMark {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (K markPtr : ℕ) (hM300 : 300 ≤ markPtr) (hMK_w : markPtr + K < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hP0 : wm dvP0 = markPtr)
    (hrem : packZeroCost K ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackZeroMark K) wm om rem = some (wm', om, rem') ∧
      rem - packZeroCost K ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < K → wm' (markPtr + c) = 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd] → (x < markPtr ∨ markPtr + K ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < k → wm' (markPtr + c) = 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd] → (x < markPtr ∨ markPtr + K ≤ x) → wm' x = wm x)
  have hcost : K * (150 + 174) + 126 ≤ packZeroCost K := by
    dsimp only [packZeroCost]; omega
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvJ dvJBnd (by decide) (by decide) (by decide) K
      (hStore (eAdd (eV dvP0) (eV dvJ)) (eC 0)) 150 (hStore_noStoreOut _ _)
      wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hz, hfr⟩ =>
        ⟨fun c hc => (heq _ (by omega) (by dsimp [dvJ]; omega)
            (by dsimp [dvJBnd]; omega)).symm.trans (hz c hc),
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [h]))
            (fun h => hnot (by simp [h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ hc => absurd hc (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hJ hJB ⟨hz, hfr⟩ hwm' hrem' => by
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        have ha_ev : evalHExpr w R A Dc wm' (eAdd (eV dvP0) (eV dvJ)) = some (markPtr + k) :=
          evalHExpr_add (evalHExpr_var_eq hP0') (evalHExpr_var_eq hJ) (by omega)
        obtain ⟨wm1, rem1, hev1, hr1, _, hv1, hfr1⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvP0) (eV dvJ)) (valE := eC 0) (om := om') (rem := rem')
            (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩ trivial
            hwm' ⟨trivial, trivial⟩ trivial ha_ev (evalHExpr_const (by omega))
            (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr1
        refine ⟨wm1, rem1, hev1, by omega,
          (hfr1 dvJ (by decide) (by dsimp [dvJ]; omega)).trans hJ,
          (hfr1 dvJBnd (by decide) (by dsimp [dvJBnd]; omega)).trans hJB,
          fun c hc => ?_, fun x hx hnot hrg => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
          · exact (hfr1 _ (by omega) (by omega)).trans (hz c hlt)
          · exact hv1
        · exact (hfr1 x hx (by omega)).trans (hfr x hx hnot hrg))
      (le_trans hcost hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm', hP.1, hP.2⟩

private lemma evalMemStmt_hPackScanMinZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (K markPtr : ℕ) (hM300 : 300 ≤ markPtr) (hMK_w : markPtr + K < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hP0 : wm dvP0 = markPtr)
    (hrem : packScanCost K ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackScanMinZero K) wm om rem = some (wm', om, rem') ∧
      rem - packScanCost K ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp1 ≤ K ∧
      (wm' dvTmp1 < K → wm (markPtr + wm' dvTmp1) = 0) ∧
      (∀ c, c < wm' dvTmp1 → wm (markPtr + c) ≠ 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvTmp1, dvTmp2] → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  obtain ⟨wm0, rem0, hev0, hr0, hwm0, hv0, hfr0⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvTmp1) (e := eC K) (om := om) (rem := rem) (by omega)
      (by simp [HExpr.depth]) trivial hwm trivial (evalHExpr_const (by omega))
      (by dsimp [hExprCost, packScanCost] at hrem ⊢; omega)
  dsimp only [hExprCost] at hr0
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    K - k ≤ wm' dvTmp1 ∧ wm' dvTmp1 ≤ K ∧
    (wm' dvTmp1 < K → wm (markPtr + wm' dvTmp1) = 0) ∧
    (∀ c, K - k ≤ c → c < wm' dvTmp1 → wm (markPtr + c) ≠ 0) ∧
    (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvTmp1, dvTmp2] → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hAssign dvTmp2 (eSub (eC (K - 1)) (eV dvJ)),
        hIfZero (eLoad (eAdd (eV dvP0) (eV dvTmp2)))
          (hAssign dvTmp1 (eV dvTmp2)) .nop ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hAssign_noStoreOut _ _
      · exact hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) rfl
  have hcost : 42 + (K * (300 + 174) + 126) ≤ packScanCost K := by
    dsimp only [packScanCost]; omega
  obtain ⟨wm', rem', hevL, hrL, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvJ dvJBnd (by decide) (by decide) (by decide) K _ 300 hbody_ns
      wm0 om rem0 hwm0 (by omega) P
      (fun k wm₁ wm₂ heq ⟨hlo, hhi, hz, hnz, hfr⟩ => by
        have ht1 : wm₁ dvTmp1 = wm₂ dvTmp1 := heq dvTmp1 (by decide) (by decide) (by decide)
        exact ⟨ht1 ▸ hlo, ht1 ▸ hhi, ht1 ▸ hz, ht1 ▸ hnz,
          fun x hx hnot => (heq x hx (fun h => hnot (by simp [h]))
            (fun h => hnot (by simp [h]))).symm.trans (hfr x hx hnot)⟩)
      ⟨by rw [Nat.sub_zero, hv0], by rw [hv0], fun h => by omega,
        fun _ h1 h2 => by omega,
        fun x hx hnot => hfr0 x hx (fun h => hnot (by simp [h]))⟩
      (fun k wm' om' rem' hk hJ hJB ⟨hlo, hhi, hz, hnz, hfr⟩ hwm' hrem' => by
        set c0 := K - 1 - k
        have he_sub : evalHExpr w R A Dc wm' (eSub (eC (K - 1)) (eV dvJ)) = some c0 :=
          evalHExpr_sub (evalHExpr_const (by omega)) (evalHExpr_var_eq hJ)
            (by omega) (by omega) (by omega)
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
            (dst := dvTmp2) (e := eSub (eC (K - 1)) (eV dvJ)) (om := om') (rem := rem')
            (by omega) (by simp [HExpr.depth]) ⟨trivial, packVIn h294 (by decide) (by decide)⟩
            hwm' ⟨trivial, trivial⟩ he_sub (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr1
        have hP0_1 : wm1 dvP0 = markPtr :=
          (hfr1 dvP0 (by decide) (by decide)).trans
            ((hfr dvP0 (by decide) (by decide)).trans hP0)
        have ha_ev : evalHExpr w R A Dc wm1 (eAdd (eV dvP0) (eV dvTmp2)) = some (markPtr + c0) :=
          evalHExpr_add (evalHExpr_var_eq hP0_1) (evalHExpr_var_eq hv1) (by omega)
        have hmc : wm1 (markPtr + c0) = wm (markPtr + c0) :=
          (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega)).trans
            (hfr _ (by omega) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, dvJ, dvJBnd, dvTmp1, dvTmp2]
              omega))
        obtain ⟨wm2, rem2, hif, hr2, hwm2, hfr2⟩ :=
          hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
            (by omega) (e := eLoad (eAdd (eV dvP0) (eV dvTmp2)))
            (sThen := hAssign dvTmp1 (eV dvTmp2)) (sElse := .nop)
            (om := om') (rem := rem1) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
            hwm1 ⟨⟨trivial, trivial⟩, markPtr + c0, ha_ev, by omega⟩
            (evalHExpr_load ha_ev) (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr2
        have hc0_eq : K - (k + 1) = c0 := by omega
        by_cases hcz : wm1 (markPtr + c0) = 0
        · rw [if_pos hcz] at hif
          have ht2 : wm2 dvTmp2 = c0 := (hfr2 dvTmp2 (by decide)).trans hv1
          obtain ⟨wm3, rem3, hev3, hr3, _, hv3, hfr3⟩ :=
            hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
              (dst := dvTmp1) (e := eV dvTmp2) (om := om') (rem := rem2) (by omega)
              (by simp [HExpr.depth]) (packVIn h294 (by decide) (by decide))
              hwm2 trivial (evalHExpr_var_eq ht2) (by dsimp [hExprCost]; omega)
          dsimp only [hExprCost] at hr3
          refine ⟨wm3, rem3, hMemStmt_seq_eq (by omega) hwm' hev1 (hif.trans hev3), by omega,
            (hfr3 dvJ (by decide) (by decide)).trans ((hfr2 dvJ (by decide)).trans
              ((hfr1 dvJ (by decide) (by decide)).trans hJ)),
            (hfr3 dvJBnd (by decide) (by decide)).trans ((hfr2 dvJBnd (by decide)).trans
              ((hfr1 dvJBnd (by decide) (by decide)).trans hJB)),
            by rw [hv3, hc0_eq], by omega, fun _ => by rw [hv3, ← hmc]; exact hcz,
            fun _ h1 h2 => by omega,
            fun x hx hnot => (hfr3 x hx (fun h => hnot (by simp [h]))).trans
              ((hfr2 x hx).trans ((hfr1 x hx (fun h => hnot (by simp [h]))).trans
                (hfr x hx hnot)))⟩
        · rw [if_neg hcz] at hif
          have hev_nop : evalMemStmt w R A u Dc .nop wm2 om' rem2 = some (wm2, om', rem2) := by
            rw [evalMemStmt]
          have ht1 : wm2 dvTmp1 = wm' dvTmp1 :=
            (hfr2 dvTmp1 (by decide)).trans (hfr1 dvTmp1 (by decide) (by decide))
          refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm' hev1 (hif.trans hev_nop), by omega,
            (hfr2 dvJ (by decide)).trans ((hfr1 dvJ (by decide) (by decide)).trans hJ),
            (hfr2 dvJBnd (by decide)).trans ((hfr1 dvJBnd (by decide) (by decide)).trans hJB),
            by rw [ht1]; omega, by rw [ht1]; exact hhi,
            by rw [ht1]; exact hz, fun c h1 h2 => ?_,
            fun x hx hnot => (hfr2 x hx).trans
              ((hfr1 x hx (fun h => hnot (by simp [h]))).trans (hfr x hx hnot))⟩
          by_cases hce : c = c0
          · rw [hce, ← hmc]; exact hcz
          · exact hnz c (by omega) (by omega))
      (by omega)
  rcases hP with ⟨_, hhi, hz, hnz, hfr⟩
  rw [Nat.sub_self] at hnz
  exact ⟨wm', rem', hMemStmt_seq_eq (by omega) hwm hev0 hevL, by omega, hwm',
    hhi, hz, fun c hc => hnz c (Nat.zero_le c) hc, hfr⟩

private lemma packScan_eq_findFinFalse {K markPtr b : ℕ} {wm : ℕ → ℕ}
    (f : Fin K → Bool) (hex : ∃ c : Fin K, f c = false)
    (hmark : ∀ c : Fin K, wm (markPtr + c.val) ≠ 0 ↔ f c = true)
    (hle : b ≤ K) (hz : b < K → wm (markPtr + b) = 0)
    (hnz : ∀ c, c < b → wm (markPtr + c) ≠ 0) :
    b = (findFinFalse f hex).1.val := by
  have hlt : b < K := by
    by_contra hge
    obtain ⟨c, hc⟩ := hex
    have ht := (hmark c).mp (hnz c.val (by omega))
    rw [ht] at hc
    cases hc
  have hf : f ⟨b, hlt⟩ = false := by
    cases hb : f ⟨b, hlt⟩
    · rfl
    · exact absurd (hz hlt) ((hmark ⟨b, hlt⟩).mpr hb)
  exact (findFinFalse_val_eq_of_min f hex hlt hf
    fun j hj => (hmark ⟨j, lt_trans hj hlt⟩).mp (hnz j hj)).symm

private lemma packNotMem_of_ge300 {l : List ℕ} (hl : ∀ s ∈ l, s < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun hm => absurd (hl x hm) (by omega)

/-! ### §6: Semantics of `hBuildCanonCol` -/

private lemma evalMemStmt_hPackMarkColSide {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {off K entry i colPtr markPtr j : ℕ}
    (he300 : 300 ≤ entry) (heo_w : entry + off < 2 ^ w)
    (hC300 : 300 ≤ colPtr) (hCM : colPtr + i ≤ markPtr)
    (hMK_w : markPtr + K < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hT1 : wm dvTmp1 = entry) (hI : wm dvI = i)
    (hCP : wm dvColArrPtr = colPtr) (hP0 : wm dvP0 = markPtr)
    (hJval : wm (entry + off) = j) (hColLt : j < i → wm (colPtr + j) < K)
    (hrem : 500 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkColSide off) wm om rem = some (wm', om, rem') ∧
      rem - 500 ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < K → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨ (j < i ∧ c = wm (colPtr + j))))) ∧
      (∀ x, 32 ≤ x → x ≠ dvTmp2 → (x < markPtr ∨ markPtr + K ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have ha1 : evalHExpr w R A Dc wm (eAdd (eV dvTmp1) (eC off)) = some (entry + off) :=
    evalHExpr_add (evalHExpr_var_eq hT1) (evalHExpr_const (by omega)) heo_w
  obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvTmp2) (e := eLoad (eAdd (eV dvTmp1) (eC off)))
      (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), trivial⟩ hwm
      ⟨⟨trivial, trivial⟩, entry + off, ha1, by omega⟩
      (evalHExpr_load ha1) (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  rw [hJval] at hv1
  have hI1 : wm1 dvI = i := (hfr1 dvI (by decide) (by decide)).trans hI
  have hult := evalHExpr_ult (R := R) (A := A) (Dc := Dc) (w := w)
    (evalHExpr_var_eq hv1) (evalHExpr_var_eq hI1)
  obtain ⟨wm2, rem2, hif, hr2, hwm2, hfr2⟩ :=
    hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (e := eUlt (eV dvTmp2) (eV dvI))
      (sThen := .nop)
      (sElse := hStore (eAdd (eV dvP0) (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp2)))) (eC 1))
      (om := om) (rem := rem1) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      hwm1 ⟨trivial, trivial⟩ hult (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  by_cases hji : j < i
  · rw [if_pos hji, if_neg (by decide : (1 : ℕ) ≠ 0)] at hif
    have hP0_2 : wm2 dvP0 = markPtr :=
      (hfr2 dvP0 (by decide)).trans ((hfr1 dvP0 (by decide) (by decide)).trans hP0)
    have hCP_2 : wm2 dvColArrPtr = colPtr :=
      (hfr2 dvColArrPtr (by decide)).trans
        ((hfr1 dvColArrPtr (by decide) (by decide)).trans hCP)
    have hT2_2 : wm2 dvTmp2 = j := (hfr2 dvTmp2 (by decide)).trans hv1
    have hcj_eq : wm2 (colPtr + j) = wm (colPtr + j) :=
      (hfr2 _ (by omega)).trans (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega))
    have hcj_lt : wm (colPtr + j) < K := hColLt hji
    have hcAddr : evalHExpr w R A Dc wm2 (eAdd (eV dvColArrPtr) (eV dvTmp2)) =
        some (colPtr + j) :=
      evalHExpr_add (evalHExpr_var_eq hCP_2) (evalHExpr_var_eq hT2_2) (by omega)
    have hmAddr : evalHExpr w R A Dc wm2
        (eAdd (eV dvP0) (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp2)))) =
        some (markPtr + wm (colPtr + j)) := by
      rw [← hcj_eq]
      exact evalHExpr_add (evalHExpr_var_eq hP0_2) (evalHExpr_load hcAddr) (by omega)
    obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
      hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
        (addrE := eAdd (eV dvP0) (eLoad (eAdd (eV dvColArrPtr) (eV dvTmp2))))
        (valE := eC 1) (om := om) (rem := rem2) (by omega)
        (by simp [HExpr.depth]) (by simp [HExpr.depth])
        ⟨packVIn h294 (by decide) (by decide),
          ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩
        trivial hwm2
        ⟨trivial, ⟨⟨trivial, trivial⟩, colPtr + j, hcAddr, by omega⟩⟩ trivial
        hmAddr (evalHExpr_const (by omega)) (by dsimp [hExprCost]; omega)
    dsimp only [hExprCost] at hr3
    refine ⟨wm3, rem3, hMemStmt_seq_eq (by omega) hwm hev1 (hif.trans hev3), by omega, hwm3,
      fun c hc => ?_, fun x hx hne hrg => ?_⟩
    · by_cases hce : c = wm (colPtr + j)
      · rw [hce, hv3]; exact ⟨fun _ => Or.inr ⟨hji, rfl⟩, fun _ => by decide⟩
      · have hmc : wm3 (markPtr + c) = wm (markPtr + c) :=
          (hfr3 _ (by omega) (by omega)).trans
            ((hfr2 _ (by omega)).trans (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega)))
        rw [hmc]
        exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.2 hce)⟩
    · exact (hfr3 x hx (by omega)).trans ((hfr2 x hx).trans (hfr1 x hx hne))
  · rw [if_neg hji, if_pos rfl] at hif
    have hnop : evalMemStmt w R A u Dc .nop wm2 om rem2 = some (wm2, om, rem2) := by
      rw [evalMemStmt]
    refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 (hif.trans hnop), by omega, hwm2,
      fun c _ => ?_, fun x hx hne _ => (hfr2 x hx).trans (hfr1 x hx hne)⟩
    have hmc : wm2 (markPtr + c) = wm (markPtr + c) :=
      (hfr2 _ (by omega)).trans (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega))
    rw [hmc]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hji)⟩

private lemma evalMemStmt_hPackMarkCol {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP colPtr markPtr : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpC : graphP + 6 * (cf.nX * cf.G.d) ≤ colPtr)
    (hCM : colPtr + cf.nX ≤ markPtr) (hMK_w : markPtr + 2 ^ (m + 2) < 2 ^ w)
    (i : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hI : wm dvI = i.val) (hCP : wm dvColArrPtr = colPtr) (hP0 : wm dvP0 = markPtr)
    (hColLt : ∀ j, j < i.val → wm (colPtr + j) < 2 ^ (m + 2))
    (hrem : packMarkColCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkCol m) wm om rem = some (wm', om, rem') ∧
      rem - packMarkColCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < 2 ^ (m + 2) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ h : Fin cf.G.d,
            ((cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val ∧
              c = wm (colPtr + (cf.eX.symm (cf.G.dst (cf.eX i, h))).val)) ∨
            ((cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val ∧
              c = wm (colPtr + (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val))))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvTmp1, dvTmp2] →
        (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm' x = wm x) := by
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hm_w : m < w := by
    have hlt : 2 ^ m < 2 ^ w := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  let clobs : List ℕ := [dvJ, dvJBnd, dvTmp1, dvTmp2]
  have hcl300 : ∀ s ∈ clobs, s < 300 := by decide
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < 2 ^ (m + 2) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ h : Fin cf.G.d, h.val < k ∧
          (((cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val ∧
            c = wm (colPtr + (cf.eX.symm (cf.G.dst (cf.eX i, h))).val)) ∨
          ((cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val ∧
            c = wm (colPtr + (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val)))))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs → (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList [hPackSetEntry m dvTmp1 dvI dvJ,
      hPackMarkColSide 0, hPackMarkColSide 3]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hPackSetEntry_noStoreOut _ _ _ _
      · exact hPackMarkColSide_noStoreOut 0
      · exact hPackMarkColSide_noStoreOut 3
  have hcost : 2 ^ m * (1500 + 174) + 126 ≤ packMarkColCost m := by
    dsimp only [packMarkColCost]; omega
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _ 1500 hbody_ns
      wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvJ]; omega) (by dsimp [dvJBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun c _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hJ hJB ⟨hm, hfr⟩ hwm' hrem' => by
        have hkeep : ∀ x, 300 ≤ x → x < markPtr → wm' x = wm x :=
          fun x hx1 hx2 => hfr x (by omega) (packNotMem_of_ge300 hcl300 hx1) (Or.inl hx2)
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide)
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hI' : wm' dvI = i.val :=
          (hfr dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have hCP' : wm' dvColArrPtr = colPtr :=
          (hfr dvColArrPtr (by decide) (by decide)
            (Or.inl (by dsimp [dvColArrPtr]; omega))).trans hCP
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackSetEntry (R := R) (A := A) (u := u) (Dc := Dc)
            hw (dst := dvTmp1) (ixSlot := dvI) (hSlot := dvJ)
            (by decide) (by decide) (by decide) (by decide) hm_w i.isLt hk
            (by rw [← hd]; omega) wm' om' rem' hwm' hG' hI' hJ (by omega)
        let hf : Fin cf.G.d := ⟨k, by omega⟩
        have hidx_lt : i.val * cf.G.d + hf.val < cf.nX * cf.G.d :=
          packEntry_idx_lt i.isLt hf.isLt
        set entry := graphP + 6 * (i.val * 2 ^ m + k)
        have hent_eq : entry = graphP + 6 * (i.val * cf.G.d + hf.val) := by
          dsimp only [entry, hf]; rw [hd]
        have hrow := hTbl i hf
        set jOut := (cf.eX.symm (cf.G.dst (cf.eX i, hf))).val
        set jIn := (cf.eX.symm (cf.G.inBase (cf.eX i) hf).1).val
        have hkeep1 : ∀ x, 300 ≤ x → x < markPtr → wm1 x = wm x :=
          fun x hx1 hx2 => (hfr1 x (by omega) (by dsimp [dvTmp1]; omega)).trans (hkeep x hx1 hx2)
        have he0 : wm1 (entry + 0) = jOut := by
          rw [hkeep1 _ (by omega) (by omega), Nat.add_zero, hent_eq]; exact hrow.1
        have hi_lt := i.isLt
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hm2, hfr2⟩ :=
          evalMemStmt_hPackMarkColSide (R := R) (A := A) (u := u) (Dc := Dc)
            hw (off := 0) (K := 2 ^ (m + 2))
            (by omega) (by omega) (by omega) (by omega) hMK_w wm1 om' rem1 hwm1
            hv1 ((hfr1 dvI (by decide) (by decide)).trans hI')
            ((hfr1 dvColArrPtr (by decide) (by decide)).trans hCP')
            ((hfr1 dvP0 (by decide) (by decide)).trans hP0')
            he0 (fun hj => by rw [hkeep1 _ (by omega) (by omega)]; exact hColLt jOut hj)
            (by omega)
        have hkeep2 : ∀ x, 300 ≤ x → x < markPtr → wm2 x = wm x :=
          fun x hx1 hx2 => (hfr2 x (by omega) (by dsimp [dvTmp2]; omega) (Or.inl hx2)).trans
            (hkeep1 x hx1 hx2)
        have he3 : wm2 (entry + 3) = jIn := by
          rw [hkeep2 _ (by omega) (by omega), hent_eq]; exact hrow.2.2.2.1
        obtain ⟨wm3, rem3, hev3, hr3, _, hm3, hfr3⟩ :=
          evalMemStmt_hPackMarkColSide (R := R) (A := A) (u := u) (Dc := Dc)
            hw (off := 3) (K := 2 ^ (m + 2))
            (by omega) (by omega) (by omega) (by omega) hMK_w wm2 om' rem2 hwm2
            ((hfr2 dvTmp1 (by decide) (by decide)
              (Or.inl (by dsimp [dvTmp1]; omega))).trans hv1)
            ((hfr2 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans
              ((hfr1 dvI (by decide) (by decide)).trans hI'))
            ((hfr2 dvColArrPtr (by decide) (by decide)
              (Or.inl (by dsimp [dvColArrPtr]; omega))).trans
              ((hfr1 dvColArrPtr (by decide) (by decide)).trans hCP'))
            ((hfr2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans
              ((hfr1 dvP0 (by decide) (by decide)).trans hP0'))
            he3 (fun hj => by rw [hkeep2 _ (by omega) (by omega)]; exact hColLt jIn hj)
            (by omega)
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2 hev3)
        have hstep_fr : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ≠ dvTmp2 →
            (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm3 x = wm' x :=
          fun x hx h1 h2 hrg => (hfr3 x hx h2 hrg).trans
            ((hfr2 x hx h2 hrg).trans (hfr1 x hx h1))
        refine ⟨wm3, rem3, hseq, packRem3 hr1 hr2 hr3 (by norm_num),
          (hstep_fr dvJ (by decide) (by decide) (by decide)
            (Or.inl (by dsimp [dvJ]; omega))).trans hJ,
          (hstep_fr dvJBnd (by decide) (by decide) (by decide)
            (Or.inl (by dsimp [dvJBnd]; omega))).trans hJB,
          fun c hc => ?_,
          fun x hx hnot hrg => (hstep_fr x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h])) hrg).trans (hfr x hx hnot hrg)⟩
        rw [hm3 c hc, hm2 c hc,
          hfr1 (markPtr + c) (by omega) (by dsimp [dvTmp1]; omega), hm c hc]
        constructor
        · rintro (((h0 | ⟨h, hhk, hh⟩) | ⟨hj, hce⟩) | ⟨hj, hce⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨h, by omega, hh⟩
          · rw [hkeep1 _ (by omega) (by omega)] at hce
            exact Or.inr ⟨hf, by dsimp [hf]; omega, Or.inl ⟨hj, hce⟩⟩
          · rw [hkeep2 _ (by omega) (by omega)] at hce
            exact Or.inr ⟨hf, by dsimp [hf]; omega, Or.inr ⟨hj, hce⟩⟩
        · rintro (h0 | ⟨h, hhk, hh⟩)
          · exact Or.inl (Or.inl (Or.inl h0))
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hhk with hlt | heq
            · exact Or.inl (Or.inl (Or.inr ⟨h, hlt, hh⟩))
            · have hfeq : h = hf := Fin.ext heq
              subst hfeq
              rcases hh with ⟨hj, hce⟩ | ⟨hj, hce⟩
              · exact Or.inl (Or.inr ⟨hj, by rw [hkeep1 _ (by omega) (by omega)]; exact hce⟩)
              · exact Or.inr ⟨hj, by rw [hkeep2 _ (by omega) (by omega)]; exact hce⟩)
      (le_trans hcost hrem)
  refine ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm',
    fun c hc => ?_, hP.2⟩
  rw [hP.1 c hc]
  refine or_congr Iff.rfl ⟨fun ⟨h, _, hh⟩ => ⟨h, hh⟩,
    fun ⟨h, hh⟩ => ⟨h, hd ▸ h.isLt, hh⟩⟩

/-- Correctness and linear-time fuel bound for `hBuildCanonCol m`. -/
lemma evalMemStmt_hBuildCanonCol {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m : ℕ} (hd : cf.G.d = 2 ^ m)
    (graphP colPtr markPtr : ℕ)
    (hGp300 : 300 ≤ graphP) (hGpC : graphP + 6 * (cf.nX * cf.G.d) ≤ colPtr)
    (hCM : colPtr + cf.nX ≤ markPtr) (hMK_w : markPtr + 2 ^ (m + 2) < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hG : wm dvCurGraph = graphP)
    (hCP : wm dvColArrPtr = colPtr) (hP0 : wm dvP0 = markPtr)
    (hTbl : PackGraphTblMem wm graphP cf)
    (hrem : buildCanonColCost cf.nX m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildCanonCol m) wm om rem = some (wm', om, rem') ∧
      rem - buildCanonColCost cf.nX m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ i : Fin cf.nX,
        wm' (colPtr + i.val) = (canonColFin cf.G m hd cf.eX (cf.eX i)).val) ∧
      (∀ x, 32 ≤ x → x ∉ buildCanonColClobs →
        (x < colPtr ∨ colPtr + cf.nX ≤ x) →
        (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hcl300 : ∀ s ∈ buildCanonColClobs, s < 300 := by decide
  let stepCost := 5200 * 2 ^ m + 800
  have hstep_parts : packZeroCost (2 ^ (m + 2)) + 100 + packMarkColCost m +
      packScanCost (2 ^ (m + 2)) + 160 ≤ stepCost := by
    dsimp only [packZeroCost, packMarkColCost, packScanCost, stepCost]; omega
  have htot : cf.nX * (stepCost + 174) + 126 ≤ buildCanonColCost cf.nX m := by
    dsimp only [stepCost, buildCanonColCost]
    have : cf.nX * (5200 * 2 ^ m + 800 + 174) ≤ cf.nX * (5200 * 2 ^ m + 1000) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.add_le_add this (by decide)
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ j (hj : j < k) (hjn : j < cf.nX),
      wm' (colPtr + j) = (canonColFin cf.G m hd cf.eX (cf.eX ⟨j, hjn⟩)).val) ∧
    (∀ x, 32 ≤ x → x ∉ buildCanonColClobs →
      (x < colPtr ∨ colPtr + cf.nX ≤ x) →
      (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackZeroMark (2 ^ (m + 2)),
        hStore (eV dvP0) (eC 1),
        hPackMarkCol m,
        hPackScanMinZero (2 ^ (m + 2)),
        hStore (eAdd (eV dvColArrPtr) (eV dvI)) (eV dvTmp1) ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hPackZeroMark_noStoreOut _
      · exact hStore_noStoreOut _ _
      · exact hPackMarkCol_noStoreOut m
      · exact hPackScanMinZero_noStoreOut _
      · exact hStore_noStoreOut _ _
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZero_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvI dvIBnd
      (packVIn h294 (by decide) (by decide)) (packVIn h294 (by decide) (by decide)) (by decide)
      (eV dvCurNX) _ stepCost hbody_ns (by simp [HExpr.depth])
      (packVIn h294 (by decide) (by decide)) (by dsimp [hExprCost]; omega)
      wm om rem cf.nX hwm (by omega)
      (fun wm1 h1 => ⟨trivial, evalHExpr_var_eq ((h1 dvCurNX (by decide) (by decide)).trans hNX)⟩)
      P
      (fun k wm₁ wm₂ heq ⟨hc, hfr⟩ =>
        ⟨fun j hj hjn => (heq _ (by omega) (by dsimp [dvI]; omega)
            (by dsimp [dvIBnd]; omega)).symm.trans (hc j hj hjn),
         fun x hx hnot hrC hrM => (heq x hx
            (fun h => hnot (by simp [buildCanonColClobs, h]))
            (fun h => hnot (by simp [buildCanonColClobs, h]))).symm.trans
              (hfr x hx hnot hrC hrM)⟩)
      ⟨fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hI hIB ⟨hcol, hfr⟩ hwm' hrem' => by
        let i : Fin cf.nX := ⟨k, hk⟩
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide) (Or.inl (by dsimp [dvCurGraph]; omega))
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hCP' : wm' dvColArrPtr = colPtr :=
          (hfr dvColArrPtr (by decide) (by decide) (Or.inl (by dsimp [dvColArrPtr]; omega))
            (Or.inl (by dsimp [dvColArrPtr]; omega))).trans hCP
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))
            (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hz1, hfr1⟩ :=
          evalMemStmt_hPackZeroMark (R := R) (A := A) (u := u) (Dc := Dc)
            hw (2 ^ (m + 2)) markPtr (by omega) hMK_w
            wm' om' rem' hwm' hP0' (by omega)
        have hP0_1 : wm1 dvP0 = markPtr :=
          (hfr1 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0'
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eV dvP0) (valE := eC 1) (om := om') (rem := rem1) (by omega)
            (by simp [HExpr.depth]) (by simp [HExpr.depth])
            (packVIn h294 (by decide) (by decide)) trivial hwm1 trivial trivial
            (evalHExpr_var_eq hP0_1) (evalHExpr_const (by omega))
            (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr2
        have hKpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos _
        have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd] →
            (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm2 x = wm' x :=
          fun x hx hnot hrg => (hfr2 x hx (by omega)).trans (hfr1 x hx hnot hrg)
        have hTbl2 : PackGraphTblMem wm2 graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 =>
            (hkeep2 x (by omega) (packNotMem_of_ge300 (by decide) (by omega))
              (Or.inl (by omega))).trans
              (hfr x (by omega) (packNotMem_of_ge300 hcl300 (by omega))
                (Or.inl (by omega)) (Or.inl (by omega)))
        have hcol2 : ∀ j (hj : j < k),
            wm2 (colPtr + j) = (canonColFin cf.G m hd cf.eX (cf.eX ⟨j, by omega⟩)).val :=
          fun j hj => (hkeep2 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega))
            (Or.inl (by omega))).trans (hcol j hj (by omega))
        obtain ⟨wm3, rem3, hev3, hr3, hwm3, hm3, hfr3⟩ :=
          evalMemStmt_hPackMarkCol (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpC hCM hMK_w i wm2 om' rem2 hwm2
            ((hkeep2 dvCurGraph (by decide) (by decide)
              (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG')
            hTbl2
            ((hkeep2 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI)
            ((hkeep2 dvColArrPtr (by decide) (by decide)
              (Or.inl (by dsimp [dvColArrPtr]; omega))).trans hCP')
            ((hkeep2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0')
            (fun j hj => by rw [hcol2 j hj]; exact Fin.isLt _) (by omega)
        have hP0_3 : wm3 dvP0 = markPtr :=
          (hfr3 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans
            ((hkeep2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0')
        obtain ⟨wm4, rem4, hev4, hr4, hwm4, hle4, hz4, hnz4, hfr4⟩ :=
          evalMemStmt_hPackScanMinZero (R := R) (A := A) (u := u) (Dc := Dc)
            hw (2 ^ (m + 2)) markPtr (by omega) hMK_w
            wm3 om' rem3 hwm3 hP0_3 (by omega)
        let prev : (j : Fin i.val) → Fin (2 ^ (m + 2)) :=
          fun j => canonColFin cf.G m hd cf.eX (cf.eX ⟨j.val, lt_trans j.isLt hk⟩)
        have hmark3 : ∀ c : Fin (2 ^ (m + 2)),
            wm3 (markPtr + c.val) ≠ 0 ↔ isBadCol cf.G m cf.eX i prev c = true := by
          intro c
          rw [hm3 c.val c.isLt, isBadCol_eq_true_iff]
          have h2c : wm2 (markPtr + c.val) ≠ 0 ↔ c.val = 0 := by
            by_cases hc0 : c.val = 0
            · rw [hc0, Nat.add_zero, hv2]; exact ⟨fun _ => rfl, fun _ => by decide⟩
            · rw [hfr2 _ (by omega) (by omega), hz1 c.val c.isLt]
              exact ⟨fun h => absurd rfl h, fun h => absurd h hc0⟩
          rw [h2c]
          refine or_congr Iff.rfl (exists_congr fun h => or_congr ?_ ?_)
          · exact ⟨fun ⟨hj, heq⟩ => ⟨hj, by rw [← hcol2 _ hj]; exact heq⟩,
              fun ⟨hj, heq⟩ => ⟨hj, by rw [hcol2 _ hj]; exact heq⟩⟩
          · exact ⟨fun ⟨hj, heq⟩ => ⟨hj, by rw [← hcol2 _ hj]; exact heq⟩,
              fun ⟨hj, heq⟩ => ⟨hj, by rw [hcol2 _ hj]; exact heq⟩⟩
        have hbest : wm4 dvTmp1 = (canonColFin cf.G m hd cf.eX (cf.eX i)).val := by
          have hs := packScan_eq_findFinFalse (isBadCol cf.G m cf.eX i prev)
            (exists_not_isBadCol cf.G m hd cf.eX i prev) hmark3 hle4 hz4 hnz4
          rw [hs]
          unfold canonColFin
          rw [cf.eX.symm_apply_apply,
            greedyFinRec_eq_findFinFalse (isBadCol cf.G m cf.eX)
              (exists_not_isBadCol cf.G m hd cf.eX) i prev
              (fun j => by
                dsimp only [prev, canonColFin]
                rw [cf.eX.symm_apply_apply])]
        have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvTmp1, dvTmp2] →
            (x < markPtr ∨ markPtr + 2 ^ (m + 2) ≤ x) → wm4 x = wm' x :=
          fun x hx hnot hrg => (hfr4 x hx hnot).trans
            ((hfr3 x hx hnot hrg).trans
              (hkeep2 x hx (fun h => hnot (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with rfl | rfl <;> simp)) hrg))
        have hCP_4 : wm4 dvColArrPtr = colPtr :=
          (hkeep4 dvColArrPtr (by decide) (by decide)
            (Or.inl (by dsimp [dvColArrPtr]; omega))).trans hCP'
        have hI_4 : wm4 dvI = k :=
          (hkeep4 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have ha5 : evalHExpr w R A Dc wm4 (eAdd (eV dvColArrPtr) (eV dvI)) =
            some (colPtr + k) :=
          evalHExpr_add (evalHExpr_var_eq hCP_4) (evalHExpr_var_eq hI_4) (by omega)
        obtain ⟨wm5, rem5, hev5, hr5, _, hv5, hfr5⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvColArrPtr) (eV dvI)) (valE := eV dvTmp1)
            (om := om') (rem := rem4) (by omega)
            (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
            (packVIn h294 (by decide) (by decide)) hwm4 ⟨trivial, trivial⟩ trivial
            ha5 (evalHExpr_var dvTmp1) (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr5
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2
            (hMemStmt_seq_eq (by omega) hwm2 hev3
              (hMemStmt_seq_eq (by omega) hwm3 hev4 hev5)))
        refine ⟨wm5, rem5, hseq, packRem5 hr1 hr2 hr3 hr4 hr5 (by linarith only [hstep_parts]),
          (hfr5 dvI (by decide) (by dsimp [dvI]; omega)).trans hI_4,
          (hfr5 dvIBnd (by decide) (by dsimp [dvIBnd]; omega)).trans
            ((hkeep4 dvIBnd (by decide) (by decide)
              (Or.inl (by dsimp [dvIBnd]; omega))).trans hIB),
          fun j hj hjn => ?_, fun x hx hnot hrC hrM => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact (hfr5 _ (by omega) (by omega)).trans
              ((hkeep4 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega))
                (Or.inl (by omega))).trans (hcol j hlt hjn))
          · exact hv5.trans hbest
        · have hsub : ([dvJ, dvJBnd, dvTmp1, dvTmp2] : List ℕ) ⊆ buildCanonColClobs := by decide
          exact (hfr5 x hx (by omega)).trans
            ((hkeep4 x hx (fun h => hnot (hsub h)) hrM).trans (hfr x hx hnot hrC hrM)))
      (le_trans htot hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left htot rem) hr, hwm',
    fun i => hP.1 i.val i.isLt i.isLt, hP.2⟩

/-! ### §7: Semantics of `hBuildCanonPhi` -/

private lemma evalMemStmt_hPackMarkPhiSelfInner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP markPtr tOut tIn : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpM : graphP + 6 * (cf.nX * cf.G.d) ≤ markPtr)
    (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (htOut : tOut < lanePackJ (2 ^ m)) (htIn : tIn < lanePackJ (2 ^ m))
    (i : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hI : wm dvI = i.val) (hP0 : wm dvP0 = markPtr)
    (hT2 : wm dvTmp2 = tOut) (hT3 : wm dvTmp3 = tIn)
    (hrem : packSelfInnerCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiSelfInner m) wm om rem = some (wm', om, rem') ∧
      rem - packSelfInnerCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ h2 : Fin cf.G.d,
            c = tOut ^^^ packOutTagNat cf m i h2 ∨ c = tIn ^^^ packOutTagNat cf m i h2))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvTmp4] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have hsh_w := packColor_shift_lt_w hJ_w
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  let clobs : List ℕ := [dvQ, dvQBnd, dvTmp4]
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ h2 : Fin cf.G.d, h2.val < k ∧
          (c = tOut ^^^ packOutTagNat cf m i h2 ∨ c = tIn ^^^ packOutTagNat cf m i h2)))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackSetEntry m dvTmp4 dvI dvQ,
        hAssign dvTmp4 (ePackExtractTag m (eLoad (eAdd (eV dvTmp4) (eC 2)))),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp2) (eV dvTmp4))) (eC 1),
        hStore (eAdd (eV dvP0) (eXor (eV dvTmp3) (eV dvTmp4))) (eC 1) ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hPackSetEntry_noStoreOut _ _ _ _
      · exact hAssign_noStoreOut _ _
      · exact hStore_noStoreOut _ _
      · exact hStore_noStoreOut _ _
  have hcost : 2 ^ m * (1250 + 174) + 126 ≤ packSelfInnerCost m := by
    dsimp only [packSelfInnerCost]; omega
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvQ dvQBnd (by decide) (by decide) (by decide) (2 ^ m) _ 1250 hbody_ns
      wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvQ]; omega) (by dsimp [dvQBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hQ hQB ⟨hm, hfr⟩ hwm' hrem' => by
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide)
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hI' : wm' dvI = i.val :=
          (hfr dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        have hT2' : wm' dvTmp2 = tOut :=
          (hfr dvTmp2 (by decide) (by decide) (Or.inl (by dsimp [dvTmp2]; omega))).trans hT2
        have hT3' : wm' dvTmp3 = tIn :=
          (hfr dvTmp3 (by decide) (by decide) (Or.inl (by dsimp [dvTmp3]; omega))).trans hT3
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackSetEntry (R := R) (A := A) (u := u) (Dc := Dc)
            hw (dst := dvTmp4) (ixSlot := dvI) (hSlot := dvQ)
            (by decide) (by decide) (by decide) (by decide) (by omega) i.isLt hk
            (by rw [← hd]; omega) wm' om' rem' hwm' hG' hI' hQ (by omega)
        let hf : Fin cf.G.d := ⟨k, by omega⟩
        have hidx_lt : i.val * cf.G.d + hf.val < cf.nX * cf.G.d :=
          packEntry_idx_lt i.isLt hf.isLt
        set entry := graphP + 6 * (i.val * 2 ^ m + k)
        have hent_eq : entry = graphP + 6 * (i.val * cf.G.d + hf.val) := by
          dsimp only [entry, hf]; rw [hd]
        have ha2 : evalHExpr w R A Dc wm1 (eAdd (eV dvTmp4) (eC 2)) = some (entry + 2) :=
          evalHExpr_add (evalHExpr_var_eq hv1) (evalHExpr_const (by omega)) (by omega)
        have hdisp : wm1 (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX i, hf))).val := by
          rw [hfr1 _ (by omega) (by dsimp [dvTmp4]; omega),
            hfr _ (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega)),
            hent_eq]
          exact (hTbl i hf).2.2.1
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
            (dst := dvTmp4) (e := ePackExtractTag m (eLoad (eAdd (eV dvTmp4) (eC 2))))
            (om := om') (rem := rem1) (by omega) (by simp [ePackExtractTag, HExpr.depth])
            ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩ hwm1
            ⟨⟨⟨⟨trivial, trivial⟩, entry + 2, ha2, by omega⟩, trivial⟩, trivial⟩
            (evalHExpr_ePackExtractTag hJ_w (evalHExpr_load ha2) (hwm1 _))
            (by dsimp [ePackExtractTag, hExprCost]; omega)
        dsimp only [ePackExtractTag, hExprCost] at hr2
        set t2 := packOutTagNat cf m i hf
        have hv2' : wm2 dvTmp4 = t2 := by rw [hv2, hdisp]; rfl
        have ht2_lt : t2 < lanePackJ (2 ^ m) := packOutTagNat_lt cf m i hf
        have hx1_lt : tOut ^^^ t2 < lanePackJ (2 ^ m) := packColor_xor_lt_J htOut ht2_lt
        have hx2_lt : tIn ^^^ t2 < lanePackJ (2 ^ m) := packColor_xor_lt_J htIn ht2_lt
        have hP0_2 : wm2 dvP0 = markPtr :=
          (hfr2 dvP0 (by decide) (by decide)).trans
            ((hfr1 dvP0 (by decide) (by decide)).trans hP0')
        have hT2_2 : wm2 dvTmp2 = tOut :=
          (hfr2 dvTmp2 (by decide) (by decide)).trans
            ((hfr1 dvTmp2 (by decide) (by decide)).trans hT2')
        have hT3_2 : wm2 dvTmp3 = tIn :=
          (hfr2 dvTmp3 (by decide) (by decide)).trans
            ((hfr1 dvTmp3 (by decide) (by decide)).trans hT3')
        have ha3 : evalHExpr w R A Dc wm2 (eAdd (eV dvP0) (eXor (eV dvTmp2) (eV dvTmp4))) =
            some (markPtr + (tOut ^^^ t2)) :=
          evalHExpr_add (evalHExpr_var_eq hP0_2)
            (evalHExpr_xor (evalHExpr_var_eq hT2_2) (evalHExpr_var_eq hv2')) (by omega)
        obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvP0) (eXor (eV dvTmp2) (eV dvTmp4))) (valE := eC 1)
            (om := om') (rem := rem2) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide),
              ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩
            trivial hwm2 ⟨trivial, ⟨trivial, trivial⟩⟩ trivial ha3 (evalHExpr_const (by omega))
            (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr3
        have ha4 : evalHExpr w R A Dc wm3 (eAdd (eV dvP0) (eXor (eV dvTmp3) (eV dvTmp4))) =
            some (markPtr + (tIn ^^^ t2)) :=
          evalHExpr_add
            (evalHExpr_var_eq ((hfr3 dvP0 (by decide) (by dsimp [dvP0]; omega)).trans hP0_2))
            (evalHExpr_xor
              (evalHExpr_var_eq
                ((hfr3 dvTmp3 (by decide) (by dsimp [dvTmp3]; omega)).trans hT3_2))
              (evalHExpr_var_eq
                ((hfr3 dvTmp4 (by decide) (by dsimp [dvTmp4]; omega)).trans hv2')))
            (by omega)
        obtain ⟨wm4, rem4, hev4, hr4, _, hv4, hfr4⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvP0) (eXor (eV dvTmp3) (eV dvTmp4))) (valE := eC 1)
            (om := om') (rem := rem3) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide),
              ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩⟩
            trivial hwm3 ⟨trivial, ⟨trivial, trivial⟩⟩ trivial ha4 (evalHExpr_const (by omega))
            (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr4
        have hstep_fr : ∀ x, 32 ≤ x → x ≠ dvTmp4 →
            (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm4 x = wm' x :=
          fun x hx hne hrg => (hfr4 x hx (by omega)).trans
            ((hfr3 x hx (by omega)).trans ((hfr2 x hx hne).trans (hfr1 x hx hne)))
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2
            (hMemStmt_seq_eq (by omega) hwm2 hev3 hev4))
        refine ⟨wm4, rem4, hseq, packRem4 hr1 hr2 hr3 hr4 (by norm_num),
          (hstep_fr dvQ (by decide) (by decide) (Or.inl (by dsimp [dvQ]; omega))).trans hQ,
          (hstep_fr dvQBnd (by decide) (by decide) (Or.inl (by dsimp [dvQBnd]; omega))).trans hQB,
          fun c hc => ?_,
          fun x hx hnot hrg => (hstep_fr x hx (fun h => hnot (by simp [clobs, h])) hrg).trans
            (hfr x hx hnot hrg)⟩
        have h4c : wm4 (markPtr + c) ≠ 0 ↔
            (wm' (markPtr + c) ≠ 0 ∨ c = tOut ^^^ t2 ∨ c = tIn ^^^ t2) := by
          by_cases hc2 : c = tIn ^^^ t2
          · rw [hc2, hv4]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => by decide⟩
          · rw [hfr4 _ (by omega) (by omega)]
            by_cases hc1 : c = tOut ^^^ t2
            · rw [hc1, hv3]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => by decide⟩
            · rw [hfr3 _ (by omega) (by omega),
                hfr2 _ (by omega) (by dsimp [dvTmp4]; omega),
                hfr1 _ (by omega) (by dsimp [dvTmp4]; omega)]
              exact ⟨Or.inl, fun h => h.elim id fun h' =>
                h'.elim (fun e => absurd e hc1) (fun e => absurd e hc2)⟩
        rw [h4c, hm c hc]
        constructor
        · rintro ((h0 | ⟨h2, hh2, he⟩) | he)
          · exact Or.inl h0
          · exact Or.inr ⟨h2, by omega, he⟩
          · exact Or.inr ⟨hf, by dsimp [hf]; omega, he⟩
        · rintro (h0 | ⟨h2, hh2, he⟩)
          · exact Or.inl (Or.inl h0)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hh2 with hlt | heq
            · exact Or.inl (Or.inr ⟨h2, hlt, he⟩)
            · have : h2 = hf := Fin.ext heq
              subst this; exact Or.inr he)
      (le_trans hcost hrem)
  refine ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm',
    fun c hc => ?_, hP.2⟩
  rw [hP.1 c hc]
  exact or_congr Iff.rfl ⟨fun ⟨h2, _, he⟩ => ⟨h2, he⟩, fun ⟨h2, he⟩ => ⟨h2, hd ▸ h2.isLt, he⟩⟩

private lemma evalMemStmt_hPackMarkPhiSelf {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP markPtr : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpM : graphP + 6 * (cf.nX * cf.G.d) ≤ markPtr)
    (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (i : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hI : wm dvI = i.val) (hP0 : wm dvP0 = markPtr)
    (hrem : packSelfCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiSelf m) wm om rem = some (wm', om, rem') ∧
      rem - packSelfCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ h1 h2 : Fin cf.G.d,
            c = packOutTagNat cf m i h1 ^^^ packOutTagNat cf m i h2 ∨
            c = packInTagNat cf m i h1 ^^^ packOutTagNat cf m i h2))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have hsh_w := packColor_shift_lt_w hJ_w
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  let clobs : List ℕ := [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4]
  let stepCost := 1450 * 2 ^ m + 1200
  have hcost : 2 ^ m * (stepCost + 174) + 126 ≤ packSelfCost m := by
    dsimp only [stepCost, packSelfCost]
    have : 2 ^ m * (1450 * 2 ^ m + 1200 + 174) ≤ 2 ^ m * (1450 * 2 ^ m + 1400) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.add_le_add this (by decide)
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ h1 : Fin cf.G.d, h1.val < k ∧ ∃ h2 : Fin cf.G.d,
          c = packOutTagNat cf m i h1 ^^^ packOutTagNat cf m i h2 ∨
          c = packInTagNat cf m i h1 ^^^ packOutTagNat cf m i h2))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackSetEntry m dvTmp1 dvI dvJ,
        hAssign dvTmp2 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 2)))),
        hAssign dvTmp3 (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 5)))),
        hPackMarkPhiSelfInner m ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hPackSetEntry_noStoreOut _ _ _ _
      · exact hAssign_noStoreOut _ _
      · exact hAssign_noStoreOut _ _
      · exact hPackMarkPhiSelfInner_noStoreOut m
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _ stepCost
      hbody_ns wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvJ]; omega) (by dsimp [dvJBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hJ hJB ⟨hm, hfr⟩ hwm' hrem' => by
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide)
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hI' : wm' dvI = i.val :=
          (hfr dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackSetEntry (R := R) (A := A) (u := u) (Dc := Dc)
            hw (dst := dvTmp1) (ixSlot := dvI) (hSlot := dvJ)
            (by decide) (by decide) (by decide) (by decide) (by omega) i.isLt hk
            (by rw [← hd]; omega) wm' om' rem' hwm' hG' hI' hJ
            (by dsimp [stepCost] at hrem'; omega)
        let hf : Fin cf.G.d := ⟨k, by omega⟩
        have hidx_lt : i.val * cf.G.d + hf.val < cf.nX * cf.G.d :=
          packEntry_idx_lt i.isLt hf.isLt
        set entry := graphP + 6 * (i.val * 2 ^ m + k)
        have hent_eq : entry = graphP + 6 * (i.val * cf.G.d + hf.val) := by
          dsimp only [entry, hf]; rw [hd]
        have ha2 : evalHExpr w R A Dc wm1 (eAdd (eV dvTmp1) (eC 2)) = some (entry + 2) :=
          evalHExpr_add (evalHExpr_var_eq hv1) (evalHExpr_const (by omega)) (by omega)
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
            (dst := dvTmp2) (e := ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 2))))
            (om := om') (rem := rem1) (by omega) (by simp [ePackExtractTag, HExpr.depth])
            ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩ hwm1
            ⟨⟨⟨⟨trivial, trivial⟩, entry + 2, ha2, by omega⟩, trivial⟩, trivial⟩
            (evalHExpr_ePackExtractTag hJ_w (evalHExpr_load ha2) (hwm1 _))
            (by dsimp [ePackExtractTag, hExprCost, stepCost] at hrem' ⊢; omega)
        dsimp only [ePackExtractTag, hExprCost] at hr2
        have hT1_2 : wm2 dvTmp1 = entry := (hfr2 dvTmp1 (by decide) (by decide)).trans hv1
        have ha5 : evalHExpr w R A Dc wm2 (eAdd (eV dvTmp1) (eC 5)) = some (entry + 5) :=
          evalHExpr_add (evalHExpr_var_eq hT1_2) (evalHExpr_const (by omega)) (by omega)
        obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
            (dst := dvTmp3) (e := ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC 5))))
            (om := om') (rem := rem2) (by omega) (by simp [ePackExtractTag, HExpr.depth])
            ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩ hwm2
            ⟨⟨⟨⟨trivial, trivial⟩, entry + 5, ha5, by omega⟩, trivial⟩, trivial⟩
            (evalHExpr_ePackExtractTag hJ_w (evalHExpr_load ha5) (hwm2 _))
            (by dsimp [ePackExtractTag, hExprCost, stepCost] at hrem' ⊢; omega)
        dsimp only [ePackExtractTag, hExprCost] at hr3
        have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → wm3 x = wm' x :=
          fun x hx hnot => (hfr3 x hx (fun h => hnot (by simp [h]))).trans
            ((hfr2 x hx (fun h => hnot (by simp [h]))).trans
              (hfr1 x hx (fun h => hnot (by simp [h]))))
        have hT2_3 : wm3 dvTmp2 = packOutTagNat cf m i hf := by
          rw [hfr3 dvTmp2 (by decide) (by decide), hv2,
            hfr1 _ (by omega) (by dsimp [dvTmp1]; omega),
            hfr _ (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega)),
            hent_eq, (hTbl i hf).2.2.1]
          rfl
        have hT3_3 : wm3 dvTmp3 = packInTagNat cf m i hf := by
          rw [hv3, hfr2 _ (by omega) (by dsimp [dvTmp2]; omega),
            hfr1 _ (by omega) (by dsimp [dvTmp1]; omega),
            hfr _ (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega)),
            hent_eq, (hTbl i hf).2.2.2.2.2]
          rfl
        have hTbl3 : PackGraphTblMem wm3 graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 =>
            (hkeep3 x (by omega) (packNotMem_of_ge300 (by decide) (by omega))).trans
              (hfr x (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega)))
        obtain ⟨wm4, rem4, hev4, hr4, _, hm4, hfr4⟩ :=
          evalMemStmt_hPackMarkPhiSelfInner (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpM hMJ_w
            (packOutTagNat_lt cf m i hf) (packInTagNat_lt cf m i hf) i wm3 om' rem3 hwm3
            ((hkeep3 dvCurGraph (by decide) (by decide)).trans hG') hTbl3
            ((hkeep3 dvI (by decide) (by decide)).trans hI')
            ((hkeep3 dvP0 (by decide) (by decide)).trans hP0')
            hT2_3 hT3_3 (by dsimp [packSelfInnerCost, stepCost] at hrem' ⊢; omega)
        have hstep_fr : ∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
            (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm4 x = wm' x := by
          intro x hx hnot hrg
          have hs1 : ([dvQ, dvQBnd, dvTmp4] : List ℕ) ⊆
              [dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] := by decide
          have hs2 : ([dvTmp1, dvTmp2, dvTmp3] : List ℕ) ⊆
              [dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] := by decide
          exact (hfr4 x hx (fun h => hnot (hs1 h)) hrg).trans
            (hkeep3 x hx (fun h => hnot (hs2 h)))
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2
            (hMemStmt_seq_eq (by omega) hwm2 hev3 hev4))
        refine ⟨wm4, rem4, hseq,
          packRem4 hr1 hr2 hr3 hr4 (by dsimp only [packSelfInnerCost, stepCost]; linarith only []),
          (hstep_fr dvJ (by decide) (by decide) (Or.inl (by dsimp [dvJ]; omega))).trans hJ,
          (hstep_fr dvJBnd (by decide) (by decide) (Or.inl (by dsimp [dvJBnd]; omega))).trans hJB,
          fun c hc => ?_, fun x hx hnot hrg => ?_⟩
        · rw [hm4 c hc, hkeep3 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega)), hm c hc]
          constructor
          · rintro ((h0 | ⟨h1, hh1, he⟩) | he)
            · exact Or.inl h0
            · exact Or.inr ⟨h1, by omega, he⟩
            · exact Or.inr ⟨hf, by dsimp [hf]; omega, he⟩
          · rintro (h0 | ⟨h1, hh1, he⟩)
            · exact Or.inl (Or.inl h0)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hh1 with hlt | heq
              · exact Or.inl (Or.inr ⟨h1, hlt, he⟩)
              · have : h1 = hf := Fin.ext heq
                subst this; exact Or.inr he
        · have hs : ([dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) ⊆ clobs := by decide
          exact (hstep_fr x hx (fun h => hnot (hs h)) hrg).trans (hfr x hx hnot hrg))
      (le_trans hcost hrem)
  refine ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm',
    fun c hc => ?_, hP.2⟩
  rw [hP.1 c hc]
  exact or_congr Iff.rfl ⟨fun ⟨h1, _, he⟩ => ⟨h1, he⟩, fun ⟨h1, he⟩ => ⟨h1, hd ▸ h1.isLt, he⟩⟩

private lemma evalMemStmt_hPackMarkPhiPairInner {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP markPtr base ta : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpM : graphP + 6 * (cf.nX * cf.G.d) ≤ markPtr)
    (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (hbase : base < lanePackJ (2 ^ m)) (hta : ta < lanePackJ (2 ^ m))
    (j : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hP0 : wm dvP0 = markPtr) (hT2 : wm dvTmp2 = j.val)
    (hT3 : wm dvTmp3 = base) (hT4 : wm dvTmp4 = ta)
    (hrem : packPairInnerCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiPairInner m) wm om rem = some (wm', om, rem') ∧
      rem - packPairInnerCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ b < 2 ^ m + 1, c = (base ^^^ ta) ^^^ packOptTagNat cf m j b))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp5] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have hd1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  let clobs : List ℕ := [dvE, dvEBnd, dvTmp5]
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ b < k, c = (base ^^^ ta) ^^^ packOptTagNat cf m j b))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackLoadOptTag m dvTmp5 dvTmp2 dvE,
        hStore (eAdd (eV dvP0)
          (eXor (eXor (eV dvTmp3) (eV dvTmp4)) (eV dvTmp5))) (eC 1) ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hPackLoadOptTag_noStoreOut _ _ _ _
      · exact hStore_noStoreOut _ _
  have hcost : (2 ^ m + 1) * (1300 + 174) + 126 ≤ packPairInnerCost m := by
    dsimp only [packPairInnerCost]; omega
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvE dvEBnd (by decide) (by decide) (by decide) (2 ^ m + 1) _ 1300
      hbody_ns wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvE]; omega) (by dsimp [dvEBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, hb, _⟩ => absurd hb (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hE hEB ⟨hm, hfr⟩ hwm' hrem' => by
        have hTbl' : PackGraphTblMem wm' graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 =>
            hfr x (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega))
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackLoadOptTag (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd (dst := dvTmp5) (vSlot := dvTmp2) (aSlot := dvE)
            (by decide) (by decide) (by decide) (by decide) (by decide) hJ_w hGp300 (by omega)
            j hk wm' om' rem' hwm'
            ((hfr dvCurGraph (by decide) (by decide)
              (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG)
            hTbl'
            ((hfr dvTmp2 (by decide) (by decide) (Or.inl (by dsimp [dvTmp2]; omega))).trans hT2)
            hE (by omega)
        set tb := packOptTagNat cf m j k
        have hval_lt : (base ^^^ ta) ^^^ tb < lanePackJ (2 ^ m) :=
          packColor_xor_lt_J (packColor_xor_lt_J hbase hta) (packOptTagNat_lt cf m j k)
        have hP0_1 : wm1 dvP0 = markPtr :=
          (hfr1 dvP0 (by decide) (by decide)).trans
            ((hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0)
        have hT3_1 : wm1 dvTmp3 = base :=
          (hfr1 dvTmp3 (by decide) (by decide)).trans
            ((hfr dvTmp3 (by decide) (by decide) (Or.inl (by dsimp [dvTmp3]; omega))).trans hT3)
        have hT4_1 : wm1 dvTmp4 = ta :=
          (hfr1 dvTmp4 (by decide) (by decide)).trans
            ((hfr dvTmp4 (by decide) (by decide) (Or.inl (by dsimp [dvTmp4]; omega))).trans hT4)
        have ha2 : evalHExpr w R A Dc wm1
            (eAdd (eV dvP0) (eXor (eXor (eV dvTmp3) (eV dvTmp4)) (eV dvTmp5))) =
            some (markPtr + ((base ^^^ ta) ^^^ tb)) :=
          evalHExpr_add (evalHExpr_var_eq hP0_1)
            (evalHExpr_xor (evalHExpr_xor (evalHExpr_var_eq hT3_1) (evalHExpr_var_eq hT4_1))
              (evalHExpr_var_eq hv1)) (by omega)
        obtain ⟨wm2, rem2, hev2, hr2, _, hv2, hfr2⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvP0) (eXor (eXor (eV dvTmp3) (eV dvTmp4)) (eV dvTmp5)))
            (valE := eC 1) (om := om') (rem := rem1) (by omega)
            (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide),
              ⟨⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩,
                packVIn h294 (by decide) (by decide)⟩⟩
            trivial hwm1 ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ trivial
            ha2 (evalHExpr_const (by omega)) (by dsimp [hExprCost]; omega)
        dsimp only [hExprCost] at hr2
        have hstep_fr : ∀ x, 32 ≤ x → x ≠ dvTmp5 →
            (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm2 x = wm' x :=
          fun x hx hne hrg => (hfr2 x hx (by omega)).trans (hfr1 x hx hne)
        refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm' hev1 hev2,
          packRem2 hr1 hr2 (by norm_num),
          (hstep_fr dvE (by decide) (by decide) (Or.inl (by dsimp [dvE]; omega))).trans hE,
          (hstep_fr dvEBnd (by decide) (by decide) (Or.inl (by dsimp [dvEBnd]; omega))).trans hEB,
          fun c hc => ?_,
          fun x hx hnot hrg => (hstep_fr x hx (fun h => hnot (by simp [clobs, h])) hrg).trans
            (hfr x hx hnot hrg)⟩
        by_cases hce : c = (base ^^^ ta) ^^^ tb
        · rw [hce, hv2]
          exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩, fun _ => by decide⟩
        · rw [hfr2 _ (by omega) (by omega), hfr1 _ (by omega) (by dsimp [dvTmp5]; omega), hm c hc]
          constructor
          · rintro (h0 | ⟨b, hb, he⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨b, by omega, he⟩
          · rintro (h0 | ⟨b, hb, he⟩)
            · exact Or.inl h0
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
              · exact Or.inr ⟨b, hlt, he⟩
              · exact absurd he hce)
      (le_trans hcost hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm', hP.1, hP.2⟩

private lemma evalMemStmt_hPackMarkPhiPair {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP markPtr base : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpM : graphP + 6 * (cf.nX * cf.G.d) ≤ markPtr)
    (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (hbase : base < lanePackJ (2 ^ m))
    (i j : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hI : wm dvI = i.val) (hP0 : wm dvP0 = markPtr)
    (hT2 : wm dvTmp2 = j.val) (hT3 : wm dvTmp3 = base)
    (hrem : packPairCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiPair m) wm om rem = some (wm', om, rem') ∧
      rem - packPairCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
            c = (base ^^^ packOptTagNat cf m i a) ^^^ packOptTagNat cf m j b))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvE, dvEBnd, dvTmp4, dvTmp5] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have hd1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  let clobs : List ℕ := [dvQ, dvQBnd, dvE, dvEBnd, dvTmp4, dvTmp5]
  let stepCost := 1500 * (2 ^ m + 1) + 1150
  have hcost : (2 ^ m + 1) * (stepCost + 174) + 126 ≤ packPairCost m := by
    dsimp only [stepCost, packPairCost]
    have : (2 ^ m + 1) * (1500 * (2 ^ m + 1) + 1150 + 174) ≤
        (2 ^ m + 1) * (1500 * (2 ^ m + 1) + 1350) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.add_le_add this (by decide)
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ a < k, ∃ b < 2 ^ m + 1,
          c = (base ^^^ packOptTagNat cf m i a) ^^^ packOptTagNat cf m j b))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackLoadOptTag m dvTmp4 dvI dvQ, hPackMarkPhiPairInner m ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hPackLoadOptTag_noStoreOut _ _ _ _
      · exact hPackMarkPhiPairInner_noStoreOut m
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvQ dvQBnd (by decide) (by decide) (by decide) (2 ^ m + 1) _ stepCost
      hbody_ns wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvQ]; omega) (by dsimp [dvQBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, ha, _⟩ => absurd ha (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hQ hQB ⟨hm, hfr⟩ hwm' hrem' => by
        have hTbl' : PackGraphTblMem wm' graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 =>
            hfr x (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega))
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide)
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackLoadOptTag (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd (dst := dvTmp4) (vSlot := dvI) (aSlot := dvQ)
            (by decide) (by decide) (by decide) (by decide) (by decide) hJ_w hGp300 (by omega)
            i hk wm' om' rem' hwm' hG' hTbl'
            ((hfr dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI)
            hQ (by dsimp [stepCost] at hrem'; omega)
        have hTbl1 : PackGraphTblMem wm1 graphP cf :=
          packGraphTblMem_frame hTbl' fun x hx1 _ =>
            hfr1 x (by omega) (by dsimp [dvTmp4]; omega)
        obtain ⟨wm2, rem2, hev2, hr2, _, hm2, hfr2⟩ :=
          evalMemStmt_hPackMarkPhiPairInner (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpM hMJ_w hbase
            (packOptTagNat_lt cf m i k) j wm1 om' rem1 hwm1
            ((hfr1 dvCurGraph (by decide) (by decide)).trans hG') hTbl1
            ((hfr1 dvP0 (by decide) (by decide)).trans
              ((hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0))
            ((hfr1 dvTmp2 (by decide) (by decide)).trans
              ((hfr dvTmp2 (by decide) (by decide) (Or.inl (by dsimp [dvTmp2]; omega))).trans hT2))
            ((hfr1 dvTmp3 (by decide) (by decide)).trans
              ((hfr dvTmp3 (by decide) (by decide) (Or.inl (by dsimp [dvTmp3]; omega))).trans hT3))
            hv1 (by dsimp [packPairInnerCost, stepCost] at hrem' ⊢; omega)
        have hstep_fr : ∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp4, dvTmp5] →
            (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm2 x = wm' x := by
          intro x hx hnot hrg
          have hs : ([dvE, dvEBnd, dvTmp5] : List ℕ) ⊆ [dvE, dvEBnd, dvTmp4, dvTmp5] := by decide
          exact (hfr2 x hx (fun h => hnot (hs h)) hrg).trans
            (hfr1 x hx (fun h => hnot (by simp [h])))
        refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm' hev1 hev2,
          packRem2 hr1 hr2 (by dsimp only [packPairInnerCost, stepCost]; linarith only []),
          (hstep_fr dvQ (by decide) (by decide) (Or.inl (by dsimp [dvQ]; omega))).trans hQ,
          (hstep_fr dvQBnd (by decide) (by decide) (Or.inl (by dsimp [dvQBnd]; omega))).trans hQB,
          fun c hc => ?_, fun x hx hnot hrg => ?_⟩
        · rw [hm2 c hc, hfr1 _ (by omega) (by dsimp [dvTmp4]; omega), hm c hc]
          constructor
          · rintro ((h0 | ⟨a, ha, he⟩) | he)
            · exact Or.inl h0
            · exact Or.inr ⟨a, by omega, he⟩
            · exact Or.inr ⟨k, Nat.lt_succ_self k, he⟩
          · rintro (h0 | ⟨a, ha, he⟩)
            · exact Or.inl (Or.inl h0)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
              · exact Or.inl (Or.inr ⟨a, hlt, he⟩)
              · exact Or.inr he
        · have hs : ([dvE, dvEBnd, dvTmp4, dvTmp5] : List ℕ) ⊆ clobs := by decide
          exact (hstep_fr x hx (fun h => hnot (hs h)) hrg).trans (hfr x hx hnot hrg))
      (le_trans hcost hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm', hP.1, hP.2⟩

private lemma evalMemStmt_hPackMarkPhiNbr {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m nbrOff displOff graphP phiPtr markPtr entry disp : ℕ}
    (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpP : graphP + 6 * (cf.nX * cf.G.d) ≤ phiPtr)
    (hPM : phiPtr + cf.nX ≤ markPtr) (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (he300 : 300 ≤ entry) (hen_w : entry + nbrOff < 2 ^ w) (hed_w : entry + displOff < 2 ^ w)
    (i j : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hT1 : wm dvTmp1 = entry) (hI : wm dvI = i.val)
    (hPP : wm dvPhiArrPtr = phiPtr) (hP0 : wm dvP0 = markPtr)
    (hJval : wm (entry + nbrOff) = j.val) (hDval : wm (entry + displOff) = disp)
    (hPhiLt : j.val < i.val → wm (phiPtr + j.val) < lanePackJ (2 ^ m))
    (hrem : packNbrCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiNbr m nbrOff displOff) wm om rem =
        some (wm', om, rem') ∧
      rem - packNbrCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          (j.val < i.val ∧ ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
            c = ((wm (phiPtr + j.val) ^^^ packTagOfDispl m disp) ^^^
              packOptTagNat cf m i a) ^^^ packOptTagNat cf m j b)))) ∧
      (∀ x, 32 ≤ x → x ∉ [dvQ, dvQBnd, dvE, dvEBnd, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have ha1 : evalHExpr w R A Dc wm (eAdd (eV dvTmp1) (eC nbrOff)) = some (entry + nbrOff) :=
    evalHExpr_add (evalHExpr_var_eq hT1) (evalHExpr_const (by omega)) hen_w
  obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvTmp2) (e := eLoad (eAdd (eV dvTmp1) (eC nbrOff)))
      (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), trivial⟩ hwm
      ⟨⟨trivial, trivial⟩, entry + nbrOff, ha1, by omega⟩
      (evalHExpr_load ha1) (by dsimp [hExprCost, packNbrCost] at hrem ⊢; omega)
  dsimp only [hExprCost] at hr1
  rw [hJval] at hv1
  have hI1 : wm1 dvI = i.val := (hfr1 dvI (by decide) (by decide)).trans hI
  have hult := evalHExpr_ult (w := w) (R := R) (A := A) (Dc := Dc)
    (evalHExpr_var_eq hv1) (evalHExpr_var_eq hI1)
  obtain ⟨wm2, rem2, hif, hr2, hwm2, hfr2⟩ :=
    hRun_hIfZero (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) (e := eUlt (eV dvTmp2) (eV dvI)) (sThen := .nop)
      (sElse := mSeqList
        [ hAssign dvTmp3 (eXor (eLoad (eAdd (eV dvPhiArrPtr) (eV dvTmp2)))
            (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC displOff))))),
          hPackMarkPhiPair m ])
      (om := om) (rem := rem1) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      hwm1 ⟨trivial, trivial⟩ hult (by dsimp [hExprCost, packNbrCost] at hrem ⊢; omega)
  dsimp only [hExprCost] at hr2
  by_cases hji : j.val < i.val
  · rw [if_pos hji, if_neg (by decide : (1 : ℕ) ≠ 0)] at hif
    have hPP_2 : wm2 dvPhiArrPtr = phiPtr :=
      (hfr2 dvPhiArrPtr (by decide)).trans
        ((hfr1 dvPhiArrPtr (by decide) (by decide)).trans hPP)
    have hT1_2 : wm2 dvTmp1 = entry :=
      (hfr2 dvTmp1 (by decide)).trans ((hfr1 dvTmp1 (by decide) (by decide)).trans hT1)
    have hT2_2 : wm2 dvTmp2 = j.val := (hfr2 dvTmp2 (by decide)).trans hv1
    have hj_lt := j.isLt
    have hpAddr : evalHExpr w R A Dc wm2 (eAdd (eV dvPhiArrPtr) (eV dvTmp2)) =
        some (phiPtr + j.val) :=
      evalHExpr_add (evalHExpr_var_eq hPP_2) (evalHExpr_var_eq hT2_2) (by omega)
    have hdAddr : evalHExpr w R A Dc wm2 (eAdd (eV dvTmp1) (eC displOff)) =
        some (entry + displOff) :=
      evalHExpr_add (evalHExpr_var_eq hT1_2) (evalHExpr_const (by omega)) hed_w
    have hp_eq : wm2 (phiPtr + j.val) = wm (phiPtr + j.val) :=
      (hfr2 _ (by omega)).trans (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega))
    have hd_eq : wm2 (entry + displOff) = disp :=
      ((hfr2 _ (by omega)).trans (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega))).trans hDval
    have hxor_ev := evalHExpr_xor (evalHExpr_load hpAddr)
      (evalHExpr_ePackExtractTag hJ_w (evalHExpr_load hdAddr) (hwm2 _))
    obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
        (dst := dvTmp3)
        (e := eXor (eLoad (eAdd (eV dvPhiArrPtr) (eV dvTmp2)))
          (ePackExtractTag m (eLoad (eAdd (eV dvTmp1) (eC displOff)))))
        (om := om) (rem := rem2) (by omega) (by simp [ePackExtractTag, HExpr.depth])
        ⟨⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩,
          ⟨⟨⟨packVIn h294 (by decide) (by decide), trivial⟩, trivial⟩, trivial⟩⟩
        hwm2
        ⟨⟨⟨trivial, trivial⟩, phiPtr + j.val, hpAddr, by omega⟩,
          ⟨⟨⟨⟨trivial, trivial⟩, entry + displOff, hdAddr, by omega⟩, trivial⟩, trivial⟩⟩
        hxor_ev (by dsimp [ePackExtractTag, hExprCost, packNbrCost] at hrem ⊢; omega)
    dsimp only [ePackExtractTag, hExprCost] at hr3
    rw [hp_eq, hd_eq] at hv3
    set base := wm (phiPtr + j.val) ^^^ packTagOfDispl m disp
    have hbase_lt : base < lanePackJ (2 ^ m) :=
      packColor_xor_lt_J (hPhiLt hji) (packTagOfDispl_lt m disp)
    have hkeep3 : ∀ x, 32 ≤ x → x ≠ dvTmp2 → x ≠ dvTmp3 → wm3 x = wm x :=
      fun x hx h2 h3 => (hfr3 x hx h3).trans ((hfr2 x hx).trans (hfr1 x hx h2))
    have hTbl3 : PackGraphTblMem wm3 graphP cf :=
      packGraphTblMem_frame hTbl fun x hx1 _ =>
        hkeep3 x (by omega) (by dsimp [dvTmp2]; omega) (by dsimp [dvTmp3]; omega)
    obtain ⟨wm4, rem4, hev4, hr4, hwm4, hm4, hfr4⟩ :=
      evalMemStmt_hPackMarkPhiPair (R := R) (A := A) (u := u) (Dc := Dc)
        hw hd hGp300 (by omega) hMJ_w hbase_lt i j wm3 om rem3 hwm3
        ((hkeep3 dvCurGraph (by decide) (by decide) (by decide)).trans hG) hTbl3
        ((hkeep3 dvI (by decide) (by decide) (by decide)).trans hI)
        ((hkeep3 dvP0 (by decide) (by decide) (by decide)).trans hP0)
        ((hfr3 dvTmp2 (by decide) (by decide)).trans hT2_2) hv3
        (by dsimp [packNbrCost] at hrem; omega)
    have hseq := hMemStmt_seq_eq (by omega) hwm hev1
      (hif.trans (hMemStmt_seq_eq (by omega) hwm2 hev3 hev4))
    refine ⟨wm4, rem4, hseq,
      packRem4 hr1 hr2 hr3 hr4 (by dsimp only [packNbrCost]; linarith only []),
      hwm4, fun c hc => ?_,
      fun x hx hnot hrg => ?_⟩
    · rw [hm4 c hc, hkeep3 _ (by omega) (by dsimp [dvTmp2]; omega) (by dsimp [dvTmp3]; omega)]
      exact or_congr Iff.rfl ⟨fun h => ⟨hji, h⟩, fun h => h.2⟩
    · have hs : ([dvQ, dvQBnd, dvE, dvEBnd, dvTmp4, dvTmp5] : List ℕ) ⊆
          [dvQ, dvQBnd, dvE, dvEBnd, dvTmp2, dvTmp3, dvTmp4, dvTmp5] := by decide
      exact (hfr4 x hx (fun h => hnot (hs h)) hrg).trans
        (hkeep3 x hx (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))
  · rw [if_neg hji, if_pos rfl] at hif
    have hnop : evalMemStmt w R A u Dc .nop wm2 om rem2 = some (wm2, om, rem2) := by
      rw [evalMemStmt]
    refine ⟨wm2, rem2, hMemStmt_seq_eq (by omega) hwm hev1 (hif.trans hnop),
      by dsimp [packNbrCost]; omega, hwm2, fun c _ => ?_,
      fun x hx hnot _ => (hfr2 x hx).trans (hfr1 x hx (fun h => hnot (by simp [h])))⟩
    rw [hfr2 _ (by omega), hfr1 _ (by omega) (by dsimp [dvTmp2]; omega)]
    exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 hji⟩

private lemma evalMemStmt_hPackMarkPhiNbrs {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {cf : CanonCfg} {m graphP phiPtr markPtr : ℕ} (hd : cf.G.d = 2 ^ m)
    (hGp300 : 300 ≤ graphP) (hGpP : graphP + 6 * (cf.nX * cf.G.d) ≤ phiPtr)
    (hPM : phiPtr + cf.nX ≤ markPtr) (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (i : Fin cf.nX) (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hG : wm dvCurGraph = graphP) (hTbl : PackGraphTblMem wm graphP cf)
    (hI : wm dvI = i.val) (hPP : wm dvPhiArrPtr = phiPtr) (hP0 : wm dvP0 = markPtr)
    (hPhiLt : ∀ j, j < i.val → wm (phiPtr + j) < lanePackJ (2 ^ m))
    (hrem : packNbrsCost m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hPackMarkPhiNbrs m) wm om rem = some (wm', om, rem') ∧
      rem - packNbrsCost m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
        (wm (markPtr + c) ≠ 0 ∨
          ∃ h : Fin cf.G.d,
            ((cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val ∧
              ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
                c = ((wm (phiPtr + (cf.eX.symm (cf.G.dst (cf.eX i, h))).val) ^^^
                  packOutTagNat cf m i h) ^^^ packOptTagNat cf m i a) ^^^
                  packOptTagNat cf m (cf.eX.symm (cf.G.dst (cf.eX i, h))) b) ∨
            ((cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val ∧
              ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
                c = ((wm (phiPtr + (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val) ^^^
                  packInTagNat cf m i h) ^^^ packOptTagNat cf m i a) ^^^
                  packOptTagNat cf m (cf.eX.symm (cf.G.inBase (cf.eX i) h).1) b)))) ∧
      (∀ x, 32 ≤ x →
        x ∉ [dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have hJ_w : lanePackJ (2 ^ m) < 2 ^ w := by omega
  have hsh_w := packColor_shift_lt_w hJ_w
  have hK := packColor_two_pow_add_two_lt_lanePackJ m
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  let clobs : List ℕ :=
    [dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]
  let nbrClobs : List ℕ := [dvQ, dvQBnd, dvE, dvEBnd, dvTmp2, dvTmp3, dvTmp4, dvTmp5]
  let stepCost := 2 * packPairCost m + 2100
  have hcost : 2 ^ m * (stepCost + 174) + 126 ≤ packNbrsCost m := by
    dsimp only [stepCost, packNbrsCost]
    have : 2 ^ m * (2 * packPairCost m + 2100 + 174) ≤
        2 ^ m * (2 * packPairCost m + 2300) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.add_le_add this (by decide)
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ c, c < lanePackJ (2 ^ m) → (wm' (markPtr + c) ≠ 0 ↔
      (wm (markPtr + c) ≠ 0 ∨
        ∃ h : Fin cf.G.d, h.val < k ∧
          (((cf.eX.symm (cf.G.dst (cf.eX i, h))).val < i.val ∧
            ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
              c = ((wm (phiPtr + (cf.eX.symm (cf.G.dst (cf.eX i, h))).val) ^^^
                packOutTagNat cf m i h) ^^^ packOptTagNat cf m i a) ^^^
                packOptTagNat cf m (cf.eX.symm (cf.G.dst (cf.eX i, h))) b) ∨
          ((cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val < i.val ∧
            ∃ a < 2 ^ m + 1, ∃ b < 2 ^ m + 1,
              c = ((wm (phiPtr + (cf.eX.symm (cf.G.inBase (cf.eX i) h).1).val) ^^^
                packInTagNat cf m i h) ^^^ packOptTagNat cf m i a) ^^^
                packOptTagNat cf m (cf.eX.symm (cf.G.inBase (cf.eX i) h).1) b))))) ∧
    (∀ x, 32 ≤ x → x ∉ clobs →
      (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList [hPackSetEntry m dvTmp1 dvI dvJ,
      hPackMarkPhiNbr m 0 2, hPackMarkPhiNbr m 3 5]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hPackSetEntry_noStoreOut _ _ _ _
      · exact hPackMarkPhiNbr_noStoreOut m 0 2
      · exact hPackMarkPhiNbr_noStoreOut m 3 5
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZeroConst (R := R) (A := A) (u := u) (Dc := Dc)
      hw dvJ dvJBnd (by decide) (by decide) (by decide) (2 ^ m) _ stepCost
      hbody_ns wm om rem hwm (by omega) P
      (fun k wm₁ wm₂ heq ⟨hm, hfr⟩ =>
        ⟨fun c hc => by
          rw [← heq _ (by omega) (by dsimp [dvJ]; omega) (by dsimp [dvJBnd]; omega)]
          exact hm c hc,
         fun x hx hnot hrg => (heq x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (by simp [clobs, h]))).symm.trans (hfr x hx hnot hrg)⟩)
      ⟨fun _ _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩,
       fun _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hJ hJB ⟨hm, hfr⟩ hwm' hrem' => by
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide)
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hI' : wm' dvI = i.val :=
          (hfr dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have hPP' : wm' dvPhiArrPtr = phiPtr :=
          (hfr dvPhiArrPtr (by decide) (by decide)
            (Or.inl (by dsimp [dvPhiArrPtr]; omega))).trans hPP
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
          evalMemStmt_hPackSetEntry (R := R) (A := A) (u := u) (Dc := Dc)
            hw (dst := dvTmp1) (ixSlot := dvI) (hSlot := dvJ)
            (by decide) (by decide) (by decide) (by decide) (by omega) i.isLt hk
            (by rw [← hd]; omega) wm' om' rem' hwm' hG' hI' hJ
            (by dsimp [stepCost] at hrem'; omega)
        let hf : Fin cf.G.d := ⟨k, by omega⟩
        have hidx_lt : i.val * cf.G.d + hf.val < cf.nX * cf.G.d :=
          packEntry_idx_lt i.isLt hf.isLt
        set entry := graphP + 6 * (i.val * 2 ^ m + k)
        have hent_eq : entry = graphP + 6 * (i.val * cf.G.d + hf.val) := by
          dsimp only [entry, hf]; rw [hd]
        have hrow := hTbl i hf
        set jOut : Fin cf.nX := cf.eX.symm (cf.G.dst (cf.eX i, hf))
        set jIn : Fin cf.nX := cf.eX.symm (cf.G.inBase (cf.eX i) hf).1
        have hkeep1 : ∀ x, 300 ≤ x → x < markPtr → wm1 x = wm x :=
          fun x hx1 hx2 => (hfr1 x (by omega) (by dsimp [dvTmp1]; omega)).trans
            (hfr x (by omega) (packNotMem_of_ge300 (by decide) hx1) (Or.inl hx2))
        have hTbl1 : PackGraphTblMem wm1 graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 => hkeep1 x (by omega) (by omega)
        have hjOut_lt := jOut.isLt
        have hjIn_lt := jIn.isLt
        have he0 : wm1 (entry + 0) = jOut.val := by
          rw [hkeep1 _ (by omega) (by omega), Nat.add_zero, hent_eq]; exact hrow.1
        have he2 : wm1 (entry + 2) = (finVecEquiv cf.G.L (cf.G.displ (cf.eX i, hf))).val := by
          rw [hkeep1 _ (by omega) (by omega), hent_eq]; exact hrow.2.2.1
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hm2, hfr2⟩ :=
          evalMemStmt_hPackMarkPhiNbr (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpP hPM hMJ_w
            (by omega) (by omega) (by omega) i jOut wm1 om' rem1 hwm1
            ((hfr1 dvCurGraph (by decide) (by decide)).trans hG') hTbl1 hv1
            ((hfr1 dvI (by decide) (by decide)).trans hI')
            ((hfr1 dvPhiArrPtr (by decide) (by decide)).trans hPP')
            ((hfr1 dvP0 (by decide) (by decide)).trans hP0')
            he0 he2
            (fun hj => by rw [hkeep1 _ (by omega) (by omega)]; exact hPhiLt jOut.val hj)
            (by dsimp [packNbrCost, stepCost] at hrem' ⊢; omega)
        have hkeep2 : ∀ x, 300 ≤ x → x < markPtr → wm2 x = wm x :=
          fun x hx1 hx2 => (hfr2 x (by omega) (packNotMem_of_ge300 (by decide) hx1)
            (Or.inl hx2)).trans (hkeep1 x hx1 hx2)
        have hTbl2 : PackGraphTblMem wm2 graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 => hkeep2 x (by omega) (by omega)
        have he3 : wm2 (entry + 3) = jIn.val := by
          rw [hkeep2 _ (by omega) (by omega), hent_eq]; exact hrow.2.2.2.1
        have he5 : wm2 (entry + 5) =
            (finVecEquiv cf.G.L (cf.G.displ (cf.G.inBase (cf.eX i) hf))).val := by
          rw [hkeep2 _ (by omega) (by omega), hent_eq]; exact hrow.2.2.2.2.2
        obtain ⟨wm3, rem3, hev3, hr3, _, hm3, hfr3⟩ :=
          evalMemStmt_hPackMarkPhiNbr (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpP hPM hMJ_w
            (by omega) (by omega) (by omega) i jIn wm2 om' rem2 hwm2
            ((hfr2 dvCurGraph (by decide) (by decide)
              (Or.inl (by dsimp [dvCurGraph]; omega))).trans
              ((hfr1 dvCurGraph (by decide) (by decide)).trans hG'))
            hTbl2
            ((hfr2 dvTmp1 (by decide) (by decide)
              (Or.inl (by dsimp [dvTmp1]; omega))).trans hv1)
            ((hfr2 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans
              ((hfr1 dvI (by decide) (by decide)).trans hI'))
            ((hfr2 dvPhiArrPtr (by decide) (by decide)
              (Or.inl (by dsimp [dvPhiArrPtr]; omega))).trans
              ((hfr1 dvPhiArrPtr (by decide) (by decide)).trans hPP'))
            ((hfr2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans
              ((hfr1 dvP0 (by decide) (by decide)).trans hP0'))
            he3 he5
            (fun hj => by rw [hkeep2 _ (by omega) (by omega)]; exact hPhiLt jIn.val hj)
            (by dsimp [packNbrCost, stepCost] at hrem' hr2 ⊢; omega)
        have hstep_fr : ∀ x, 32 ≤ x → x ≠ dvTmp1 → x ∉ nbrClobs →
            (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm3 x = wm' x :=
          fun x hx h1 hn hrg => (hfr3 x hx hn hrg).trans
            ((hfr2 x hx hn hrg).trans (hfr1 x hx h1))
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2 hev3)
        refine ⟨wm3, rem3, hseq,
          packRem3 hr1 hr2 hr3 (by dsimp only [packNbrCost, stepCost]; linarith only []),
          (hstep_fr dvJ (by decide) (by decide) (by decide)
            (Or.inl (by dsimp [dvJ]; omega))).trans hJ,
          (hstep_fr dvJBnd (by decide) (by decide) (by decide)
            (Or.inl (by dsimp [dvJBnd]; omega))).trans hJB,
          fun c hc => ?_, fun x hx hnot hrg => ?_⟩
        · rw [hm3 c hc, hm2 c hc, hfr1 _ (by omega) (by dsimp [dvTmp1]; omega), hm c hc,
            hkeep1 (phiPtr + jOut.val) (by omega) (by omega),
            hkeep2 (phiPtr + jIn.val) (by omega) (by omega)]
          constructor
          · rintro (((h0 | ⟨h, hhk, hh⟩) | ho) | hi')
            · exact Or.inl h0
            · exact Or.inr ⟨h, by omega, hh⟩
            · exact Or.inr ⟨hf, by dsimp [hf]; omega, Or.inl ho⟩
            · exact Or.inr ⟨hf, by dsimp [hf]; omega, Or.inr hi'⟩
          · rintro (h0 | ⟨h, hhk, hh⟩)
            · exact Or.inl (Or.inl (Or.inl h0))
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hhk with hlt | heq
              · exact Or.inl (Or.inl (Or.inr ⟨h, hlt, hh⟩))
              · have : h = hf := Fin.ext heq
                subst this
                exact hh.elim (fun ho => Or.inl (Or.inr ho)) Or.inr
        · have hs : nbrClobs ⊆ clobs := by decide
          exact (hstep_fr x hx (fun h => hnot (by simp [clobs, h]))
            (fun h => hnot (hs h)) hrg).trans (hfr x hx hnot hrg))
      (le_trans hcost hrem)
  refine ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost rem) hr, hwm',
    fun c hc => ?_, hP.2⟩
  rw [hP.1 c hc]
  exact or_congr Iff.rfl ⟨fun ⟨h, _, hh⟩ => ⟨h, hh⟩, fun ⟨h, hh⟩ => ⟨h, hd ▸ h.isLt, hh⟩⟩

/-- Correctness and linear-time fuel bound for `hBuildCanonPhi m`. -/
lemma evalMemStmt_hBuildCanonPhi {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'')
    (graphP phiPtr markPtr : ℕ)
    (hGp300 : 300 ≤ graphP) (hGpP : graphP + 6 * (cf.nX * cf.G.d) ≤ phiPtr)
    (hPM : phiPtr + cf.nX ≤ markPtr) (hMJ_w : markPtr + lanePackJ (2 ^ m) < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hG : wm dvCurGraph = graphP)
    (hPP : wm dvPhiArrPtr = phiPtr) (hP0 : wm dvP0 = markPtr)
    (hTbl : PackGraphTblMem wm graphP cf)
    (hrem : buildCanonPhiCost cf.nX m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildCanonPhi m) wm om rem = some (wm', om, rem') ∧
      rem - buildCanonPhiCost cf.nX m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ i : Fin cf.nX,
        wm' (phiPtr + i.val) =
          (canonPhiFin (canonPackSetup0 cf.G hd hL cf.eX) cf.eX (cf.eX i)).val) ∧
      (∀ x, 32 ≤ x → x ∉ buildCanonPhiClobs →
        (x < phiPtr ∨ phiPtr + cf.nX ≤ x) →
        (x < markPtr ∨ markPtr + lanePackJ (2 ^ m) ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  let P₀ := canonPackSetup0 cf.G hd hL cf.eX
  let J := lanePackJ (2 ^ m)
  let stepCost := packZeroCost J + packSelfCost m + packNbrsCost m + packScanCost J + 160
  have htot : cf.nX * (stepCost + 174) + 126 ≤ buildCanonPhiCost cf.nX m := by
    have hs : stepCost + 174 ≤ 3500 * J := packPhi_step_cost_le m
    have hm : cf.nX * (stepCost + 174) ≤ cf.nX * (3500 * J) := Nat.mul_le_mul_left _ hs
    dsimp only [buildCanonPhiCost, J] at hm ⊢
    exact Nat.add_le_add hm (by decide)
  let innerClobs : List ℕ :=
    [dvJ, dvJBnd, dvQ, dvQBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5]
  let P : ℕ → (ℕ → ℕ) → Prop := fun k wm' =>
    (∀ j (hj : j < k) (hjn : j < cf.nX),
      wm' (phiPtr + j) = (canonPhiFin P₀ cf.eX (cf.eX ⟨j, hjn⟩)).val) ∧
    (∀ x, 32 ≤ x → x ∉ buildCanonPhiClobs →
      (x < phiPtr ∨ phiPtr + cf.nX ≤ x) →
      (x < markPtr ∨ markPtr + J ≤ x) → wm' x = wm x)
  have hbody_ns : (mSeqList
      [ hPackZeroMark J, hPackMarkPhiSelf m, hPackMarkPhiNbrs m, hPackScanMinZero J,
        hStore (eAdd (eV dvPhiArrPtr) (eV dvI)) (eV dvTmp1) ]).NoStoreOut = true :=
    MemStmt.noStoreOut_mSeqList _ fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hPackZeroMark_noStoreOut _
      · exact hPackMarkPhiSelf_noStoreOut m
      · exact hPackMarkPhiNbrs_noStoreOut m
      · exact hPackScanMinZero_noStoreOut _
      · exact hStore_noStoreOut _ _
  obtain ⟨wm', rem', hev, hr, hwm', hP⟩ :=
    hPackForZero_run (R := R) (A := A) (u := u) (Dc := Dc)
      (by omega) dvI dvIBnd
      (packVIn h294 (by decide) (by decide)) (packVIn h294 (by decide) (by decide)) (by decide)
      (eV dvCurNX) _ stepCost hbody_ns (by simp [HExpr.depth])
      (packVIn h294 (by decide) (by decide)) (by dsimp [hExprCost]; omega)
      wm om rem cf.nX hwm (by omega)
      (fun wm1 h1 => ⟨trivial, evalHExpr_var_eq ((h1 dvCurNX (by decide) (by decide)).trans hNX)⟩)
      P
      (fun k wm₁ wm₂ heq ⟨hp, hfr⟩ =>
        ⟨fun j hj hjn => (heq _ (by omega) (by dsimp [dvI]; omega)
            (by dsimp [dvIBnd]; omega)).symm.trans (hp j hj hjn),
         fun x hx hnot hrP hrM => (heq x hx
            (fun h => hnot (by simp [buildCanonPhiClobs, h]))
            (fun h => hnot (by simp [buildCanonPhiClobs, h]))).symm.trans
              (hfr x hx hnot hrP hrM)⟩)
      ⟨fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
      (fun k wm' om' rem' hk hI hIB ⟨hphi, hfr⟩ hwm' hrem' => by
        let i : Fin cf.nX := ⟨k, hk⟩
        have hG' : wm' dvCurGraph = graphP :=
          (hfr dvCurGraph (by decide) (by decide) (Or.inl (by dsimp [dvCurGraph]; omega))
            (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG
        have hPP' : wm' dvPhiArrPtr = phiPtr :=
          (hfr dvPhiArrPtr (by decide) (by decide) (Or.inl (by dsimp [dvPhiArrPtr]; omega))
            (Or.inl (by dsimp [dvPhiArrPtr]; omega))).trans hPP
        have hP0' : wm' dvP0 = markPtr :=
          (hfr dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))
            (Or.inl (by dsimp [dvP0]; omega))).trans hP0
        have hTbl' : PackGraphTblMem wm' graphP cf :=
          packGraphTblMem_frame hTbl fun x hx1 hx2 =>
            hfr x (by omega) (packNotMem_of_ge300 (by decide) (by omega))
              (Or.inl (by omega)) (Or.inl (by omega))
        obtain ⟨wm1, rem1, hev1, hr1, hwm1, hz1, hfr1⟩ :=
          evalMemStmt_hPackZeroMark (R := R) (A := A) (u := u) (Dc := Dc)
            hw J markPtr (by omega) hMJ_w wm' om' rem' hwm' hP0'
            (by dsimp [stepCost] at hrem'; omega)
        have hTbl1 : PackGraphTblMem wm1 graphP cf :=
          packGraphTblMem_frame hTbl' fun x hx1 hx2 =>
            hfr1 x (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega))
        obtain ⟨wm2, rem2, hev2, hr2, hwm2, hm2, hfr2⟩ :=
          evalMemStmt_hPackMarkPhiSelf (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 (by omega) hMJ_w i wm1 om' rem1 hwm1
            ((hfr1 dvCurGraph (by decide) (by decide)
              (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG')
            hTbl1
            ((hfr1 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI)
            ((hfr1 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0')
            (by dsimp [stepCost] at hrem'; omega)
        have hkeep2 : ∀ x, 32 ≤ x →
            x ∉ [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] →
            (x < markPtr ∨ markPtr + J ≤ x) → wm2 x = wm' x := by
          intro x hx hnot hrg
          have hs : ([dvJ, dvJBnd] : List ℕ) ⊆
              [dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] := by decide
          exact (hfr2 x hx hnot hrg).trans (hfr1 x hx (fun h => hnot (hs h)) hrg)
        have hTbl2 : PackGraphTblMem wm2 graphP cf :=
          packGraphTblMem_frame hTbl' fun x hx1 hx2 =>
            hkeep2 x (by omega) (packNotMem_of_ge300 (by decide) (by omega)) (Or.inl (by omega))
        have hphi2 : ∀ j (hj : j < k),
            wm2 (phiPtr + j) = (canonPhiFin P₀ cf.eX (cf.eX ⟨j, by omega⟩)).val :=
          fun j hj => (hkeep2 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega))
            (Or.inl (by omega))).trans (hphi j hj (by omega))
        obtain ⟨wm3, rem3, hev3, hr3, hwm3, hm3, hfr3⟩ :=
          evalMemStmt_hPackMarkPhiNbrs (R := R) (A := A) (u := u) (Dc := Dc)
            hw hd hGp300 hGpP hPM hMJ_w i wm2 om' rem2 hwm2
            ((hkeep2 dvCurGraph (by decide) (by decide)
              (Or.inl (by dsimp [dvCurGraph]; omega))).trans hG')
            hTbl2
            ((hkeep2 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI)
            ((hkeep2 dvPhiArrPtr (by decide) (by decide)
              (Or.inl (by dsimp [dvPhiArrPtr]; omega))).trans hPP')
            ((hkeep2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0')
            (fun j hj => by rw [hphi2 j hj]; exact Fin.isLt _)
            (by dsimp [stepCost] at hrem'; omega)
        have hP0_3 : wm3 dvP0 = markPtr :=
          (hfr3 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans
            ((hkeep2 dvP0 (by decide) (by decide) (Or.inl (by dsimp [dvP0]; omega))).trans hP0')
        obtain ⟨wm4, rem4, hev4, hr4, hwm4, hle4, hz4, hnz4, hfr4⟩ :=
          evalMemStmt_hPackScanMinZero (R := R) (A := A) (u := u) (Dc := Dc)
            hw J markPtr (by omega) hMJ_w wm3 om' rem3 hwm3 hP0_3
            (by dsimp [stepCost] at hrem'; omega)
        let prev : (j : Fin i.val) → Fin (lanePackJ (2 ^ P₀.m)) :=
          fun j => canonPhiFin P₀ cf.eX (cf.eX ⟨j.val, lt_trans j.isLt hk⟩)
        have hmark3 : ∀ c : Fin J,
            wm3 (markPtr + c.val) ≠ 0 ↔ isBadPhi P₀ cf.eX i prev c = true := by
          intro c
          rw [hm3 c.val c.isLt, hm2 c.val c.isLt, hz1 c.val c.isLt,
            isBadPhi_eq_true_iff cf P₀ i prev c]
          simp only [ne_eq, not_true_eq_false, false_or]
          refine or_congr Iff.rfl (exists_congr fun h => or_congr ?_ ?_)
          · constructor
            · rintro ⟨hj, a, ha, b, hb, heq⟩
              rw [hphi2 _ hj] at heq
              exact ⟨hj, a, by omega, b, by omega, heq⟩
            · rintro ⟨hj, a, ha, b, hb, heq⟩
              exact ⟨hj, a, by omega, b, by omega, by rw [hphi2 _ hj]; exact heq⟩
          · constructor
            · rintro ⟨hj, a, ha, b, hb, heq⟩
              rw [hphi2 _ hj] at heq
              exact ⟨hj, a, by omega, b, by omega, heq⟩
            · rintro ⟨hj, a, ha, b, hb, heq⟩
              exact ⟨hj, a, by omega, b, by omega, by rw [hphi2 _ hj]; exact heq⟩
        have hbest : wm4 dvTmp1 = (canonPhiFin P₀ cf.eX (cf.eX i)).val := by
          have hs := packScan_eq_findFinFalse (isBadPhi P₀ cf.eX i prev)
            (exists_not_isBadPhi P₀ cf.eX i prev) hmark3 hle4 hz4 hnz4
          rw [hs]
          unfold canonPhiFin
          rw [cf.eX.symm_apply_apply,
            greedyFinRec_eq_findFinFalse (isBadPhi P₀ cf.eX)
              (exists_not_isBadPhi P₀ cf.eX) i prev
              (fun j => by
                dsimp only [prev, canonPhiFin]
                rw [cf.eX.symm_apply_apply])]
        have hkeep4 : ∀ x, 32 ≤ x → x ∉ innerClobs →
            (x < markPtr ∨ markPtr + J ≤ x) → wm4 x = wm' x := by
          intro x hx hnot hrg
          have hs4 : ([dvJ, dvJBnd, dvTmp1, dvTmp2] : List ℕ) ⊆ innerClobs := by decide
          have hs2 : ([dvJ, dvJBnd, dvQ, dvQBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4] : List ℕ) ⊆
              innerClobs := by decide
          exact (hfr4 x hx (fun h => hnot (hs4 h))).trans
            ((hfr3 x hx hnot hrg).trans (hkeep2 x hx (fun h => hnot (hs2 h)) hrg))
        have hPP_4 : wm4 dvPhiArrPtr = phiPtr :=
          (hkeep4 dvPhiArrPtr (by decide) (by decide)
            (Or.inl (by dsimp [dvPhiArrPtr]; omega))).trans hPP'
        have hI_4 : wm4 dvI = k :=
          (hkeep4 dvI (by decide) (by decide) (Or.inl (by dsimp [dvI]; omega))).trans hI
        have ha5 : evalHExpr w R A Dc wm4 (eAdd (eV dvPhiArrPtr) (eV dvI)) =
            some (phiPtr + k) :=
          evalHExpr_add (evalHExpr_var_eq hPP_4) (evalHExpr_var_eq hI_4) (by omega)
        obtain ⟨wm5, rem5, hev5, hr5, _, hv5, hfr5⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc)
            (addrE := eAdd (eV dvPhiArrPtr) (eV dvI)) (valE := eV dvTmp1)
            (om := om') (rem := rem4) (by omega)
            (by simp [HExpr.depth]) (by simp [HExpr.depth])
            ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
            (packVIn h294 (by decide) (by decide)) hwm4 ⟨trivial, trivial⟩ trivial
            ha5 (evalHExpr_var dvTmp1) (by dsimp [hExprCost, stepCost] at hrem' ⊢; omega)
        dsimp only [hExprCost] at hr5
        have hseq := hMemStmt_seq_eq (by omega) hwm' hev1
          (hMemStmt_seq_eq (by omega) hwm1 hev2
            (hMemStmt_seq_eq (by omega) hwm2 hev3
              (hMemStmt_seq_eq (by omega) hwm3 hev4 hev5)))
        refine ⟨wm5, rem5, hseq,
          packRem5 hr1 hr2 hr3 hr4 hr5 (by dsimp only [stepCost]; linarith only []),
          (hfr5 dvI (by decide) (by dsimp [dvI]; omega)).trans hI_4,
          (hfr5 dvIBnd (by decide) (by dsimp [dvIBnd]; omega)).trans
            ((hkeep4 dvIBnd (by decide) (by decide)
              (Or.inl (by dsimp [dvIBnd]; omega))).trans hIB),
          fun j hj hjn => ?_, fun x hx hnot hrP hrM => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact (hfr5 _ (by omega) (by omega)).trans
              ((hkeep4 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega))
                (Or.inl (by omega))).trans (hphi j hlt hjn))
          · exact hv5.trans hbest
        · have hs : innerClobs ⊆ buildCanonPhiClobs := by decide
          exact (hfr5 x hx (by omega)).trans
            ((hkeep4 x hx (fun h => hnot (hs h)) hrM).trans (hfr x hx hnot hrP hrM)))
      (le_trans htot hrem)
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left htot rem) hr, hwm',
    fun i => hP.1 i.val i.isLt i.isLt, hP.2⟩

/-! ### §8: Top-Level `evalMemStmt_hBuildPackColor` -/

/-- Correctness, allocation, frame, and linear-time fuel bound for `hBuildPackColor m`,
stated directly over the base-graph table clause `PackGraphTblMem`. -/
lemma evalMemStmt_hBuildPackColor {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {m L'' : ℕ} (hd : cf.G.d = 2 ^ m)
    (hL : cf.G.L = lanePackBits m + L'')
    (graphP hp0 : ℕ) (hGp300 : 300 ≤ graphP)
    (hGpEnd : graphP + 6 * (cf.nX * cf.G.d) ≤ hp0)
    (hEnd_w : hp0 + packColorHeapSz cf.nX m < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hNX : wm dvCurNX = cf.nX) (hG : wm dvCurGraph = graphP) (hHp : wm dvHeap = hp0)
    (hTbl : PackGraphTblMem wm graphP cf)
    (hrem : packColorCost cf.nX m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackColor m) wm om rem = some (wm', om, rem') ∧
      rem - packColorCost cf.nX m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvColArrPtr = hp0 ∧
      wm' dvPhiArrPtr = hp0 + cf.nX ∧
      wm' dvHeap = hp0 + packColorHeapSz cf.nX m ∧
      PackColorMem wm' hp0 (hp0 + cf.nX) cf hd hL ∧
      (∀ x, 32 ≤ x → x ∉ packColorClobs →
        (x < hp0 ∨ hp0 + packColorHeapSz cf.nX m ≤ x) → wm' x = wm x) := by
  have h512 := pack_512_le hw
  have h294 : 294 ≤ 2 ^ w := by omega
  have hK_lt_J := packColor_two_pow_add_two_lt_lanePackJ m
  have htot := packColor_total_cost_le cf.nX m
  have hsz : packColorHeapSz cf.nX m = 2 * cf.nX + lanePackJ (2 ^ m) := rfl
  obtain ⟨wm1, rem1, hev1, hr1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvColArrPtr) (e := eV dvHeap) (om := om) (rem := rem) (by omega)
      (by simp [HExpr.depth]) (packVIn h294 (by decide) (by decide)) hwm trivial
      (evalHExpr_var_eq hHp) (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr1
  have hNX1 : wm1 dvCurNX = cf.nX := (hfr1 dvCurNX (by decide) (by decide)).trans hNX
  obtain ⟨wm2, rem2, hev2, hr2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvPhiArrPtr) (e := eAdd (eV dvColArrPtr) (eV dvCurNX))
      (om := om) (rem := rem1) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      hwm1 ⟨trivial, trivial⟩
      (evalHExpr_add (evalHExpr_var_eq hv1) (evalHExpr_var_eq hNX1) (by omega))
      (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr2
  have hNX2 : wm2 dvCurNX = cf.nX := (hfr2 dvCurNX (by decide) (by decide)).trans hNX1
  obtain ⟨wm3, rem3, hev3, hr3, hwm3, hv3, hfr3⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvP0) (e := eAdd (eV dvPhiArrPtr) (eV dvCurNX))
      (om := om) (rem := rem2) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), packVIn h294 (by decide) (by decide)⟩
      hwm2 ⟨trivial, trivial⟩
      (evalHExpr_add (evalHExpr_var_eq hv2) (evalHExpr_var_eq hNX2) (by omega))
      (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr3
  have hv3' : wm3 dvP0 = hp0 + 2 * cf.nX := by omega
  obtain ⟨wm4, rem4, hev4, hr4, hwm4, hv4, hfr4⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc)
      (dst := dvHeap) (e := eAdd (eV dvP0) (eC (lanePackJ (2 ^ m))))
      (om := om) (rem := rem3) (by omega) (by simp [HExpr.depth])
      ⟨packVIn h294 (by decide) (by decide), trivial⟩ hwm3 ⟨trivial, trivial⟩
      (evalHExpr_add (evalHExpr_var_eq hv3') (evalHExpr_const (by omega)) (by omega))
      (by dsimp [hExprCost]; omega)
  dsimp only [hExprCost] at hr4
  have hv4' : wm4 dvHeap = hp0 + packColorHeapSz cf.nX m := by omega
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvHeap, dvColArrPtr, dvPhiArrPtr, dvP0] → wm4 x = wm x :=
    fun x hx hnot => (hfr4 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr3 x hx (fun h => hnot (by simp [h]))).trans
        ((hfr2 x hx (fun h => hnot (by simp [h]))).trans
          (hfr1 x hx (fun h => hnot (by simp [h])))))
  have hCP4 : wm4 dvColArrPtr = hp0 :=
    (hfr4 dvColArrPtr (by decide) (by decide)).trans
      ((hfr3 dvColArrPtr (by decide) (by decide)).trans
        ((hfr2 dvColArrPtr (by decide) (by decide)).trans hv1))
  have hPP4 : wm4 dvPhiArrPtr = hp0 + cf.nX :=
    (hfr4 dvPhiArrPtr (by decide) (by decide)).trans
      ((hfr3 dvPhiArrPtr (by decide) (by decide)).trans hv2)
  have hP0_4 : wm4 dvP0 = hp0 + 2 * cf.nX :=
    (hfr4 dvP0 (by decide) (by decide)).trans hv3'
  have hNX4 : wm4 dvCurNX = cf.nX := (hkeep4 dvCurNX (by decide) (by decide)).trans hNX
  have hG4 : wm4 dvCurGraph = graphP := (hkeep4 dvCurGraph (by decide) (by decide)).trans hG
  have hTbl4 : PackGraphTblMem wm4 graphP cf :=
    packGraphTblMem_frame hTbl fun x hx1 _ =>
      hkeep4 x (by omega) (packNotMem_of_ge300 (by decide) (by omega))
  set markPtr := hp0 + 2 * cf.nX
  obtain ⟨wm5, rem5, hev5, hr5, hwm5, hcol5, hfr5⟩ :=
    evalMemStmt_hBuildCanonCol (R := R) (A := A) (u := u) (Dc := Dc)
      hw cf hd graphP hp0 markPtr hGp300 hGpEnd
      (by omega) (by omega) wm4 om rem4 hwm4 hNX4 hG4 hCP4 hP0_4 hTbl4 (by omega)
  have hTbl5 : PackGraphTblMem wm5 graphP cf :=
    packGraphTblMem_frame hTbl4 fun x hx1 hx2 =>
      hfr5 x (by omega) (packNotMem_of_ge300 (by decide) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
  have hsc5 : ∀ s, 32 ≤ s → s < 294 → s ∉ buildCanonColClobs → wm5 s = wm4 s :=
    fun s h1 h2 hn => hfr5 s h1 hn (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨wm6, rem6, hev6, hr6, hwm6, hphi6, hfr6⟩ :=
    evalMemStmt_hBuildCanonPhi (R := R) (A := A) (u := u) (Dc := Dc)
      hw cf hd hL graphP (hp0 + cf.nX) markPtr hGp300
      (by omega) (by omega) (by omega) wm5 om rem5 hwm5
      ((hsc5 dvCurNX (by decide) (by decide) (by decide)).trans hNX4)
      ((hsc5 dvCurGraph (by decide) (by decide) (by decide)).trans hG4)
      ((hsc5 dvPhiArrPtr (by decide) (by decide) (by decide)).trans hPP4)
      ((hsc5 dvP0 (by decide) (by decide) (by decide)).trans hP0_4)
      hTbl5 (by omega)
  have hsc6 : ∀ s, 32 ≤ s → s < 294 → s ∉ buildCanonPhiClobs → wm6 s = wm5 s :=
    fun s h1 h2 hn => hfr6 s h1 hn (Or.inl (by omega)) (Or.inl (by omega))
  have hseq := hMemStmt_seq_eq (by omega) hwm hev1
    (hMemStmt_seq_eq (by omega) hwm1 hev2
      (hMemStmt_seq_eq (by omega) hwm2 hev3
        (hMemStmt_seq_eq (by omega) hwm3 hev4
          (hMemStmt_seq_eq (by omega) hwm4 hev5 hev6))))
  refine ⟨wm6, rem6, hseq, by omega, hwm6,
    (hsc6 dvColArrPtr (by decide) (by decide) (by decide)).trans
      ((hsc5 dvColArrPtr (by decide) (by decide) (by decide)).trans hCP4),
    (hsc6 dvPhiArrPtr (by decide) (by decide) (by decide)).trans
      ((hsc5 dvPhiArrPtr (by decide) (by decide) (by decide)).trans hPP4),
    (hsc6 dvHeap (by decide) (by decide) (by decide)).trans
      ((hsc5 dvHeap (by decide) (by decide) (by decide)).trans hv4'),
    ⟨fun i => ?_, hphi6⟩, fun x hx hnot hrg => ?_⟩
  · have hi := i.isLt
    exact (hfr6 _ (by omega) (packNotMem_of_ge300 (by decide) (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))).trans (hcol5 i)
  · have hs6 : buildCanonPhiClobs ⊆ packColorClobs := by decide
    have hs5 : buildCanonColClobs ⊆ packColorClobs := by decide
    have hs4 : ([dvHeap, dvColArrPtr, dvPhiArrPtr, dvP0] : List ℕ) ⊆ packColorClobs := by decide
    exact (hfr6 x hx (fun h => hnot (hs6 h)) (by omega) (by omega)).trans
      ((hfr5 x hx (fun h => hnot (hs5 h)) (by omega) (by omega)).trans
        (hkeep4 x hx (fun h => hnot (hs4 h))))

/-- Wrapper for `evalMemStmt_hBuildPackColor` consuming and preserving `SymGraphMem`. -/
lemma evalMemStmt_hBuildPackColor_of_symGraphMem {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    {m L'' hpLo hp0 : ℕ} (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (h300 : 300 ≤ hpLo) (hEnd_w : hp0 + packColorHeapSz cf.nX m < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hS : SymGraphMem wm cf b C hpLo)
    (hrem : packColorCost cf.nX m ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildPackColor m) wm om rem = some (wm', om, rem') ∧
      rem - packColorCost cf.nX m ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvColArrPtr = hp0 ∧
      wm' dvPhiArrPtr = hp0 + cf.nX ∧
      wm' dvHeap = hp0 + packColorHeapSz cf.nX m ∧
      PackColorMem wm' hp0 (hp0 + cf.nX) cf hd hL ∧
      SymGraphMem wm' cf b C hpLo ∧
      (∀ x, 32 ≤ x → x ∉ packColorClobs →
        (x < hp0 ∨ hp0 + packColorHeapSz cf.nX m ≤ x) → wm' x = wm x) := by
  have hNX : wm dvCurNX = cf.nX := hS.1
  have hGpLo : hpLo ≤ wm dvCurGraph := hS.2.2.2.2.1
  have hgw := hS.2.2.2.2.2.1
  have hwo := hS.2.2.2.2.2.2.1
  have hoh := hS.2.2.2.2.2.2.2.1
  have hGpEnd : wm dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ hp0 := by omega
  obtain ⟨wm', rem', hev, hr, hwm', hCP, hPP, hHp', hPC, hfr⟩ :=
    evalMemStmt_hBuildPackColor (R := R) (A := A) (u := u) (Dc := Dc)
      hw cf hd hL (wm dvCurGraph) hp0 (by omega) hGpEnd hEnd_w
      wm om rem hwm hNX rfl hHp (packGraphTblMem_of_symGraphMem hS) hrem
  have hsc : ∀ s, 32 ≤ s → s < 294 → s ∉ packColorClobs → wm' s = wm s :=
    fun s h1 h2 hn => hfr s h1 hn (Or.inl (by omega))
  have hS' : SymGraphMem wm' cf b C hpLo :=
    symGraphMem_frame hS (by omega)
      ⟨hsc dvCurNX (by decide) (by decide) (by decide),
       hsc dvCurD (by decide) (by decide) (by decide),
       hsc dvCurL (by decide) (by decide) (by decide),
       hsc dvCurNumPos (by decide) (by decide) (by decide),
       hsc dvCurGraph (by decide) (by decide) (by decide),
       hsc dvCurWidths (by decide) (by decide) (by decide),
       hsc dvCurOpsPtr (by decide) (by decide) (by decide)⟩
      (fun x hx1 hx2 => hfr x (by omega)
        (packNotMem_of_ge300 (fun s hs => by have := (packColorClobs_bounds s hs).2; omega)
          (by omega))
        (Or.inl (by omega)))
  exact ⟨wm', rem', hev, hr, hwm', hCP, hPP, hHp', hPC, hS', hfr⟩

end MemStmtDiag

end Superlinear.CompressionBridge
