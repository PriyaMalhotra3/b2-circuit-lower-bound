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

public import Superlinear.CompressionBridge.CompressionDiagStepHelpersPart1
public import Superlinear.CompressionBridge.CompressionDiagExecFG
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag RAM Compiler for `canonTieFlatStep` (Part 1: Pure, Defs, Micro-Lemmas)

Compiles `canonTieSlots` and `canonTieFlatStep` (`canonRestPtwSt1`) from a `SymGraphMem`
representation and `CanonEquivMemOK` table into `FGMem` and `OpsArrMem` in time and heap linear
in `numPos = cf.nX * 2 ^ cf.G.L` and `sumOldOps` (times linear in `2 ^ n`, `maxArgs`, and `w`).

Because `canonTieTrueCon` and `canonTieFalseCon` compute external-wire segment offsets via
`blockOff` (ordered by `Fintype.equivFin (Fin d)`), `hBuildTie n libOffB` emits the `2 ^ n`-word
static inverse permutation table `tieFinPermInvWords n` via `hWriteStaticList` and is therefore
`noncomputable`, while its instruction count depends only on `n` (not on `cf.nX`, `L'`, or `w`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §1: Pure `canonTie` Formulas, Bit Arithmetic, and Size Bounds -/

section TiePure

/-- Canonical `Fintype.equivFin` permutation on `Fin (2 ^ n)` governing `blockOff`. -/
noncomputable def tieFinPerm (n : ℕ) : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin (2 ^ n))).trans (finCongr (Fintype.card_fin (2 ^ n)))

/-- Static `2 ^ n`-word table storing `r ↦ ((tieFinPerm n).symm r).val`. -/
noncomputable def tieFinPermInvWords (n : ℕ) : List ℕ :=
  (List.finRange (2 ^ n)).map fun r => ((tieFinPerm n).symm r).val

lemma tieFinPermInvWords_length (n : ℕ) : (tieFinPermInvWords n).length = 2 ^ n := by
  simp [tieFinPermInvWords]

lemma tieFinPermInvWords_mem_lt (n : ℕ) : ∀ v ∈ tieFinPermInvWords n, v < 2 ^ n := by
  intro v hv
  simp only [tieFinPermInvWords, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨r, rfl⟩ := hv
  exact ((tieFinPerm n).symm r).isLt

lemma tie_finPermInvWords_get (n : ℕ) (r : Fin (2 ^ n)) :
    (tieFinPermInvWords n)[r.val]'(by rw [tieFinPermInvWords_length]; exact r.isLt) =
      ((tieFinPerm n).symm r).val := by
  simp [tieFinPermInvWords]

lemma tie_sum_fin_eq_finPrefixTake {m : ℕ} (g : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∑ i : Fin k, g ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = finPrefixTake g k
  | 0, _ => by simp [finPrefixTake_zero]
  | k + 1, hk => by
    have hk' : k < m := hk
    rw [Fin.sum_univ_castSucc, finPrefixTake_succ g hk']
    have ih := tie_sum_fin_eq_finPrefixTake g k (Nat.le_of_lt hk')
    exact congrArg (· + g ⟨k, hk'⟩) ih

lemma tie_blockOff_pow (n : ℕ) (f : Fin (2 ^ n) → ℕ) (a : Fin (2 ^ n)) :
    blockOff f a =
      finPrefixTake (fun r : Fin (2 ^ n) => f ((tieFinPerm n).symm r)) (tieFinPerm n a).val := by
  unfold blockOff
  let g : Fin (2 ^ n) → ℕ := fun r => f ((tieFinPerm n).symm r)
  have hval : (Fintype.equivFin (Fin (2 ^ n)) a).val = (tieFinPerm n a).val := rfl
  have hle : (tieFinPerm n a).val ≤ 2 ^ n := Nat.le_of_lt (tieFinPerm n a).isLt
  rw [← tie_sum_fin_eq_finPrefixTake g (tieFinPerm n a).val hle]
  refine Fintype.sum_equiv (finCongr hval) _ _ fun i => ?_
  change f ((Fintype.equivFin (Fin (2 ^ n))).symm _) =
    f ((Fintype.equivFin (Fin (2 ^ n))).symm _)
  congr 1

lemma tie_blockOff_cast {d₁ d₂ : ℕ} (hd : d₁ = d₂) (f : Fin d₁ → ℕ) (a : Fin d₁) :
    blockOff f a = blockOff (fun i => f (Fin.cast hd.symm i)) (Fin.cast hd a) := by
  subst hd
  rfl

lemma tie_blockOff_eq_prefix {d n : ℕ} (hd : d = 2 ^ n) (f : Fin d → ℕ) (a : Fin d) :
    blockOff f a =
      finPrefixTake (fun r : Fin (2 ^ n) => f (Fin.cast hd.symm ((tieFinPerm n).symm r)))
        (tieFinPerm n (Fin.cast hd a)).val := by
  rw [tie_blockOff_cast hd f a, tie_blockOff_pow]

lemma tie_prefix_perm_full {d n : ℕ} (hd : d = 2 ^ n) (f : Fin d → ℕ) :
    finPrefixTake (fun r : Fin (2 ^ n) => f (Fin.cast hd.symm ((tieFinPerm n).symm r))) (2 ^ n) =
      ∑ i : Fin d, f i := by
  rw [finPrefixTake_full]
  exact Fintype.sum_equiv ((tieFinPerm n).symm.trans (finCongr hd.symm)) _ f fun _ => rfl

lemma tie_finPrefixTake_le_sum {m : ℕ} (g : Fin m → ℕ) (q : ℕ) :
    finPrefixTake g q ≤ ∑ i : Fin m, g i :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp

lemma tie_laneSplit_fst_apply (Rd : RestorationData) (g : Rd.G.Lane) (k : Fin Rd.n) :
    (Rd.laneSplit g).1 k = g ⟨k.val, by have := Rd.hL; omega⟩ := by
  dsimp only [RestorationData.laneSplit, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.refl_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, finSumFinEquiv_apply_left, finCongr_symm, finCongr_apply]
  rfl

lemma tie_laneSplit_snd_apply (Rd : RestorationData) (g : Rd.G.Lane) (k : Fin Rd.L') :
    (Rd.laneSplit g).2 k = g ⟨Rd.n + k.val, by have := Rd.hL; omega⟩ := by
  dsimp only [RestorationData.laneSplit, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.refl_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, finSumFinEquiv_apply_right, finCongr_symm, finCongr_apply]
  rfl

lemma tie_vecToNat_laneSplit_fst (Rd : RestorationData) (g : Rd.G.Lane) :
    vecToNat (Rd.laneSplit g).1 = vecToNat g % 2 ^ Rd.n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < Rd.n
  · simp only [hk, decide_true, Bool.true_and]
    have h1 := vecToNat_testBit (Rd.laneSplit g).1 ⟨k, hk⟩
    have h2 := vecToNat_testBit g ⟨k, by have := Rd.hL; omega⟩
    exact h1.trans ((congrArg (fun z => decide (z = 1))
      (tie_laneSplit_fst_apply Rd g ⟨k, hk⟩)).trans h2.symm)
  · simp only [hk, decide_false, Bool.false_and]
    exact vecToNat_testBit_ge _ (by omega)

lemma tie_vecToNat_laneSplit_snd (Rd : RestorationData) (g : Rd.G.Lane) :
    vecToNat (Rd.laneSplit g).2 = vecToNat g / 2 ^ Rd.n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases hk : k < Rd.L'
  · have h1 := vecToNat_testBit (Rd.laneSplit g).2 ⟨k, hk⟩
    have h2 := vecToNat_testBit g ⟨Rd.n + k, by have := Rd.hL; omega⟩
    exact h1.trans ((congrArg (fun z => decide (z = 1))
      (tie_laneSplit_snd_apply Rd g ⟨k, hk⟩)).trans h2.symm)
  · rw [vecToNat_testBit_ge _ (by omega), vecToNat_testBit_ge _ (by have := Rd.hL; omega)]

lemma tie_vecToNat_laneSplit_symm (Rd : RestorationData)
    (u : Fin Rd.n → ZMod 2) (g' : Rd.Lane') :
    vecToNat (Rd.laneSplit.symm (u, g')) = vecToNat g' * 2 ^ Rd.n + vecToNat u := by
  set g := Rd.laneSplit.symm (u, g')
  have hs : Rd.laneSplit g = (u, g') := Rd.laneSplit.apply_symm_apply (u, g')
  have h1 : vecToNat u = vecToNat g % 2 ^ Rd.n := by
    have := tie_vecToNat_laneSplit_fst Rd g; rwa [hs] at this
  have h2 : vecToNat g' = vecToNat g / 2 ^ Rd.n := by
    have := tie_vecToNat_laneSplit_snd Rd g; rwa [hs] at this
  rw [h1, h2, Nat.mul_comm]
  exact (Nat.div_add_mod (vecToNat g) (2 ^ Rd.n)).symm

lemma tie_idxEquiv_symm_eq (Rd : RestorationData) (i : Fin Rd.G.d) :
    Rd.idxEquiv.symm i = (canonIdxEquiv Rd.n).symm (Fin.cast Rd.hD i) := by
  apply (canonIdxEquiv Rd.n).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have hv := restIdxEquiv_val Rd rfl Rd.hD (Rd.idxEquiv.symm i)
  rw [Equiv.apply_symm_apply] at hv
  exact hv.symm

lemma tie_vecToNat_oldLane (Rd : RestorationData) (i : Fin Rd.G.d) (g' : Rd.Lane') :
    vecToNat (Rd.oldLane i g') =
      vecToNat g' * 2 ^ Rd.n + vecToNat ((canonIdxEquiv Rd.n).symm (Fin.cast Rd.hD i)) := by
  unfold RestorationData.oldLane
  rw [tie_vecToNat_laneSplit_symm, tie_idxEquiv_symm_eq]

lemma tie_idxShift_val (Rd : RestorationData) (a : Rd.G.BaseArc) (i : Fin Rd.G.d) :
    (Rd.idxShift a i).val =
      (canonIdxEquiv Rd.n (natToVec Rd.n
        (vecToNat ((canonIdxEquiv Rd.n).symm (Fin.cast Rd.hD i)) ^^^
          (vecToNat (Rd.G.displ a) % 2 ^ Rd.n)))).val := by
  unfold RestorationData.idxShift
  rw [restIdxEquiv_val Rd rfl Rd.hD]
  have hx : vecToNat (Rd.idxEquiv.symm i + (Rd.laneSplit (Rd.G.displ a)).1) =
      vecToNat ((canonIdxEquiv Rd.n).symm (Fin.cast Rd.hD i)) ^^^
        (vecToNat (Rd.G.displ a) % 2 ^ Rd.n) := by
    have ha := finVecEquiv_add (Rd.idxEquiv.symm i) (Rd.laneSplit (Rd.G.displ a)).1
    change vecToNat _ = vecToNat _ ^^^ vecToNat _ at ha
    rw [ha, tie_idxEquiv_symm_eq, tie_vecToNat_laneSplit_fst]
  rw [← hx, natToVec_vecToNat]
  rfl

lemma tie_numV1_eq (cf : CanonCfg) {n L' : ℕ}
    (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L') :
    cf.nX * cf.G.d * 2 ^ L' = cf.nX * 2 ^ cf.G.L := by
  rw [hd, hL, pow_add, Nat.mul_assoc]

lemma tie_numA1_eq (nX d L' : ℕ) :
    nX * d * 2 ^ L' + nX * 2 ^ L' * 2 * (d * d) = nX * d * 2 ^ L' * (1 + 2 * d) := by
  ring

lemma tie_restNPos_symm_val (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (p : Rd.NPos) :
    ((restNPosEquiv Rd eX).symm p).val =
      ((eX.symm p.1.1).val * Rd.G.d + p.1.2.val) * 2 ^ Rd.L' + vecToNat p.2 := rfl

lemma tie_restNPos_decode (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (k : Fin (nX * Rd.G.d * 2 ^ Rd.L')) :
    let p := restNPosEquiv Rd eX k
    vecToNat p.2 = k.val % 2 ^ Rd.L' ∧
    (eX.symm p.1.1).val * Rd.G.d + p.1.2.val = k.val / 2 ^ Rd.L' ∧
    p.1.2.val = (k.val / 2 ^ Rd.L') % Rd.G.d ∧
    (eX.symm p.1.1).val = (k.val / 2 ^ Rd.L') / Rd.G.d := by
  intro p
  have hk : ((eX.symm p.1.1).val * Rd.G.d + p.1.2.val) * 2 ^ Rd.L' + vecToNat p.2 = k.val := by
    have := tie_restNPos_symm_val Rd eX p
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have hLpos : 0 < 2 ^ Rd.L' := Nat.two_pow_pos _
  have hdpos : 0 < Rd.G.d := Rd.d_pos
  have hg : vecToNat p.2 < 2 ^ Rd.L' := vecToNat_lt p.2
  have hv : p.1.2.val < Rd.G.d := p.1.2.isLt
  have hmod1 : k.val % 2 ^ Rd.L' = vecToNat p.2 := by
    rw [← hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg]
  have hdiv1 : k.val / 2 ^ Rd.L' = (eX.symm p.1.1).val * Rd.G.d + p.1.2.val := by
    rw [← hk, Nat.mul_comm _ (2 ^ Rd.L'), Nat.mul_add_div hLpos, Nat.div_eq_of_lt hg, Nat.add_zero]
  have hmod2 : (k.val / 2 ^ Rd.L') % Rd.G.d = p.1.2.val := by
    rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  have hdiv2 : (k.val / 2 ^ Rd.L') / Rd.G.d = (eX.symm p.1.1).val := by
    rw [hdiv1, Nat.mul_comm _ Rd.G.d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hv, Nat.add_zero]
  exact ⟨hmod1.symm, hdiv1.symm, hmod2.symm, hdiv2.symm⟩

lemma tie_restTArc_symm_inl (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (p : Rd.NPos) :
    ((restTArcEquiv Rd eX).symm (.inl p)).val = ((restNPosEquiv Rd eX).symm p).val :=
  padZeroArcEquiv_symm_inl (restNPosEquiv Rd eX) _ p

lemma tie_restTArc_apply_inl (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (k : Fin (nX * Rd.G.d * 2 ^ Rd.L')) :
    restTArcEquiv Rd eX ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ =
      .inl (restNPosEquiv Rd eX k) :=
  padZeroArcEquiv_apply_lt (restNPosEquiv Rd eX) _ k

def tieRowBase (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (c : Bool) (p : Rd.NPos) : ℕ :=
  nX * Rd.G.d * 2 ^ Rd.L' +
    (((eX.symm p.1.1).val * 2 ^ Rd.L' + vecToNat p.2) * 2 + (if c then 1 else 0)) *
      (Rd.G.d * Rd.G.d) + p.1.2.val * Rd.G.d

lemma tie_arc_out_val (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (c : Bool) (p : Rd.NPos) (h : Fin Rd.G.d) :
    ((restTArcEquiv Rd eX).symm (.inr ((c, (p.1.1, p.2)), (p.1.2, h)))).val =
      tieRowBase Rd eX c p + h.val := by
  rw [canonRest_tieArc_val]
  dsimp only [tieRowBase, finVecEquiv, Equiv.coe_fn_mk]
  omega

lemma tie_rowBase_bounds (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    (c : Bool) (p : Rd.NPos) :
    nX * Rd.G.d * 2 ^ Rd.L' ≤ tieRowBase Rd eX c p ∧
    tieRowBase Rd eX c p + Rd.G.d ≤
      nX * Rd.G.d * 2 ^ Rd.L' + nX * 2 ^ Rd.L' * 2 * (Rd.G.d * Rd.G.d) := by
  refine ⟨by dsimp only [tieRowBase]; omega, ?_⟩
  have hlast : Rd.G.d - 1 < Rd.G.d := by have := Rd.d_pos; omega
  have hv := tie_arc_out_val Rd eX c p ⟨Rd.G.d - 1, hlast⟩
  have hlt := ((restTArcEquiv Rd eX).symm
    (.inr ((c, (p.1.1, p.2)), (p.1.2, ⟨Rd.G.d - 1, hlast⟩)))).isLt
  rw [hv] at hlt
  dsimp only at hlt
  have := Rd.d_pos
  omega

lemma tie_rowBase_disj (Rd : RestorationData) {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    {c1 c2 : Bool} {p1 p2 : Rd.NPos} (hne : c1 ≠ c2 ∨ p1 ≠ p2) :
    tieRowBase Rd eX c1 p1 + Rd.G.d ≤ tieRowBase Rd eX c2 p2 ∨
    tieRowBase Rd eX c2 p2 + Rd.G.d ≤ tieRowBase Rd eX c1 p1 := by
  by_contra h
  push Not at h
  set a1 := tieRowBase Rd eX c1 p1
  set a2 := tieRowBase Rd eX c2 p2
  set m := max a1 a2
  have hm1 : m - a1 < Rd.G.d := by omega
  have hm2 : m - a2 < Rd.G.d := by omega
  have heq : ((restTArcEquiv Rd eX).symm
      (.inr ((c1, (p1.1.1, p1.2)), (p1.1.2, ⟨m - a1, hm1⟩)))).val =
      ((restTArcEquiv Rd eX).symm
      (.inr ((c2, (p2.1.1, p2.2)), (p2.1.2, ⟨m - a2, hm2⟩)))).val := by
    rw [tie_arc_out_val, tie_arc_out_val]; dsimp only; omega
  have hinj := (restTArcEquiv Rd eX).symm.injective (Fin.ext heq)
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hinj
  rcases hne with hc | hp
  · exact hc hinj.1.1
  · exact hp (Prod.ext (Prod.ext hinj.1.2.1 hinj.2.1) hinj.1.2.2)

lemma tie_canonPos_symm_val (cf : CanonCfg) (pos : cf.G.Pos) :
    ((canonPosEquiv cf).symm pos).val = (cf.eX.symm pos.1).val * 2 ^ cf.G.L + vecToNat pos.2 := by
  have h := canonPosEquiv_symm cf (cf.eX.symm pos.1) (finVecEquiv cf.G.L pos.2)
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  exact h

lemma tie_outOff_true_eq (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (p : Rd.NPos) (i : Fin Rd.G.d) :
    (canonTieSlots Rd b).outOff p ⟨1 + i.val, by dsimp [canonTieSlots]; omega⟩ =
      (Rd.tieShape b).b (.inl p) + (laneCanonSlots Rd.G b).outOff (Rd.oldPosEquiv p) i := by
  let S1 := canonTieSlots Rd b
  let w1 : Fin (S1.outDeg p) → ℕ := fun j => (Rd.tieShape b).b (S1.outSlots p j).1
  let w0 : Fin Rd.G.d → ℕ := fun j => b (Rd.G.outArc (Rd.oldPosEquiv p) j)
  have hstep : ∀ k (hk : k ≤ Rd.G.d),
      finPrefixTake w1 (1 + k) = (Rd.tieShape b).b (.inl p) + finPrefixTake w0 k := by
    intro k hk
    induction k with
    | zero =>
      have h0 : 0 < S1.outDeg p := by dsimp [S1, canonTieSlots]; omega
      rw [Nat.add_zero, finPrefixTake_succ w1 h0, finPrefixTake_zero, finPrefixTake_zero,
        Nat.zero_add, Nat.add_zero]
      exact congrArg (fun z => (Rd.tieShape b).b z.1) (canonTieSlots_outSlot_zero Rd b p)
    | succ k ih =>
      have hklt : k < Rd.G.d := hk
      have h1k : 1 + k < S1.outDeg p := by dsimp [S1, canonTieSlots]; omega
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, finPrefixTake_succ w1 h1k,
        finPrefixTake_succ w0 hklt, ih (Nat.le_of_lt hklt), Nat.add_assoc]
      have hw : w1 ⟨1 + k, h1k⟩ = w0 ⟨k, hklt⟩ :=
        congrArg (fun z => (Rd.tieShape b).b z.1) (canonTieSlots_outSlot_true Rd b p ⟨k, hklt⟩)
      rw [hw]
  change finPrefixOff w1 ⟨1 + i.val, _⟩ = (Rd.tieShape b).b (.inl p) + finPrefixOff w0 i
  rw [finPrefixOff_eq_finPrefixTake, finPrefixOff_eq_finPrefixTake]
  exact hstep i.val (Nat.le_of_lt i.isLt)

lemma tie_outOff_false_eq (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (p : Rd.NPos) (i : Fin Rd.G.d) :
    (canonTieSlots Rd b).outOff p ⟨1 + Rd.G.d + i.val, by dsimp [canonTieSlots]; omega⟩ =
      (Rd.tieShape b).b (.inl p) + (laneCanonSlots Rd.G b).inOff (Rd.oldPosEquiv p) i := by
  let S1 := canonTieSlots Rd b
  let w1 : Fin (S1.outDeg p) → ℕ := fun j => (Rd.tieShape b).b (S1.outSlots p j).1
  let w0o : Fin Rd.G.d → ℕ := fun j => b (Rd.G.outArc (Rd.oldPosEquiv p) j)
  let w0i : Fin Rd.G.d → ℕ := fun j => b (Rd.G.inArc (Rd.oldPosEquiv p) j)
  have hbase : finPrefixTake w1 (1 + Rd.G.d) =
      (Rd.tieShape b).b (.inl p) + (laneCanonSlots Rd.G b).outTotal (Rd.oldPosEquiv p) := by
    have hd1 : Rd.G.d - 1 < Rd.G.d := by have := Rd.d_pos; omega
    have hprev := tie_outOff_true_eq Rd b p ⟨Rd.G.d - 1, hd1⟩
    change finPrefixOff w1 ⟨1 + (Rd.G.d - 1), _⟩ =
      (Rd.tieShape b).b (.inl p) + finPrefixOff w0o ⟨Rd.G.d - 1, hd1⟩ at hprev
    rw [finPrefixOff_eq_finPrefixTake, finPrefixOff_eq_finPrefixTake] at hprev
    have hlt1 : 1 + (Rd.G.d - 1) < S1.outDeg p := by dsimp [S1, canonTieSlots]; omega
    rw [show 1 + Rd.G.d = (1 + (Rd.G.d - 1)) + 1 by omega, finPrefixTake_succ w1 hlt1, hprev,
      Nat.add_assoc]
    congr 1
    have hw : w1 ⟨1 + (Rd.G.d - 1), hlt1⟩ = w0o ⟨Rd.G.d - 1, hd1⟩ :=
      congrArg (fun z => (Rd.tieShape b).b z.1)
        (canonTieSlots_outSlot_true Rd b p ⟨Rd.G.d - 1, hd1⟩)
    rw [hw, ← finPrefixTake_succ w0o hd1, show Rd.G.d - 1 + 1 = Rd.G.d by omega,
      finPrefixTake_full]
    rfl
  have hstep : ∀ k (hk : k ≤ Rd.G.d),
      finPrefixTake w1 (1 + Rd.G.d + k) =
        (Rd.tieShape b).b (.inl p) +
          ((laneCanonSlots Rd.G b).outTotal (Rd.oldPosEquiv p) + finPrefixTake w0i k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, finPrefixTake_zero, Nat.add_zero, hbase]
    | succ k ih =>
      have hklt : k < Rd.G.d := hk
      have h1k : 1 + Rd.G.d + k < S1.outDeg p := by dsimp [S1, canonTieSlots]; omega
      rw [show 1 + Rd.G.d + (k + 1) = (1 + Rd.G.d + k) + 1 by omega, finPrefixTake_succ w1 h1k,
        finPrefixTake_succ w0i hklt, ih (Nat.le_of_lt hklt)]
      have hw : w1 ⟨1 + Rd.G.d + k, h1k⟩ = w0i ⟨k, hklt⟩ :=
        congrArg (fun z => (Rd.tieShape b).b z.1) (canonTieSlots_outSlot_false Rd b p ⟨k, hklt⟩)
      rw [hw]
      omega
  change finPrefixOff w1 ⟨1 + Rd.G.d + i.val, _⟩ =
    (Rd.tieShape b).b (.inl p) +
      ((laneCanonSlots Rd.G b).outTotal (Rd.oldPosEquiv p) + finPrefixOff w0i i)
  rw [finPrefixOff_eq_finPrefixTake, finPrefixOff_eq_finPrefixTake]
  exact hstep i.val (Nat.le_of_lt i.isLt)

lemma tie_copies_length (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (p : Rd.NPos)
    (i0 : Fin ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).children p).length) :
    ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).copies p i0).length = 2 * Rd.G.d := by
  rw [canonTieFlatStep_copies]
  simp [two_mul]

lemma tie_copies_get (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (p : Rd.NPos)
    (i0 : Fin ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).children p).length)
    (k : ℕ) (hk : k < 2 * Rd.G.d) :
    let S1 := canonTieSlots Rd b
    let j : Fin (S1.outDeg p) := ⟨1 + k, by dsimp [S1, canonTieSlots]; omega⟩
    let extW := (Rd.tieShape b).b (.inl p)
    extW ≤ S1.outOff p j ∧
    ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).copies p i0)[k]'(by
        rw [tie_copies_length]; exact hk) =
      (S1.outOff p j - extW, S1.outOff p j, (Rd.tieShape b).b (S1.outSlots p j).1) := by
  intro S1 j extW
  by_cases hkd : k < Rd.G.d
  · have ho := tie_outOff_true_eq Rd b p ⟨k, hkd⟩
    have hs := congrArg (fun z => (Rd.tieShape b).b z.1)
      (canonTieSlots_outSlot_true Rd b p ⟨k, hkd⟩)
    refine ⟨by change extW ≤ S1.outOff p ⟨1 + k, _⟩; rw [ho]; exact Nat.le_add_right _ _, ?_⟩
    simp only [canonTieFlatStep_copies]
    rw [List.getElem_append_left (by simp [hkd])]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    refine Prod.ext ?_ (Prod.ext rfl hs.symm)
    dsimp only
    change (laneCanonSlots Rd.G b).outOff (Rd.oldPosEquiv p) ⟨k, hkd⟩ =
      S1.outOff p ⟨1 + k, _⟩ - extW
    rw [ho, Nat.add_sub_cancel_left]
    rfl
  · have hi : k - Rd.G.d < Rd.G.d := by omega
    have hj : j = ⟨1 + Rd.G.d + (k - Rd.G.d), by dsimp [S1, canonTieSlots]; omega⟩ :=
      Fin.ext (by dsimp only [j]; omega)
    have ho := tie_outOff_false_eq Rd b p ⟨k - Rd.G.d, hi⟩
    have hs := congrArg (fun z => (Rd.tieShape b).b z.1)
      (canonTieSlots_outSlot_false Rd b p ⟨k - Rd.G.d, hi⟩)
    refine ⟨by rw [hj, ho]; exact Nat.le_add_right _ _, ?_⟩
    simp only [canonTieFlatStep_copies]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk, hj]
    refine Prod.ext ?_ (Prod.ext rfl hs.symm)
    dsimp only
    change (laneCanonSlots Rd.G b).inOff (Rd.oldPosEquiv p) ⟨k - Rd.G.d, hi⟩ =
      S1.outOff p ⟨1 + Rd.G.d + (k - Rd.G.d), _⟩ - extW
    rw [ho, Nat.add_sub_cancel_left]
    rfl

lemma tie_eqRangeCon_shiftLib (libOffB off₁ off₂ len : ℕ) :
    (eqRangeCon off₁ off₂ len).toSymOp.shiftLib libOffB 0 =
      eqBlockOp (libOffB + 2) off₁ off₂ len := by
  have hstr : (if len = 0 then 0 else 1) = min len 1 := by split_ifs <;> omega
  dsimp only [FCon.toSymOp, eqRangeCon, SymOp.shiftLib, eqBlockOp]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, hstr]

lemma tie_pK_ops_get_true (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (p : Rd.NPos) (i : Fin Rd.G.d) :
    ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).pK p).ops[i.val]'(by
        rw [canonTieFlatStep_pK_ops_length]; omega) =
      eqBlockOp (libOffB + 2)
        ((canonTieSlots Rd b).inOff p ⟨1 + i.val, by dsimp [canonTieSlots]; omega⟩)
        (blockOff (Rd.extParts (Rd.zeroSt b) p.1 p.2) i)
        ((Rd.tieShape b).b (RestorationData.tieInOutArc Rd b p i).1) := by
  simp only [canonTieFlatStep_pK, SymbolicTermProg.shiftLib, progOfFCons_ops, canonTieCons,
    List.getElem_map]
  rw [List.getElem_append_left (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, canonTieTrueCon,
    tie_eqRangeCon_shiftLib, canonTieSlots_outOff_zero, Nat.zero_add]

lemma tie_pK_ops_get_false (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (p : Rd.NPos) (i : Fin Rd.G.d) :
    ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).pK p).ops[Rd.G.d + i.val]'(by
        rw [canonTieFlatStep_pK_ops_length]; omega) =
      eqBlockOp (libOffB + 2)
        ((canonTieSlots Rd b).inOff p ⟨1 + Rd.G.d + i.val, by dsimp [canonTieSlots]; omega⟩)
        ((canonTieSlots Rd b).inOff p ⟨0, by dsimp [canonTieSlots]; omega⟩ +
          blockOff (Rd.extParts (Rd.zeroSt b) (Rd.inExt p).1 (Rd.inExt p).2)
            (Rd.idxShift (Rd.inExt p).1 i))
        ((Rd.tieShape b).b (RestorationData.tieInInArc Rd b p i).1) := by
  simp only [canonTieFlatStep_pK, SymbolicTermProg.shiftLib, progOfFCons_ops, canonTieCons,
    List.getElem_map]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk, Fin.eta, canonTieFalseCon, tie_eqRangeCon_shiftLib]

lemma tie_pK_ops_argsLen (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (p : Rd.NPos) (op : SymOp)
    (hop : op ∈ ((canonTieFlatStep Rd b lib libEq libOffB hLibOK hLibB).pK p).ops) :
    op.argsLen = 2 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hop
  rw [canonTieFlatStep_pK_ops_length] at hk
  by_cases hkd : k < Rd.G.d
  · rw [tie_pK_ops_get_true Rd b lib libEq libOffB hLibOK hLibB p ⟨k, hkd⟩]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = Rd.G.d + j := ⟨k - Rd.G.d, by omega⟩
    rw [tie_pK_ops_get_false Rd b lib libEq libOffB hLibOK hLibB p ⟨j, by omega⟩]; rfl

lemma tie_list_sum_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

lemma tie_apply_sums_le (Rd : RestorationData) (b : Rd.G.Arc → ℕ)
    {nX : ℕ} (eX : Fin nX ≃ Rd.G.X)
    {lib : List TermCircuit} (libOffB : ℕ)
    (heqLib : lib[2]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    {F : (laneShape Rd.G b).Factors}
    (C : CanonSymFactors (laneCanonSlots Rd.G b) F lib)
    (maxArgs sumOldOps : ℕ)
    (hArgsC : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ maxArgs)
    (hSumOps : ∑ v : Rd.G.Pos, (C.p v).ops.length ≤ sumOldOps) :
    let St1 := canonTieFlatStep Rd b lib 2 libOffB hLibOK hLibB
    let Cnext := applyFlatStep St1 heqLib hLibOK C
    let cV1 := restNPosEquiv Rd eX
    let numV1 := nX * Rd.G.d * 2 ^ Rd.L'
    (∑ k : Fin numV1, (St1.children (cV1 k)).length) = numV1 ∧
    (∑ k : Fin numV1, (Cnext.p (cV1 k)).ops.length) ≤ 4 * Rd.G.d * numV1 + sumOldOps ∧
    (∑ k : Fin numV1, (7 * (Cnext.p (cV1 k)).ops.length +
        2 * ((Cnext.p (cV1 k)).ops.map (·.argsLen)).sum)) ≤
      44 * Rd.G.d * numV1 + (7 + 2 * maxArgs) * sumOldOps := by
  intro St1 Cnext cV1 numV1
  have hch : ∀ p : Rd.NPos, (St1.children p).length = 1 := fun _ => rfl
  have hcp0 : ∀ p : Rd.NPos, (St1.copies p ⟨0, by simp [St1, canonTieFlatStep_children]⟩).length =
      2 * Rd.G.d := fun p => tie_copies_length Rd b lib 2 libOffB hLibOK hLibB p _
  have hlen : ∀ p : Rd.NPos,
      (Cnext.p p).ops.length = 4 * Rd.G.d + (C.p (Rd.oldPosEquiv p)).ops.length := by
    intro p
    have h0 := applyFlatStep_ops_length St1 heqLib hLibOK C p
    have hpk : (St1.pK p).ops.length = 2 * Rd.G.d :=
      canonTieFlatStep_pK_ops_length Rd b lib 2 libOffB hLibOK hLibB p
    have hs : ∑ i : Fin (St1.children p).length,
        ((St1.copies p i).length + (C.p ((St1.children p)[i]'i.isLt).1).ops.length) =
        2 * Rd.G.d + (C.p (Rd.oldPosEquiv p)).ops.length := by
      change ∑ i : Fin 1,
        ((St1.copies p i).length + (C.p (Rd.oldPosEquiv p)).ops.length) = _
      rw [Fin.sum_univ_one]
      exact congrArg (· + _) (hcp0 p)
    change (Cnext.p p).ops.length = _ at h0
    omega
  have hargs : ∀ p : Rd.NPos,
      ((Cnext.p p).ops.map (·.argsLen)).sum ≤
        8 * Rd.G.d + maxArgs * (C.p (Rd.oldPosEquiv p)).ops.length := by
    intro p
    have h0 := applyFlatStep_ops_argsLen_sum St1 heqLib hLibOK C p
    change ((Cnext.p p).ops.map (·.argsLen)).sum = _ at h0
    rw [h0]
    have hpK : ((St1.pK p).ops.map (·.argsLen)).sum ≤ 2 * (St1.pK p).ops.length :=
      tie_list_sum_le_mul _ _ 2 fun op hop =>
        le_of_eq (tie_pK_ops_argsLen Rd b lib 2 libOffB hLibOK hLibB p op hop)
    rw [canonTieFlatStep_pK_ops_length] at hpK
    have hc0 : ∑ i : Fin (St1.children p).length,
        (2 * (St1.copies p i).length +
          ((C.p ((St1.children p)[i]'i.isLt).1).ops.map (·.argsLen)).sum) =
        2 * (2 * Rd.G.d) + ((C.p (Rd.oldPosEquiv p)).ops.map (·.argsLen)).sum := by
      change ∑ i : Fin 1, (2 * (St1.copies p i).length +
        ((C.p (Rd.oldPosEquiv p)).ops.map (·.argsLen)).sum) = _
      rw [Fin.sum_univ_one]
      exact congrArg (fun t => 2 * t + _) (hcp0 p)
    have hold := tie_list_sum_le_mul (C.p (Rd.oldPosEquiv p)).ops (·.argsLen) maxArgs (hArgsC _)
    omega
  have hreidx : ∑ k : Fin numV1, (C.p (Rd.oldPosEquiv (cV1 k))).ops.length =
      ∑ v : Rd.G.Pos, (C.p v).ops.length :=
    Fintype.sum_equiv (cV1.trans Rd.oldPosEquiv) _ _ fun _ => rfl
  refine ⟨by simp [hch], ?_, ?_⟩
  · calc ∑ k : Fin numV1, (Cnext.p (cV1 k)).ops.length
        = ∑ k : Fin numV1, (4 * Rd.G.d + (C.p (Rd.oldPosEquiv (cV1 k))).ops.length) :=
          Finset.sum_congr rfl fun k _ => hlen (cV1 k)
      _ = numV1 * (4 * Rd.G.d) + ∑ v : Rd.G.Pos, (C.p v).ops.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, hreidx]
      _ ≤ 4 * Rd.G.d * numV1 + sumOldOps := by rw [Nat.mul_comm numV1]; omega
  · calc ∑ k : Fin numV1, (7 * (Cnext.p (cV1 k)).ops.length +
          2 * ((Cnext.p (cV1 k)).ops.map (·.argsLen)).sum)
        ≤ ∑ k : Fin numV1, (44 * Rd.G.d +
            (7 + 2 * maxArgs) * (C.p (Rd.oldPosEquiv (cV1 k))).ops.length) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hl := hlen (cV1 k); have ha := hargs (cV1 k)
          rw [Nat.add_mul, Nat.mul_assoc 2 maxArgs]; omega
      _ = numV1 * (44 * Rd.G.d) +
            (7 + 2 * maxArgs) * ∑ v : Rd.G.Pos, (C.p v).ops.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            ← Finset.mul_sum, hreidx]
      _ ≤ 44 * Rd.G.d * numV1 + (7 + 2 * maxArgs) * sumOldOps := by
          rw [Nat.mul_comm numV1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hSumOps) _

lemma tie_geom_of_symGraph {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo hp0 : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) (hHp : wm dvHeap = hp0) :
    SymGraphGeomMem wm cf b hpLo hp0 := by
  rcases hS with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
  rw [hHp] at h8
  exact ⟨h1, h2, h3, h4, h5, h6, le_trans h7 (le_trans (Nat.le_add_right _ _) h8), h9, h10⟩

lemma tie_geom_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 hp1 : ℕ} (hG : SymGraphGeomMem wm cf b hpLo hp0) (hle : hp0 ≤ hp1)
    (hreg : ∀ s, 54 ≤ s → s ≤ 59 → wm' s = wm s)
    (hmem : ∀ x, hpLo ≤ x → x < hp0 → wm' x = wm x) :
    SymGraphGeomMem wm' cf b hpLo hp1 := by
  rcases hG with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hr54 : wm' dvCurNX = wm dvCurNX := hreg _ (by decide) (by decide)
  have hr55 : wm' dvCurD = wm dvCurD := hreg _ (by decide) (by decide)
  have hr56 : wm' dvCurL = wm dvCurL := hreg _ (by decide) (by decide)
  have hr57 : wm' dvCurNumPos = wm dvCurNumPos := hreg _ (by decide) (by decide)
  have hr58 : wm' dvCurGraph = wm dvCurGraph := hreg _ (by decide) (by decide)
  have hr59 : wm' dvCurWidths = wm dvCurWidths := hreg _ (by decide) (by decide)
  dsimp only [SymGraphGeomMem]
  rw [hr54, hr55, hr56, hr57, hr58, hr59]
  refine ⟨h1, h2, h3, h4, h5, h6, le_trans h7 hle, fun ix h => ?_, fun ix ig h => ?_⟩
  · have hlt : ix.val * cf.G.d + h.val < cf.nX * cf.G.d := by
      have := ix.isLt; have := h.isLt; nlinarith
    have he : ∀ t < 6, wm' (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + t) =
        wm (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + t) :=
      fun t ht => hmem _ (by omega) (by omega)
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h8 ix h
    exact ⟨(he 0 (by decide)).trans g0, (he 1 (by decide)).trans g1, (he 2 (by decide)).trans g2,
      (he 3 (by decide)).trans g3, (he 4 (by decide)).trans g4, (he 5 (by decide)).trans g5⟩
  · have hp : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L := by
      have := ix.isLt; have := ig.isLt; nlinarith
    have ha : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val <
        cf.nX * 2 ^ cf.G.L * cf.G.d := by
      have := h.isLt; nlinarith
    exact (hmem _ (by omega) (by omega)).trans (h9 ix ig h)

lemma tie_geom_width_eq {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (hG : SymGraphGeomMem wm cf b hpLo hp0)
    (x : cf.G.X) (g : cf.G.Lane) (h : Fin cf.G.d) :
    wm (wm dvCurWidths + ((cf.eX.symm x).val * 2 ^ cf.G.L + vecToNat g) * cf.G.d + h.val) =
      b ((x, h), g) := by
  have hw := hG.2.2.2.2.2.2.2.2 (cf.eX.symm x) (finVecEquiv cf.G.L g) h
  dsimp only at hw
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hw
  exact hw

lemma tie_geom_graph_eq {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (hG : SymGraphGeomMem wm cf b hpLo hp0)
    (x : cf.G.X) (h : Fin cf.G.d) :
    let entry := wm dvCurGraph + 6 * ((cf.eX.symm x).val * cf.G.d + h.val)
    let inA := cf.G.inBase x h
    wm entry = (cf.eX.symm (cf.G.dst (x, h))).val ∧
    wm (entry + 1) = (cf.G.inSlot (x, h)).val ∧
    wm (entry + 2) = vecToNat (cf.G.displ (x, h)) ∧
    wm (entry + 3) = (cf.eX.symm inA.1).val ∧
    wm (entry + 4) = inA.2.val ∧
    wm (entry + 5) = vecToNat (cf.G.displ inA) := by
  have hg := hG.2.2.2.2.2.2.2.1 (cf.eX.symm x) h
  dsimp only at hg
  rw [Equiv.apply_symm_apply] at hg
  exact hg

end TiePure

/-! ### §2: `MemStmt` Definitions, Clobbers, Costs, Heap Size, and Static Checks -/

section TieDefs

/-- Phase 0a: emit `tieFinPermInvWords n` and initialize scalar parameters. -/
noncomputable def tieHPhase0a (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvS0Ptr (eV dvHeap),
    hWriteStaticList dvHeap (tieFinPermInvWords n),
    hAssign dvStageM (eSub (eV dvCurL) (eC n)),
    hAssign dvTmp1 (eShl (eC 1) (eV dvStageM)),
    hAssign dvStageN (eSub (eV dvTmp1) (eC 1)),
    hAssign dvRoundK (eShl (eV dvCurD) (eC 1)),
    hAssign dvS0Flag (eAdd (eV dvRoundK) (eC 1)),
    hAssign dvStepLibEq (eAdd (eV dvEqTblPtr) (eC 8)),
    hAssign dvTermRet (eAdd (eV dvStepLibEq) (eV dvCurD)),
    hAssign dvP2 (eV dvCurNumPos)
  ]

/-- Phase 0b: allocate Pass-1 tables on the heap. -/
def tieHPhase0b (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eShl (eV dvCurNumPos) (eC n)),
    hAssign dvTmp2 (eShl (eV dvTmp1) (eC 1)),
    hAssign dvCurOps2 (eAdd (eV dvCurNumPos) (eV dvTmp2)),
    hAssign dvS1Ptr (eV dvHeap),
    hAssign dvS2Ptr (eAdd (eV dvS1Ptr) (eV dvTmp1)),
    hAssign dvS3Ptr (eAdd (eV dvS2Ptr) (eV dvCurNumPos)),
    hAssign dvS4Ptr (eAdd (eV dvS3Ptr) (eV dvCurNumPos)),
    hAssign dvS5Ptr (eAdd (eV dvS4Ptr) (eV dvCurOps2)),
    hAssign dvWorkA (eAdd (eV dvS5Ptr) (eV dvCurOps2)),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eMul (eV dvCurNumPos) (eC 2))),
    hAssign dvWorkC (eAdd (eV dvWorkB) (eMul (eV dvCurNumPos) (eC 2))),
    hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eV dvCurOps2) (eC 3)))
  ]

/-- Decode `dvV = pIdx` into `(ig', site, v, ix, gRow, gSh, xL)`. -/
def tieHDecodeA (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvAux0 (eAnd (eV dvV) (eV dvStageN)),
    hAssign dvAux1 (eShr (eV dvV) (eV dvStageM)),
    hAssign dvAux2 (eAnd (eV dvAux1) (eC (2 ^ n - 1))),
    hAssign dvAux3 (eShr (eV dvAux1) (eC n)),
    hAssign dvAux4 (eAdd (eV dvCurGraph) (eMul (eV dvAux1) (eC 6))),
    hAssign dvWorkD (eShl (eV dvAux0) (eC n)),
    hAssign dvWorkE (eShl (eV dvAux3) (eV dvCurL))
  ]

/-- Compute `(oldLaneV, oldPosV, grp, baseF, baseT)` for the decoded `pIdx`. -/
def tieHDecodeB (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eLoad (eAdd (eV dvTermRet) (eV dvAux2))),
    hAssign dvWorkF (eAdd (eV dvWorkD) (eV dvTmp1)),
    hAssign dvWorkG (eAdd (eV dvWorkE) (eV dvWorkF)),
    hAssign dvTmp1 (eShl (eV dvAux3) (eV dvStageM)),
    hAssign dvWorkH (eAdd (eV dvTmp1) (eV dvAux0)),
    hAssign dvTmp1 (eShl (eV dvWorkH) (eC 1)),
    hAssign dvTmp2 (eShl (eV dvTmp1) (eC n)),
    hAssign dvTmp2 (eShl (eV dvTmp2) (eC n)),
    hAssign dvScore0 (eAdd (eV dvCurNumPos) (eV dvTmp2)),
    hAssign dvTmp1 (eShl (eV dvCurD) (eC n)),
    hAssign dvScore1 (eAdd (eV dvScore0) (eV dvTmp1))
  ]

/-- Fill `blkP[pIdx * d + i] = blockOff (extParts p.1 p.2) i` and sum into `dvAcc1`. -/
def tieHExtLoop (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvS1Ptr) (eShl (eV dvV) (eC n))),
    hAssign dvTmp8 (eAdd (eV dvWorkE) (eV dvWorkD)),
    hAssign dvAcc1 (eC 0),
    hForRange dvI dvIBnd (eC 0) (eV dvCurD) (mSeqList [
      hAssign dvTmp2 (eLoad (eAdd (eV dvS0Ptr) (eV dvI))),
      hStore (eAdd (eV dvTmp1) (eV dvTmp2)) (eV dvAcc1),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTermRet) (eV dvTmp2))),
      hAssign dvTmp4 (eAdd (eV dvTmp8) (eV dvTmp3)),
      hAssign dvTmp5 (eAdd (eV dvAux2) (eShl (eV dvTmp4) (eC n))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvCurWidths) (eV dvTmp5))),
      hAssign dvAcc1 (eAdd (eV dvAcc1) (eV dvTmp6))
    ])
  ]

/-- Set `dvTmp7 = (x * d + s) * 2 ^ L' + (ig' ^^^ (disp / d))` from `dvTmp1..3`. -/
def tieHShiftPos (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp4 (eAdd (eV dvTmp2) (eShl (eV dvTmp1) (eC n))),
    hAssign dvTmp5 (eShr (eV dvTmp3) (eC n)),
    hAssign dvTmp6 (eXor (eV dvAux0) (eV dvTmp5)),
    hAssign dvTmp7 (eAdd (eV dvTmp6) (eShl (eV dvTmp4) (eV dvStageM)))
  ]

/-- Write `oldP[pIdx]` and external-wire triple `arcIn[pIdx]`. -/
def tieHExtMeta (n : ℕ) : MemStmt :=
  mSeqList [
    hStore (eAdd (eV dvS2Ptr) (eV dvV)) (eV dvWorkG),
    hAssign dvTmp1 (eLoad (eV dvAux4)),
    hAssign dvTmp2 (eLoad (eAdd (eV dvAux4) (eC 1))),
    hAssign dvTmp3 (eLoad (eAdd (eV dvAux4) (eC 2))),
    tieHShiftPos n,
    hAssign dvTmp8 (eAdd (eV dvWorkC) (eMul (eV dvV) (eC 3))),
    hStoreTriple (eV dvTmp8) (eV dvV) (eV dvTmp7) (eV dvAcc1)
  ]

/-- Write `inLoP[pIdx]` and compute `dvTmp7 = inExtIdx`. -/
def tieHExtHdrA (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eLoad (eAdd (eV dvAux4) (eC 3))),
    hAssign dvTmp2 (eLoad (eAdd (eV dvAux4) (eC 4))),
    hAssign dvTmp3 (eLoad (eAdd (eV dvAux4) (eC 5))),
    hAssign dvTmp4 (eAnd (eV dvTmp3) (eC (2 ^ n - 1))),
    hStore (eAdd (eV dvS3Ptr) (eV dvV)) (eV dvTmp4),
    tieHShiftPos n
  ]

/-- Set `dvP0 = outLP, dvP1 = inLP`, write `outHdr[pIdx]`, `inHdr[pIdx]`, and slot 0 entries. -/
def tieHExtHdrB : MemStmt :=
  mSeqList [
    hAssign dvP0 (eAdd (eV dvS4Ptr) (eMul (eV dvV) (eV dvS0Flag))),
    hAssign dvP1 (eAdd (eV dvS5Ptr) (eMul (eV dvV) (eV dvS0Flag))),
    hAssign dvTmp8 (eAdd (eV dvWorkA) (eMul (eV dvV) (eC 2))),
    hStorePair (eV dvTmp8) (eV dvP0) (eV dvS0Flag),
    hAssign dvTmp8 (eAdd (eV dvWorkB) (eMul (eV dvV) (eC 2))),
    hStorePair (eV dvTmp8) (eV dvP1) (eV dvS0Flag),
    hStore (eV dvP0) (eV dvV),
    hStore (eV dvP1) (eV dvTmp7)
  ]

/-- Fill outgoing/incoming `true` tie-arc slots and `arcIn` rows for `pIdx`. -/
def tieHTrueLoop (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvScore1) (eShl (eV dvAux2) (eC n))),
    hAssign dvTmp2 (eAdd (eV dvCurWidths) (eShl (eV dvWorkG) (eC n))),
    hAssign dvTmp3 (eAdd (eV dvP0) (eC 1)),
    hAssign dvAcc2 (eAdd (eV dvP1) (eC 1)),
    hAssign dvTmpE (eAdd (eV dvWorkE) (eV dvAux0)),
    hAssign dvTmpF (eAdd (eV dvScore1) (eV dvAux2)),
    hForRange dvI dvIBnd (eC 0) (eV dvCurD) (mSeqList [
      hAssign dvTmp4 (eAdd (eV dvTmp1) (eV dvI)),
      hAssign dvTmp5 (eAdd (eV dvTmpF) (eShl (eV dvI) (eC n))),
      hStore (eAdd (eV dvTmp3) (eV dvI)) (eV dvTmp4),
      hStore (eAdd (eV dvAcc2) (eV dvI)) (eV dvTmp5),
      hAssign dvTmp6 (eAdd (eV dvTmpE) (eShl (eV dvI) (eV dvStageM))),
      hAssign dvTmp7 (eLoad (eAdd (eV dvTmp2) (eV dvI))),
      hAssign dvTmp8 (eAdd (eV dvWorkC) (eMul (eV dvTmp4) (eC 3))),
      hStoreTriple (eV dvTmp8) (eV dvV) (eV dvTmp6) (eV dvTmp7)
    ])
  ]

/-- Load `b (G.inArc (x, oldLane v g') h)` into `dvTmpC` given `dvTmp2 = ix * d, dvI = h`. -/
def tieHLoadInWd (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp6 (eAdd (eV dvTmp2) (eV dvI)),
    hAssign dvTmp6 (eAdd (eV dvCurGraph) (eMul (eV dvTmp6) (eC 6))),
    hAssign dvTmp7 (eLoad (eAdd (eV dvTmp6) (eC 3))),
    hAssign dvTmp8 (eLoad (eAdd (eV dvTmp6) (eC 4))),
    hAssign dvTmpA (eLoad (eAdd (eV dvTmp6) (eC 5))),
    hAssign dvTmpB (eXor (eV dvWorkF) (eV dvTmpA)),
    hAssign dvTmpB (eAdd (eV dvTmpB) (eShl (eV dvTmp7) (eV dvCurL))),
    hAssign dvTmpB (eAdd (eV dvTmp8) (eShl (eV dvTmpB) (eC n))),
    hAssign dvTmpC (eLoad (eAdd (eV dvCurWidths) (eV dvTmpB)))
  ]

/-- Fill outgoing/incoming `false` tie-arc slots and `arcIn` rows for `pIdx`. -/
def tieHFalseLoop (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvScore0) (eShl (eV dvAux2) (eC n))),
    hAssign dvTmp2 (eShl (eV dvAux3) (eC n)),
    hAssign dvTmp3 (eAdd (eV dvP0) (eC 1)),
    hAssign dvTmp3 (eAdd (eV dvTmp3) (eV dvCurD)),
    hAssign dvAcc2 (eAdd (eV dvP1) (eC 1)),
    hAssign dvAcc2 (eAdd (eV dvAcc2) (eV dvCurD)),
    hAssign dvTmpE (eAdd (eV dvWorkE) (eV dvAux0)),
    hAssign dvTmpF (eAdd (eV dvScore0) (eV dvAux2)),
    hForRange dvI dvIBnd (eC 0) (eV dvCurD) (mSeqList [
      hAssign dvTmp4 (eAdd (eV dvTmp1) (eV dvI)),
      hAssign dvTmp5 (eAdd (eV dvTmpF) (eShl (eV dvI) (eC n))),
      hStore (eAdd (eV dvTmp3) (eV dvI)) (eV dvTmp4),
      hStore (eAdd (eV dvAcc2) (eV dvI)) (eV dvTmp5),
      tieHLoadInWd n,
      hAssign dvTmp6 (eAdd (eV dvTmpE) (eShl (eV dvI) (eV dvStageM))),
      hAssign dvTmp7 (eAdd (eV dvWorkC) (eMul (eV dvTmp4) (eC 3))),
      hStoreTriple (eV dvTmp7) (eV dvV) (eV dvTmp6) (eV dvTmpC)
    ])
  ]

/-- Pass-1 per-vertex body. -/
def tieHP1Body (n : ℕ) : MemStmt :=
  mSeqList [
    tieHDecodeA n, tieHDecodeB n, tieHExtLoop n, tieHExtMeta n,
    tieHExtHdrA n, tieHExtHdrB, tieHTrueLoop n, tieHFalseLoop n
  ]

/-- Pass 1: build `blkP`, `oldP`, `inLoP`, `outHdr`, `inHdr`, slot lists, and `arcIn`. -/
def tieHPass1 (n : ℕ) : MemStmt :=
  hForRange dvV dvVBnd (eC 0) (eV dvCurNumPos) (tieHP1Body n)

/-- Phase 2: build `FGMem` for `canonTieSlots` and record it in `dvCurFg`. -/
def tieHPhase2 : MemStmt :=
  mSeqList [
    hAssign dvTmpD (eV dvCurOps2),
    hBuildFGFromLists,
    hAssign dvCurFg (eV dvTmpFg)
  ]

/-- Phase 3 prologue: allocate `descPtr` and load `vTblP`, `aTblP` from `dvTmpFg`. -/
def tieHDescInit : MemStmt :=
  mSeqList [
    hAssign dvDescPtr (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvCurNumPos) (eC 7))),
    hAssign dvWorkA (eLoad (eAdd (eV dvTmpFg) (eC 2))),
    hAssign dvWorkB (eLoad (eAdd (eV dvTmpFg) (eC 3)))
  ]

/-- Phase 3 per-vertex setup (part A): load vertex row, `inExtIdx`, `inOff0`, and `extW`. -/
def tieHDescPreA : MemStmt :=
  mSeqList [
    hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eV dvV) (eC 5))),
    hAssign dvWorkC (eLoad (eAdd (eV dvTmp1) (eC 2))),
    hAssign dvWorkD (eLoad (eAdd (eV dvTmp1) (eC 3))),
    hAssign dvWorkE (eLoad (eAdd (eV dvTmp1) (eC 4))),
    hAssign dvWorkF (eLoad (eV dvWorkE)),
    hAssign dvWorkG (eLoad (eAdd (eV dvWorkE) (eC 1))),
    hAssign dvTmp1 (eAdd (eV dvWorkB) (eMul (eV dvV) (eC 3))),
    hAssign dvWorkH (eLoad (eAdd (eV dvTmp1) (eC 2)))
  ]

/-- Phase 3 per-vertex setup (part B): load auxiliary pointers and allocate `2 * d` op headers. -/
def tieHDescPreB (n : ℕ) : MemStmt :=
  mSeqList [
    hAssign dvAux0 (eAdd (eV dvS1Ptr) (eShl (eV dvV) (eC n))),
    hAssign dvAux1 (eAdd (eV dvS1Ptr) (eShl (eV dvWorkF) (eC n))),
    hAssign dvAux2 (eLoad (eAdd (eV dvS3Ptr) (eV dvV))),
    hAssign dvAux3 (eLoad (eAdd (eV dvS2Ptr) (eV dvV))),
    hAssign dvOpsDst (eV dvHeap),
    hAssign dvNewOpPtr (eV dvHeap),
    hAssign dvHeap (eAdd (eV dvHeap) (eMul (eV dvRoundK) (eC 7)))
  ]

/-- Emit the `d` `canonTieTrueCon` equality-block ops for `pIdx`. -/
def tieHEmitTrueOps (libOffB : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurD) (mSeqList [
    hAssign dvTmp1 (eAdd (eV dvI) (eC 1)),
    hAssign dvTmp1 (eAdd (eV dvWorkE) (eMul (eV dvTmp1) (eC 2))),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvAux0) (eV dvI))),
    hAssign dvTmp3 (eAdd (eV dvWorkB) (eMul (eV dvTmp2) (eC 3))),
    hAssign dvTmp7 (eLoad (eAdd (eV dvTmp3) (eC 2))),
    hEmitEqBlockOp (eC (libOffB + 2))
  ])

/-- Emit the `d` `canonTieFalseCon` equality-block ops for `pIdx`. -/
def tieHEmitFalseOps (libOffB : ℕ) : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurD) (mSeqList [
    hAssign dvTmp1 (eAdd (eV dvCurD) (eV dvI)),
    hAssign dvTmp1 (eAdd (eV dvTmp1) (eC 1)),
    hAssign dvTmp1 (eAdd (eV dvWorkE) (eMul (eV dvTmp1) (eC 2))),
    hAssign dvTmp2 (eLoad (eV dvTmp1)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvTmp1) (eC 1))),
    hAssign dvTmp3 (eLoad (eAdd (eV dvTermRet) (eV dvI))),
    hAssign dvTmp3 (eXor (eV dvTmp3) (eV dvAux2)),
    hAssign dvTmp3 (eLoad (eAdd (eV dvStepLibEq) (eV dvTmp3))),
    hAssign dvTmp6 (eLoad (eAdd (eV dvAux1) (eV dvTmp3))),
    hAssign dvTmp6 (eAdd (eV dvWorkG) (eV dvTmp6)),
    hAssign dvTmp3 (eAdd (eV dvWorkB) (eMul (eV dvTmp2) (eC 3))),
    hAssign dvTmp7 (eLoad (eAdd (eV dvTmp3) (eC 2))),
    hEmitEqBlockOp (eC (libOffB + 2))
  ])

/-- Allocate and emit the `2 * d` copy triples, child row, and 7-word `StepDescMem` row. -/
def tieHEmitCopies : MemStmt :=
  mSeqList [
    hAssign dvCopPtr (eV dvHeap),
    hAssign dvChArrPtr (eAdd (eV dvCopPtr) (eMul (eV dvRoundK) (eC 3))),
    hAssign dvHeap (eAdd (eV dvChArrPtr) (eC 3)),
    hForRange dvI dvIBnd (eC 0) (eV dvRoundK) (mSeqList [
      hAssign dvTmp1 (eAdd (eV dvI) (eC 1)),
      hAssign dvTmp1 (eAdd (eV dvWorkD) (eMul (eV dvTmp1) (eC 2))),
      hAssign dvTmp2 (eLoad (eV dvTmp1)),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign dvTmp4 (eSub (eV dvTmp3) (eV dvWorkH)),
      hAssign dvTmp5 (eAdd (eV dvWorkB) (eMul (eV dvTmp2) (eC 3))),
      hAssign dvTmp6 (eLoad (eAdd (eV dvTmp5) (eC 2))),
      hAssign dvTmp7 (eAdd (eV dvCopPtr) (eMul (eV dvI) (eC 3))),
      hStoreTriple (eV dvTmp7) (eV dvTmp4) (eV dvTmp3) (eV dvTmp6)
    ]),
    hStoreTriple (eV dvChArrPtr) (eV dvAux3) (eV dvCopPtr) (eV dvRoundK),
    hAssign dvTmp1 (eAdd (eV dvDescPtr) (eMul (eV dvV) (eC 7))),
    hWrite7Row (eV dvTmp1) (eV dvWorkC) (eC 0) (eC 0) (eV dvOpsDst) (eV dvRoundK) (eC 1)
      (eV dvChArrPtr)
  ]

/-- Phase 3 per-vertex body. -/
def tieHDescBody (n libOffB : ℕ) : MemStmt :=
  mSeqList [
    tieHDescPreA, tieHDescPreB n, tieHEmitTrueOps libOffB, tieHEmitFalseOps libOffB,
    tieHEmitCopies
  ]

/-- Phase 3: build `StepDescMem` for `canonTieFlatStep`. -/
def tieHPass3 (n libOffB : ℕ) : MemStmt :=
  mSeqList [
    tieHDescInit,
    hForRange dvV dvVBnd (eC 0) (eV dvCurNumPos) (tieHDescBody n libOffB)
  ]

/-- Phase 4: invoke `hAllocAndRunExecFlatStep (eC 2)`. -/
def tieHPhase4 : MemStmt :=
  mSeqList [
    hAssign dvP0 (eV dvCurOpsPtr),
    hAssign dvP1 (eV dvDescPtr),
    hAssign dvP2 (eV dvCurNumPos),
    hAllocAndRunExecFlatStep (eC 2)
  ]

/-- Full RAM compiler for `canonTieFlatStep` (`canonRest` Move 1). -/
noncomputable def hBuildTie (n libOffB : ℕ) : MemStmt :=
  mSeqList [
    tieHPhase0a n, tieHPhase0b n, tieHPass1 n, tieHPhase2, tieHPass3 n libOffB, tieHPhase4
  ]

/-- Scalar slots potentially clobbered by `hBuildTie`. -/
def buildTieClobs : List ℕ :=
  [dvHeap, dvCurOpsPtr, dvCurFg] ++
    List.range' 78 22 ++ List.range' 212 6 ++ List.range' 220 33 ++ List.range' 277 17

lemma buildTieClobs_allowed :
    ∀ y ∈ buildTieClobs,
      y = 49 ∨ y = 60 ∨ y = 270 ∨
        (78 ≤ y ∧ y ≤ 99) ∨ (212 ≤ y ∧ y ≤ 217) ∨ (220 ≤ y ∧ y ≤ 252) ∨ (277 ≤ y ∧ y ≤ 293) := by
  decide

lemma buildTieClobs_bounds : ∀ y ∈ buildTieClobs, 32 ≤ y ∧ y < 294 := by
  intro y hy
  have h := buildTieClobs_allowed y hy
  omega

/-- Per-vertex cost bound for Pass 1 of `hBuildTie`. -/
def tieP1BodyCost (d w : ℕ) : ℕ :=
  450 * w + 10500 + d * (220 * w + 6500)

/-- Per-vertex cost bound for Phase 3 (`StepDescMem`) of `hBuildTie`. -/
def tieP3BodyCost (d w : ℕ) : ℕ :=
  350 * w + 5000 + d * (700 * w + 11500)

/-- Total heap-growth upper bound for `hBuildTie` (linear in `numPos` and `sumOldOps`). -/
def buildTieHeapSz (n numPos sumOldOps maxArgs : ℕ) : ℕ :=
  let d := 2 ^ n
  4 + 4 * d + numPos * (40 + 101 * d) + (7 + 2 * maxArgs) * sumOldOps

/-- Total step-cost upper bound for `hBuildTie` (linear in `numPos` and `sumOldOps`). -/
def buildTieCost (n numPos sumOldOps maxArgs w : ℕ) : ℕ :=
  let d := 2 ^ n
  let deg := 1 + 2 * d
  let numA1 := numPos * deg
  (180 * d + 300 * w + 4200) +
    numPos * (tieP1BodyCost d w + 200) +
    buildFGFromListsCost numPos numA1 deg w +
    numPos * (tieP3BodyCost d w + 200) +
    allocAndExecFlatStepCost numPos numPos (4 * d * numPos + sumOldOps) maxArgs w (eC 2)

lemma buildTieHeapSz_mono {n₁ n₂ p₁ p₂ s₁ s₂ a₁ a₂ : ℕ}
    (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) (ha : a₁ ≤ a₂) :
    buildTieHeapSz n₁ p₁ s₁ a₁ ≤ buildTieHeapSz n₂ p₂ s₂ a₂ := by
  have hd : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by decide) hn
  dsimp only [buildTieHeapSz]
  refine Nat.add_le_add (Nat.add_le_add (by omega)
    (Nat.mul_le_mul hp (by omega))) (Nat.mul_le_mul (by omega) hs)

lemma tie_allocExecCost_mono {p₁ p₂ c₁ c₂ o₁ o₂ a₁ a₂ w₁ w₂ : ℕ}
    (hp : p₁ ≤ p₂) (hc : c₁ ≤ c₂) (ho : o₁ ≤ o₂) (ha : a₁ ≤ a₂) (hw : w₁ ≤ w₂) :
    allocAndExecFlatStepCost p₁ c₁ o₁ a₁ w₁ (eC 2) ≤
      allocAndExecFlatStepCost p₂ c₂ o₂ a₂ w₂ (eC 2) := by
  dsimp only [allocAndExecFlatStepCost, execFlatStepCost, cloneOpStepCost, flatCopyStepCost,
    emitEqBlockOpCost, hExprCost]
  have hcl : a₁ * (140 * w₁ + 1000) ≤ a₂ * (140 * w₂ + 1000) := Nat.mul_le_mul ha (by omega)
  refine Nat.add_le_add (by omega) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul hp (by omega))) (Nat.mul_le_mul hc (by omega)))
    (Nat.mul_le_mul ho (by omega)))

lemma buildTieCost_mono {n₁ n₂ p₁ p₂ s₁ s₂ a₁ a₂ w₁ w₂ : ℕ}
    (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) (ha : a₁ ≤ a₂) (hw : w₁ ≤ w₂) :
    buildTieCost n₁ p₁ s₁ a₁ w₁ ≤ buildTieCost n₂ p₂ s₂ a₂ w₂ := by
  have hd : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by decide) hn
  have hdeg : 1 + 2 * 2 ^ n₁ ≤ 1 + 2 * 2 ^ n₂ := by omega
  have hA : p₁ * (1 + 2 * 2 ^ n₁) ≤ p₂ * (1 + 2 * 2 ^ n₂) := Nat.mul_le_mul hp hdeg
  have hp1 : tieP1BodyCost (2 ^ n₁) w₁ ≤ tieP1BodyCost (2 ^ n₂) w₂ := by
    dsimp only [tieP1BodyCost]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hd (by omega))
  have hp3 : tieP3BodyCost (2 ^ n₁) w₁ ≤ tieP3BodyCost (2 ^ n₂) w₂ := by
    dsimp only [tieP3BodyCost]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul hd (by omega))
  have hfg : buildFGFromListsCost p₁ (p₁ * (1 + 2 * 2 ^ n₁)) (1 + 2 * 2 ^ n₁) w₁ ≤
      buildFGFromListsCost p₂ (p₂ * (1 + 2 * 2 ^ n₂)) (1 + 2 * 2 ^ n₂) w₂ := by
    dsimp only [buildFGFromListsCost, buildFGFromListsVertCost, buildFGVertSlotsStepCost,
      copyWordStepCost]
    refine Nat.add_le_add (Nat.add_le_add (by omega) (by omega))
      (Nat.mul_le_mul hp (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))))
  have ho : 4 * 2 ^ n₁ * p₁ + s₁ ≤ 4 * 2 ^ n₂ * p₂ + s₂ :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) hp) hs
  dsimp only [buildTieCost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by omega)
    (Nat.mul_le_mul hp (by omega))) hfg) (Nat.mul_le_mul hp (by omega)))
    (tie_allocExecCost_mono hp hp ho ha hw)

/-! ##### Static `AllSlotsLt`, `maxConst`, and `NoStoreOut` proofs -/

private def tieVarsInB : HExpr → Bool
  | .const _ => true
  | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => tieVarsInB e1 && tieVarsInB e2
  | .load e => tieVarsInB e
  | .descr e => tieVarsInB e

private lemma tie_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, tieVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => by
    simp only [tieVarsInB, decide_eq_true_eq] at h
    exact ⟨h.1, lt_of_lt_of_le h.2 h294⟩
  | .bin _ _ _, h => by
    simp only [tieVarsInB, Bool.and_eq_true] at h
    exact ⟨tie_vi h294 h.1, tie_vi h294 h.2⟩
  | .load e, h => tie_vi (e := e) h294 h
  | .descr e, h => tie_vi (e := e) h294 h

private def tieStmtSltB : MemStmt → Bool
  | .nop => true
  | .setConst d _ => decide (d < 294)
  | .copy d s => decide (d < 294 ∧ s < 294)
  | .binOp _ d a b => decide (d < 294 ∧ a < 294 ∧ b < 294)
  | .loadInd d a => decide (d < 294 ∧ a < 294)
  | .storeInd a v => decide (a < 294 ∧ v < 294)
  | .loadDescr d a => decide (d < 294 ∧ a < 294)
  | .storeOut a v => decide (a < 294 ∧ v < 294)
  | .assertNZ c => decide (c < 294)
  | .ifZero c s1 s2 => decide (c < 294) && tieStmtSltB s1 && tieStmtSltB s2
  | .whileLt i b s => decide (i < 294 ∧ b < 294) && tieStmtSltB s
  | .seq s1 s2 => tieStmtSltB s1 && tieStmtSltB s2

private lemma tie_slt_of_b {bd : ℕ} (h294 : 294 ≤ bd) :
    ∀ {s : MemStmt}, tieStmtSltB s = true → s.AllSlotsLt bd
  | .nop, _ => trivial
  | .setConst _ _, h => lt_of_lt_of_le (of_decide_eq_true h) h294
  | .copy _ _, h =>
    let ⟨a, b⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294⟩
  | .binOp _ _ _ _, h =>
    let ⟨a, b, c⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294, lt_of_lt_of_le c h294⟩
  | .loadInd _ _, h =>
    let ⟨a, b⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294⟩
  | .storeInd _ _, h =>
    let ⟨a, b⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294⟩
  | .loadDescr _ _, h =>
    let ⟨a, b⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294⟩
  | .storeOut _ _, h =>
    let ⟨a, b⟩ := of_decide_eq_true h
    ⟨lt_of_lt_of_le a h294, lt_of_lt_of_le b h294⟩
  | .assertNZ _, h => lt_of_lt_of_le (of_decide_eq_true h) h294
  | .ifZero _ _ _, h => by
    simp only [tieStmtSltB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨lt_of_lt_of_le h.1.1 h294, tie_slt_of_b h294 h.1.2, tie_slt_of_b h294 h.2⟩
  | .whileLt _ _ _, h => by
    simp only [tieStmtSltB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨lt_of_lt_of_le h.1.1 h294, lt_of_lt_of_le h.1.2 h294, tie_slt_of_b h294 h.2⟩
  | .seq _ _, h => by
    simp only [tieStmtSltB, Bool.and_eq_true] at h
    exact ⟨tie_slt_of_b h294 h.1, tie_slt_of_b h294 h.2⟩

private lemma tieHPhase0a_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (n : ℕ) :
    (tieHPhase0a n).AllSlotsLt (2 ^ w) := by
  dsimp only [tieHPhase0a, mSeqList]
  exact ⟨tie_slt_of_b h294 rfl,
    hWriteStaticList_allSlotsLt w dvHeap h32 ⟨by decide, by dsimp [dvHeap]; omega⟩ _,
    tie_slt_of_b h294 rfl⟩

private lemma tieHPhase0b_slt {w : ℕ} (h294 : 294 ≤ 2 ^ w) (n : ℕ) :
    (tieHPhase0b n).AllSlotsLt (2 ^ w) :=
  tie_slt_of_b h294 rfl

private lemma tieHPass1_slt {w : ℕ} (h294 : 294 ≤ 2 ^ w) (n : ℕ) :
    (tieHPass1 n).AllSlotsLt (2 ^ w) :=
  tie_slt_of_b h294 rfl

private lemma tieHPhase2_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    tieHPhase2.AllSlotsLt (2 ^ w) :=
  ⟨tie_slt_of_b h294 rfl, hBuildFGFromLists_allSlotsLt w h32 h294, tie_slt_of_b h294 rfl⟩

private lemma tieHPass3_slt {w : ℕ} (h294 : 294 ≤ 2 ^ w) (n libOffB : ℕ) :
    (tieHPass3 n libOffB).AllSlotsLt (2 ^ w) :=
  tie_slt_of_b h294 rfl

private lemma tieHPhase4_slt {w : ℕ} (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) :
    tieHPhase4.AllSlotsLt (2 ^ w) :=
  ⟨tie_slt_of_b h294 rfl, tie_slt_of_b h294 rfl, tie_slt_of_b h294 rfl,
    hAllocAndRunExecFlatStep_allSlotsLt w (eC 2) h32 h294 (by decide) trivial⟩

lemma hBuildTie_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w) (n libOffB : ℕ) :
    (hBuildTie n libOffB).AllSlotsLt (2 ^ w) :=
  ⟨tieHPhase0a_slt h32 h294 n, tieHPhase0b_slt h294 n, tieHPass1_slt h294 n,
    tieHPhase2_slt h32 h294, tieHPass3_slt h294 n libOffB, tieHPhase4_slt h32 h294⟩

private lemma tie_mc_seq {Bnd : ℕ} {s1 s2 : MemStmt}
    (h1 : s1.maxConst < Bnd) (h2 : s2.maxConst < Bnd) :
    (MemStmt.seq s1 s2).maxConst < Bnd :=
  max_lt h1 h2

private lemma tie_mc_for {Bnd idx bnd hiS : ℕ} {s : MemStmt}
    (h2 : 2 ≤ Bnd) (hs : s.maxConst < Bnd) :
    (hForRange idx bnd (eC 0) (eV hiS) s).maxConst < Bnd := by
  rw [hForRange_maxConst]; simp only [HExpr.maxConst]; omega

private lemma tie_mc_s2 {Bnd p s0 s1 : ℕ} (h2 : 2 ≤ Bnd) :
    (hStorePair (eV p) (eV s0) (eV s1)).maxConst < Bnd :=
  hStorePair_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)

private lemma tie_mc_s3 {Bnd p s0 s1 s2 : ℕ} (h3 : 3 ≤ Bnd) :
    (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)).maxConst < Bnd :=
  hStoreTriple_maxConst (by omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega) (by simp [HExpr.maxConst]; omega)
    (by simp [HExpr.maxConst]; omega)

private lemma tie_mc_p0a {Bnd : ℕ} (n : ℕ) (h9 : 9 ≤ Bnd) (hD : 2 ^ n ≤ Bnd) :
    (tieHPhase0a n).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h8 : 8 < Bnd := by omega
  have hn : n < Bnd := lt_of_lt_of_le Nat.lt_two_pow_self hD
  have hws := hWriteStaticList_maxConst Bnd dvHeap (tieFinPermInvWords n)
    (fun v hv => lt_of_lt_of_le (tieFinPermInvWords_mem_lt n v hv) hD) h1
  dsimp only [tieHPhase0a, mSeqList]
  simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
    h0, h1, h8, hn, hws, and_self]

private lemma tie_mc_p0b {Bnd : ℕ} (n : ℕ) (h9 : 9 ≤ Bnd) (hD : 2 ^ n ≤ Bnd) :
    (tieHPhase0b n).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have h3 : 3 < Bnd := by omega
  have hn : n < Bnd := lt_of_lt_of_le Nat.lt_two_pow_self hD
  dsimp only [tieHPhase0b, mSeqList]
  simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
    h0, h1, h2, h3, hn, and_self]

private lemma tie_mc_p1 {Bnd : ℕ} (n : ℕ) (h9 : 9 ≤ Bnd) (hD : 2 ^ n ≤ Bnd) :
    (tieHPass1 n).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have h3 : 3 < Bnd := by omega
  have h4 : 4 < Bnd := by omega
  have h5 : 5 < Bnd := by omega
  have h6 : 6 < Bnd := by omega
  have hn : n < Bnd := lt_of_lt_of_le Nat.lt_two_pow_self hD
  have hm : 2 ^ n - 1 < Bnd := by have := Nat.two_pow_pos n; omega
  have hs2 : ∀ p s0 s1, (hStorePair (eV p) (eV s0) (eV s1)).maxConst < Bnd :=
    fun _ _ _ => tie_mc_s2 (by omega)
  have hs3 : ∀ p s0 s1 s2, (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)).maxConst < Bnd :=
    fun _ _ _ _ => tie_mc_s3 (by omega)
  have hsh : (tieHShiftPos n).maxConst < Bnd := by
    dsimp only [tieHShiftPos, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff, h0, hn, and_self]
  have hda : (tieHDecodeA n).maxConst < Bnd := by
    dsimp only [tieHDecodeA, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h6, hn, hm, and_self]
  have hdb : (tieHDecodeB n).maxConst < Bnd := by
    dsimp only [tieHDecodeB, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, hn, and_self]
  have hel : (tieHExtLoop n).maxConst < Bnd := by
    dsimp only [tieHExtLoop, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, hStore_maxConst,
      HExpr.maxConst, max_lt_iff, h0, h1, hn, and_self]
  have hem : (tieHExtMeta n).maxConst < Bnd := by
    dsimp only [tieHExtMeta, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, hStore_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, h2, h3, hsh, hs3, and_self]
  have hha : (tieHExtHdrA n).maxConst < Bnd := by
    dsimp only [tieHExtHdrA, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, hStore_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h3, h4, h5, hm, hsh, and_self]
  have hhb : tieHExtHdrB.maxConst < Bnd := by
    dsimp only [tieHExtHdrB, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, hStore_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h2, hs2, and_self]
  have htl : (tieHTrueLoop n).maxConst < Bnd := by
    dsimp only [tieHTrueLoop, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, hStore_maxConst,
      HExpr.maxConst, max_lt_iff, h0, h1, h3, hn, hs3, and_self]
  have hlw : (tieHLoadInWd n).maxConst < Bnd := by
    dsimp only [tieHLoadInWd, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h3, h4, h5, h6, hn, and_self]
  have hfl : (tieHFalseLoop n).maxConst < Bnd := by
    dsimp only [tieHFalseLoop, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, hStore_maxConst,
      HExpr.maxConst, max_lt_iff, h0, h1, h3, hn, hlw, hs3, and_self]
  exact tie_mc_for (by omega) (tie_mc_seq hda (tie_mc_seq hdb (tie_mc_seq hel (tie_mc_seq hem
    (tie_mc_seq hha (tie_mc_seq hhb (tie_mc_seq htl hfl)))))))

private lemma tie_mc_p3 {Bnd : ℕ} (n libOffB : ℕ) (h9 : 9 ≤ Bnd) (hD : 2 ^ n ≤ Bnd)
    (hLib : libOffB + 2 < Bnd) : (tieHPass3 n libOffB).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h1 : 1 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have h3 : 3 < Bnd := by omega
  have h4 : 4 < Bnd := by omega
  have h5 : 5 < Bnd := by omega
  have h7 : 7 < Bnd := by omega
  have hn : n < Bnd := lt_of_lt_of_le Nat.lt_two_pow_self hD
  have hs3 : ∀ p s0 s1 s2, (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)).maxConst < Bnd :=
    fun _ _ _ _ => tie_mc_s3 (by omega)
  have heq : (hEmitEqBlockOp (eC (libOffB + 2))).maxConst < Bnd :=
    hEmitEqBlockOp_maxConst (Bnd := Bnd) (eC (libOffB + 2)) (by omega) hLib
  have hi : tieHDescInit.maxConst < Bnd := by
    dsimp only [tieHDescInit, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h2, h3, h7, and_self]
  have hpa : tieHDescPreA.maxConst < Bnd := by
    dsimp only [tieHDescPreA, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, h2, h3, h4, h5, and_self]
  have hpb : (tieHDescPreB n).maxConst < Bnd := by
    dsimp only [tieHDescPreB, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h7, hn, and_self]
  have hto : (tieHEmitTrueOps libOffB).maxConst < Bnd := by
    dsimp only [tieHEmitTrueOps, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, h2, h3, heq, and_self]
  have hfo : (tieHEmitFalseOps libOffB).maxConst < Bnd := by
    dsimp only [tieHEmitFalseOps, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, h2, h3, heq, and_self]
  have hw7 : (hWrite7Row (eV dvTmp1) (eV dvWorkC) (eC 0) (eC 0) (eV dvOpsDst) (eV dvRoundK)
      (eC 1) (eV dvChArrPtr)).maxConst < Bnd :=
    hWrite7Row_maxConst (by omega) h0 h0 h0 h0 h0 h0 h1 h0
  have hcp : tieHEmitCopies.maxConst < Bnd := by
    dsimp only [tieHEmitCopies, mSeqList]
    simp only [MemStmt.maxConst, hForRange_maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, h1, h2, h3, h7, hs3, hw7, and_self]
  exact tie_mc_seq hi (tie_mc_for (by omega)
    (tie_mc_seq hpa (tie_mc_seq hpb (tie_mc_seq hto (tie_mc_seq hfo hcp)))))

lemma hBuildTie_maxConst {Bnd : ℕ} (n libOffB : ℕ)
    (h9 : 9 ≤ Bnd) (hD : 2 ^ n ≤ Bnd) (hLib : libOffB + 2 < Bnd) :
    (hBuildTie n libOffB).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have h2 : 2 < Bnd := by omega
  have hp2 : tieHPhase2.maxConst < Bnd := by
    dsimp only [tieHPhase2, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, hBuildFGFromLists_maxConst (Bnd := Bnd) (by omega), and_self]
  have hp4 : tieHPhase4.maxConst < Bnd := by
    dsimp only [tieHPhase4, mSeqList]
    simp only [MemStmt.maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff,
      h0, hAllocAndRunExecFlatStep_maxConst (Bnd := Bnd) (libEqE := eC 2) (by omega) h2, and_self]
  exact tie_mc_seq (tie_mc_p0a n h9 hD) (tie_mc_seq (tie_mc_p0b n h9 hD)
    (tie_mc_seq (tie_mc_p1 n h9 hD) (tie_mc_seq hp2 (tie_mc_seq (tie_mc_p3 n libOffB h9 hD hLib)
      hp4))))

private lemma tieHPhase0a_noStoreOut (n : ℕ) : (tieHPhase0a n).NoStoreOut = true := by
  dsimp only [tieHPhase0a, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, hAssign_noStoreOut, hWriteStaticList_noStoreOut,
    and_self]

lemma tieHP1Body_noStoreOut (n : ℕ) : (tieHP1Body n).NoStoreOut = true := rfl
lemma tieHDescBody_noStoreOut (n libOffB : ℕ) :
    (tieHDescBody n libOffB).NoStoreOut = true := rfl

lemma hBuildTie_noStoreOut (n libOffB : ℕ) : (hBuildTie n libOffB).NoStoreOut = true := by
  dsimp only [hBuildTie, tieHPhase2, tieHPhase4, mSeqList]
  simp only [MemStmt.NoStoreOut, Bool.and_eq_true, tieHPhase0a_noStoreOut,
    hAssign_noStoreOut, hBuildFGFromLists_noStoreOut, hAllocAndRunExecFlatStep_noStoreOut,
    true_and, and_true]
  exact ⟨rfl, rfl, rfl⟩

end TieDefs

/-! ### §3: Execution Combinators and Micro-Lemmas -/

section TieExecMicro

def tieRuns (w R A u : ℕ) (Dc : ℕ → ℕ) (s : MemStmt) (cost : ℕ)
    (wm : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ (om : ℕ → ℕ) (rem : ℕ), (∀ a, wm a < 2 ^ w) → cost ≤ rem →
    ∃ wm' rem', evalMemStmt w R A u Dc s wm om rem = some (wm', om, rem') ∧
      rem - cost ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧ P wm'

lemma tieRuns_le {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {c1 c2 : ℕ}
    {wm : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (h : tieRuns w R A u Dc s c1 wm P) (hc : c1 ≤ c2) :
    tieRuns w R A u Dc s c2 wm P := by
  intro om rem hwm hrem
  obtain ⟨wm', rem', he, hr, hw', hp⟩ := h om rem hwm (le_trans hc hrem)
  exact ⟨wm', rem', he, by omega, hw', hp⟩

lemma tieRuns_post {w R A u : ℕ} {Dc : ℕ → ℕ} {s : MemStmt} {c : ℕ}
    {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h : tieRuns w R A u Dc s c wm P) (hPQ : ∀ wm', P wm' → Q wm') :
    tieRuns w R A u Dc s c wm Q := by
  intro om rem hwm hrem
  obtain ⟨wm', rem', he, hr, hw', hp⟩ := h om rem hwm hrem
  exact ⟨wm', rem', he, hr, hw', hPQ wm' hp⟩

lemma tieRuns_bind {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {c1 c2 : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h1 : tieRuns w R A u Dc s1 c1 wm P)
    (h2 : ∀ wm1, P wm1 → tieRuns w R A u Dc s2 c2 wm1 Q) :
    tieRuns w R A u Dc (.seq s1 s2) (c1 + c2) wm Q := by
  intro om rem hwm hrem
  obtain ⟨w1, r1, e1, hr1, hw1, hp1⟩ := h1 om rem hwm (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hq2⟩ := h2 w1 hp1 om r1 hw1 (by omega)
  exact ⟨w2, r2, hMemStmt_seq_eq (by omega) hwm e1 e2, by omega, hw2, hq2⟩

lemma tieRuns_bind_lt {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    {s1 s2 : MemStmt} {c1 c2 : ℕ} {wm : ℕ → ℕ} {P Q : (ℕ → ℕ) → Prop}
    (h1 : tieRuns w R A u Dc s1 c1 wm P)
    (h2 : ∀ wm1, (∀ a, wm1 a < 2 ^ w) → P wm1 → tieRuns w R A u Dc s2 c2 wm1 Q) :
    tieRuns w R A u Dc (.seq s1 s2) (c1 + c2) wm Q := by
  intro om rem hwm hrem
  obtain ⟨w1, r1, e1, hr1, hw1, hp1⟩ := h1 om rem hwm (by omega)
  obtain ⟨w2, r2, e2, hr2, hw2, hq2⟩ := h2 w1 hw1 hp1 om r1 hw1 (by omega)
  exact ⟨w2, r2, hMemStmt_seq_eq (by omega) hwm e1 e2, by omega, hw2, hq2⟩

lemma tie_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

lemma tie_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

lemma tie_pow_half {w : ℕ} (hw : 9 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := pow_succ' 2 (w - 1)

lemma tie_ev_v {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by
  rw [← h]; rfl

lemma tie_ev_shl {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e1 = some a) (h2 : evalHExpr w R A Dc wm e2 = some b)
    (hb : b < w) (hlt : a * 2 ^ b < 2 ^ w) :
    evalHExpr w R A Dc wm (eShl e1 e2) = some (a * 2 ^ b) := by
  rw [evalHExpr_shl h1 h2 hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

lemma tie_ev_shr {w R A : ℕ} {Dc wm : ℕ → ℕ} {e1 e2 : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e1 = some a) (h2 : evalHExpr w R A Dc wm e2 = some b)
    (hb : b < w) (ha : a < 2 ^ w) :
    evalHExpr w R A Dc wm (eShr e1 e2) = some (a / 2 ^ b) := by
  rw [evalHExpr_shr h1 h2 hb ha, Nat.shiftRight_eq_div_pow]

lemma tie_a_gen {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst : ℕ) (e : HExpr) (cost val : ℕ)
    (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (hl : e.LoadsGe 32 w R A Dc wm) (he : evalHExpr w R A Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ cost) :
    tieRuns w R A u Dc (hAssign dst e) cost wm
      (fun wm' => wm' dst = val ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  intro om rem hwm hrem
  obtain ⟨wm', rem', hev, hr, hw', hval, hfr⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) (dst := dst) (e := e)
      (om := om) (rem := rem) (by omega) hd hv hwm hl he (le_trans hc hrem)
  exact ⟨wm', rem', hev, by omega, hw', hval, hfr⟩

lemma tie_a_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst c : ℕ) (hc : c < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eC c)) 50 wm
      (fun wm' => wm' dst = c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  tie_a_gen hw dst (eC c) 50 c (by simp [HExpr.depth]) trivial trivial
    (evalHExpr_const hc) (by dsimp only [hExprCost]; omega)

lemma tie_a_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {v : ℕ} (hs : 32 ≤ s ∧ s < 294) (hv : wm s = v) :
    tieRuns w R A u Dc (hAssign dst (eV s)) 50 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst (eV s) 50 v (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ trivial
    (tie_ev_v hv) (by dsimp only [hExprCost]; omega)

lemma tie_a_add_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a) (hlt : a + c < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s) (eC c))) 120 wm
      (fun wm' => wm' dst = a + c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a + c) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ (evalHExpr_add (tie_ev_v ha) (evalHExpr_const (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_add_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a + b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a + b) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_add (tie_ev_v ha) (tie_ev_v hb) hlt) (by dsimp only [hExprCost]; omega)

lemma tie_a_sub_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hle : c ≤ a) (haw : a < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eSub (eV s) (eC c))) 120 wm
      (fun wm' => wm' dst = a - c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a - c) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ (evalHExpr_sub (tie_ev_v ha) (evalHExpr_const (by omega)) haw
      (by omega) hle) (by dsimp only [hExprCost]; omega)

lemma tie_a_sub_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hle : b ≤ a) (haw : a < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eSub (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a - b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a - b) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_sub (tie_ev_v ha) (tie_ev_v hb) haw (by omega) hle)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_and_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s k : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a) (hk : 2 ^ k - 1 < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAnd (eV s) (eC (2 ^ k - 1)))) 120 wm
      (fun wm' => wm' dst = a % 2 ^ k ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  refine tie_a_gen hw dst _ 120 (a % 2 ^ k) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ ?_ (by dsimp only [hExprCost]; omega)
  rw [evalHExpr_band (tie_ev_v ha) (evalHExpr_const hk), Nat.and_two_pow_sub_one_eq_mod]

lemma tie_a_and_mask {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 k : ℕ) {a : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hm : wm s2 = 2 ^ k - 1) :
    tieRuns w R A u Dc (hAssign dst (eAnd (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a % 2 ^ k ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  refine tie_a_gen hw dst _ 120 (a % 2 ^ k) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩ ?_ (by dsimp only [hExprCost]; omega)
  rw [evalHExpr_band (tie_ev_v ha) (tie_ev_v hm), Nat.and_two_pow_sub_one_eq_mod]

lemma tie_a_xor_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) :
    tieRuns w R A u Dc (hAssign dst (eXor (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a ^^^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a ^^^ b) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (evalHExpr_xor (tie_ev_v ha) (tie_ev_v hb)) (by dsimp only [hExprCost]; omega)

lemma tie_a_shl1_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {b : ℕ} (hs : 32 ≤ s ∧ s < 294) (hb : wm s = b) (hbw : b < w) :
    tieRuns w R A u Dc (hAssign dst (eShl (eC 1) (eV s))) 120 wm
      (fun wm' => wm' dst = 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have h512 := tie_512 hw
  have hlt : 1 * 2 ^ b < 2 ^ w := by
    rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hbw
  refine tie_a_gen hw dst _ 120 (2 ^ b) (by simp [HExpr.depth]) ⟨trivial, ⟨hs.1, by omega⟩⟩
    ⟨trivial, trivial⟩ ?_ (by dsimp only [hExprCost]; omega)
  simpa [Nat.one_mul] using tie_ev_shl (evalHExpr_const (by omega)) (tie_ev_v hb) hbw hlt

lemma tie_a_shl_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hcw : c < w) (hlt : a * 2 ^ c < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eShl (eV s) (eC c))) 120 wm
      (fun wm' => wm' dst = a * 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have hc2 : c < 2 ^ w := lt_trans hcw Nat.lt_two_pow_self
  exact tie_a_gen hw dst _ 120 (a * 2 ^ c) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ (tie_ev_shl (tie_ev_v ha) (evalHExpr_const hc2) hcw hlt)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_shl_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) (hlt : a * 2 ^ b < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eShl (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a * 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a * 2 ^ b) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (tie_ev_shl (tie_ev_v ha) (tie_ev_v hb) hbw hlt) (by dsimp only [hExprCost]; omega)

lemma tie_a_shr_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a : ℕ} (hs : 32 ≤ s ∧ s < 294) (ha : wm s = a)
    (hcw : c < w) (haw : a < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eShr (eV s) (eC c))) 120 wm
      (fun wm' => wm' dst = a / 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have hc2 : c < 2 ^ w := lt_trans hcw Nat.lt_two_pow_self
  exact tie_a_gen hw dst _ 120 (a / 2 ^ c) (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨trivial, trivial⟩ (tie_ev_shr (tie_ev_v ha) (evalHExpr_const hc2) hcw haw)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_shr_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hbw : b < w) (haw : a < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eShr (eV s1) (eV s2))) 120 wm
      (fun wm' => wm' dst = a / 2 ^ b ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 120 (a / 2 ^ b) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (tie_ev_shr (tie_ev_v ha) (tie_ev_v hb) hbw haw) (by dsimp only [hExprCost]; omega)

lemma tie_a_add_shl_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 c : ℕ) {a b : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hcw : c < w) (hlt : a + b * 2 ^ c < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eShl (eV s2) (eC c)))) 180 wm
      (fun wm' => wm' dst = a + b * 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have hc2 : c < 2 ^ w := lt_trans hcw Nat.lt_two_pow_self
  exact tie_a_gen hw dst _ 180 (a + b * 2 ^ c) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨⟨h2.1, by omega⟩, trivial⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (tie_ev_v ha)
      (tie_ev_shl (tie_ev_v hb) (evalHExpr_const hc2) hcw (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_add_shl_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 s3 : ℕ) {a b c : ℕ}
    (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294) (h3 : 32 ≤ s3 ∧ s3 < 294)
    (ha : wm s1 = a) (hb : wm s2 = b) (hc : wm s3 = c)
    (hcw : c < w) (hlt : a + b * 2 ^ c < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eShl (eV s2) (eV s3)))) 180 wm
      (fun wm' => wm' dst = a + b * 2 ^ c ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 180 (a + b * 2 ^ c) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨⟨h2.1, by omega⟩, ⟨h3.1, by omega⟩⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (tie_ev_v ha) (tie_ev_shl (tie_ev_v hb) (tie_ev_v hc) hcw (by omega)) hlt)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_add_mul_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 c : ℕ) {a i : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (hc : c < 256) (ha : wm s1 = a) (hi : wm s2 = i) (hlt : a + c * i < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) (66 * w + 210) wm
      (fun wm' => wm' dst = a + c * i ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have := tie_256_half hw
  have hm : evalHExpr w R A Dc wm (eMul (eV s2) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (tie_ev_v hi) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)
  exact tie_a_gen hw dst _ (66 * w + 210) (a + c * i) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨⟨h2.1, by omega⟩, trivial⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (tie_ev_v ha) hm hlt) (by dsimp only [hExprCost]; omega)

lemma tie_a_add_mul_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 s3 : ℕ) {a i m : ℕ}
    (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294) (h3 : 32 ≤ s3 ∧ s3 < 294)
    (ha : wm s1 = a) (hi : wm s2 = i) (hm : wm s3 = m)
    (hmh : m < 2 ^ (w - 1)) (hlt : a + i * m < 2 ^ w) :
    tieRuns w R A u Dc (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eV s3)))) (66 * w + 210) wm
      (fun wm' => wm' dst = a + i * m ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ (66 * w + 210) (a + i * m) (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨⟨h2.1, by omega⟩, ⟨h3.1, by omega⟩⟩⟩ ⟨trivial, ⟨trivial, trivial⟩⟩
    (evalHExpr_add (tie_ev_v ha) (evalHExpr_mul (tie_ev_v hi) (tie_ev_v hm) (by omega) hmh) hlt)
    (by dsimp only [hExprCost]; omega)

lemma tie_a_ld_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 294)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) :
    tieRuns w R A u Dc (hAssign dst (eLoad (eV s))) 80 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) :=
  have := tie_512 hw
  tie_a_gen hw dst _ 80 v (by simp [HExpr.depth]) ⟨hs.1, by omega⟩
    ⟨trivial, a, tie_ev_v ha, ha32⟩
    (by rw [← hm]; exact evalHExpr_load (tie_ev_v ha)) (by dsimp only [hExprCost]; omega)

lemma tie_a_ld_c {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s c : ℕ) {a v : ℕ} (hs : 32 ≤ s ∧ s < 294)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v) :
    tieRuns w R A u Dc (hAssign dst (eLoad (eAdd (eV s) (eC c)))) 150 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have hea := evalHExpr_add (tie_ev_v (w := w) (R := R) (A := A) (Dc := Dc) ha)
    (evalHExpr_const (by omega)) hlt
  exact tie_a_gen hw dst _ 150 v (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    (by rw [← hm]; exact evalHExpr_load hea) (by dsimp only [hExprCost]; omega)

lemma tie_a_ld_vv {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (dst s1 s2 : ℕ) {a i v : ℕ} (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm s1 = a) (hi : wm s2 = i) (ha32 : 32 ≤ a) (hlt : a + i < 2 ^ w)
    (hm : wm (a + i) = v) :
    tieRuns w R A u Dc (hAssign dst (eLoad (eAdd (eV s1) (eV s2)))) 150 wm
      (fun wm' => wm' dst = v ∧ ∀ x, 32 ≤ x → x ≠ dst → wm' x = wm x) := by
  have := tie_512 hw
  have hea := evalHExpr_add (tie_ev_v (w := w) (R := R) (A := A) (Dc := Dc) ha)
    (tie_ev_v hi) hlt
  exact tie_a_gen hw dst _ 150 v (by simp [HExpr.depth])
    ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩ ⟨⟨trivial, trivial⟩, a + i, hea, by omega⟩
    (by rw [← hm]; exact evalHExpr_load hea) (by dsimp only [hExprCost]; omega)

lemma tie_s_v {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (p s : ℕ) {a v : ℕ} (hp : 32 ≤ p ∧ p < 294) (hs : 32 ≤ s ∧ s < 294)
    (ha : wm p = a) (hv : wm s = v) :
    tieRuns w R A u Dc (hStore (eV p) (eV s)) 80 wm
      (fun wm' => wm' a = v ∧ ∀ x, 32 ≤ x → x ≠ a → wm' x = wm x) := by
  intro om rem hwm hrem
  have := tie_512 hw
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := eV p) (valE := eV s)
      (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨hp.1, by omega⟩ ⟨hs.1, by omega⟩ hwm trivial trivial (tie_ev_v ha) (tie_ev_v hv)
      (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hval, hfr⟩

lemma tie_s_vv {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (p si sv : ℕ) {a i v : ℕ}
    (hp : 32 ≤ p ∧ p < 294) (hi : 32 ≤ si ∧ si < 294) (hs : 32 ≤ sv ∧ sv < 294)
    (ha : wm p = a) (hii : wm si = i) (hv : wm sv = v) (hlt : a + i < 2 ^ w) :
    tieRuns w R A u Dc (hStore (eAdd (eV p) (eV si)) (eV sv)) 150 wm
      (fun wm' => wm' (a + i) = v ∧ ∀ x, 32 ≤ x → x ≠ a + i → wm' x = wm x) := by
  intro om rem hwm hrem
  have := tie_512 hw
  obtain ⟨wm', rem', he, hr, hw', hval, hfr⟩ :=
    hDoStore (R := R) (A := A) (u := u) (Dc := Dc) (addrE := eAdd (eV p) (eV si)) (valE := eV sv)
      (om := om) (rem := rem) (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨⟨hp.1, by omega⟩, ⟨hi.1, by omega⟩⟩ ⟨hs.1, by omega⟩ hwm ⟨trivial, trivial⟩ trivial
      (evalHExpr_add (tie_ev_v ha) (tie_ev_v hii) hlt) (tie_ev_v hv)
      (by dsimp only [hExprCost]; omega)
  exact ⟨wm', rem', he, by dsimp only [hExprCost] at hr; omega, hw', hval, hfr⟩

lemma tie_s2 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (p s0 s1 : ℕ) {a x0 x1 : ℕ}
    (hp : 32 ≤ p ∧ p < 294) (h0 : 32 ≤ s0 ∧ s0 < 294) (h1 : 32 ≤ s1 ∧ s1 < 294)
    (ha : wm p = a) (hx0 : wm s0 = x0) (hx1 : wm s1 = x1)
    (ha300 : 300 ≤ a) (hlt : a + 1 < 2 ^ w) :
    tieRuns w R A u Dc (hStorePair (eV p) (eV s0) (eV s1)) 220 wm
      (fun wm' => wm' a = x0 ∧ wm' (a + 1) = x1 ∧
        ∀ x, 32 ≤ x → (x < a ∨ a + 2 ≤ x) → wm' x = wm x) := by
  intro om rem hwm hrem
  have := tie_512 hw
  obtain ⟨wm', rem', he, hr, v0, v1, hfr⟩ :=
    evalMemStmt_hStorePair (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      (pE := eV p) (v0 := eV s0) (v1 := eV s1)
      (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      ⟨hp.1, by omega⟩ ⟨h0.1, by omega⟩ ⟨h1.1, by omega⟩ hwm (by omega) hlt
      trivial trivial (fun _ _ => trivial) (tie_ev_v ha) (tie_ev_v hx0)
      (fun w' hf => tie_ev_v ((hf s1 h1.1 (by omega)).trans hx1))
      (fun w' hf => ⟨trivial, tie_ev_v ((hf p hp.1 (by omega)).trans ha)⟩)
      (by dsimp only [hExprCost]; omega)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  dsimp only [hExprCost] at hr
  exact ⟨wm', rem', he, le_trans (Nat.sub_le_sub_left (by decide) rem) hr, hw', v0, v1, hfr⟩

lemma tie_s3 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (p s0 s1 s2 : ℕ) {a x0 x1 x2 : ℕ}
    (hp : 32 ≤ p ∧ p < 294) (h0 : 32 ≤ s0 ∧ s0 < 294)
    (h1 : 32 ≤ s1 ∧ s1 < 294) (h2 : 32 ≤ s2 ∧ s2 < 294)
    (ha : wm p = a) (hx0 : wm s0 = x0) (hx1 : wm s1 = x1) (hx2 : wm s2 = x2)
    (ha300 : 300 ≤ a) (hlt : a + 2 < 2 ^ w) :
    tieRuns w R A u Dc (hStoreTriple (eV p) (eV s0) (eV s1) (eV s2)) 360 wm
      (fun wm' => wm' a = x0 ∧ wm' (a + 1) = x1 ∧ wm' (a + 2) = x2 ∧
        ∀ x, 32 ≤ x → (x < a ∨ a + 3 ≤ x) → wm' x = wm x) := by
  intro om rem hwm hrem
  have := tie_512 hw
  obtain ⟨wm', rem', he, hr, v0, v1, v2, hfr⟩ :=
    evalMemStmt_hStoreTriple (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      (pE := eV p) (v0 := eV s0) (v1 := eV s1) (v2 := eV s2)
      (by omega) (by simp [HExpr.depth]) (by simp [HExpr.depth]) (by simp [HExpr.depth])
      (by simp [HExpr.depth]) ⟨hp.1, by omega⟩ ⟨h0.1, by omega⟩ ⟨h1.1, by omega⟩
      ⟨h2.1, by omega⟩ hwm (by omega) hlt trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
      (tie_ev_v ha) (tie_ev_v hx0)
      (fun w' hf => tie_ev_v ((hf s1 h1.1 (by omega)).trans hx1))
      (fun w' hf => tie_ev_v ((hf s2 h2.1 (Or.inl (by omega))).trans hx2))
      (fun w' hf => ⟨trivial, tie_ev_v ((hf p hp.1 (Or.inl (by omega))).trans ha)⟩)
      (by dsimp only [hExprCost]; omega)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  dsimp only [hExprCost] at hr
  exact ⟨wm', rem', he, le_trans (Nat.sub_le_sub_left (by decide) rem) hr, hw', v0, v1, v2, hfr⟩

lemma tie_w7_desc {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    {a nB opsP twoD chP : ℕ}
    (ha : wm dvTmp1 = a) (h0 : wm dvWorkC = nB) (h3 : wm dvOpsDst = opsP)
    (h4 : wm dvRoundK = twoD) (h6 : wm dvChArrPtr = chP)
    (ha300 : 300 ≤ a) (hlt : a + 6 < 2 ^ w) :
    tieRuns w R A u Dc
      (hWrite7Row (eV dvTmp1) (eV dvWorkC) (eC 0) (eC 0) (eV dvOpsDst) (eV dvRoundK) (eC 1)
        (eV dvChArrPtr)) 950 wm
      (fun wm' => wm' a = nB ∧ wm' (a + 1) = 0 ∧ wm' (a + 2) = 0 ∧ wm' (a + 3) = opsP ∧
        wm' (a + 4) = twoD ∧ wm' (a + 5) = 1 ∧ wm' (a + 6) = chP ∧
        ∀ x, 32 ≤ x → x ≠ dvTmp8 → (x < a ∨ a + 7 ≤ x) → wm' x = wm x) := by
  intro om rem hwm hrem
  have h512 := tie_512 hw
  have h294 : 294 ≤ 2 ^ w := by omega
  obtain ⟨wm', rem', he, hr, _, v0, v1, v2, v3, v4, v5, v6, hfr⟩ :=
    evalMemStmt_hWrite7Row (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      (pE := eV dvTmp1) (v0 := eV dvWorkC) (v1 := eC 0) (v2 := eC 0)
      (v3 := eV dvOpsDst) (v4 := eV dvRoundK) (v5 := eC 1) (v6 := eV dvChArrPtr)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (tie_vi h294 (by decide)) (tie_vi h294 (by decide)) trivial trivial
      (tie_vi h294 (by decide)) (tie_vi h294 (by decide)) trivial (tie_vi h294 (by decide))
      hwm ha300 hlt trivial (tie_ev_v ha)
      (fun w' _ hf => ⟨trivial, tie_ev_v ((hf _ (by decide) (by decide)).trans h0)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
      (fun w' hf => ⟨trivial, tie_ev_v ((hf _ (by decide) (by decide)
        (Or.inl (by dsimp [dvOpsDst]; omega))).trans h3)⟩)
      (fun w' hf => ⟨trivial, tie_ev_v ((hf _ (by decide) (by decide)
        (Or.inl (by dsimp [dvRoundK]; omega))).trans h4)⟩)
      (fun _ _ => ⟨trivial, evalHExpr_const (by omega)⟩)
      (fun w' hf => ⟨trivial, tie_ev_v ((hf _ (by decide) (by decide)
        (Or.inl (by dsimp [dvChArrPtr]; omega))).trans h6)⟩)
      (by dsimp only [hExprCost]; omega)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  dsimp only [hExprCost] at hr
  exact ⟨wm', rem', he, le_trans (Nat.sub_le_sub_left (by decide) rem) hr, hw',
    v0, v1, v2, v3, v4, v5, v6, hfr⟩

lemma tie_emit_eq {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (libEq dstOff srcOff len opAddr argsLo hpCur : ℕ)
    (hLib_w : libEq < 2 ^ w) (h300_op : 300 ≤ opAddr) (h300_hp : 300 ≤ hpCur)
    (hOpEnd : opAddr + 7 < 2 ^ w) (hHpEnd : hpCur + 4 < 2 ^ w)
    (hDisj : opAddr + 7 ≤ hpCur) (hLoHp : argsLo ≤ hpCur)
    (hD5 : wm dvTmp5 = dstOff) (hD6 : wm dvTmp6 = srcOff) (hD7 : wm dvTmp7 = len)
    (hOp : wm dvNewOpPtr = opAddr) (hHp : wm dvHeap = hpCur) :
    tieRuns w R A u Dc (hEmitEqBlockOp (eC libEq)) 1950 wm
      (fun wm' => wm' dvNewOpPtr = opAddr + 7 ∧ wm' dvHeap = hpCur + 4 ∧
        SymOpMem wm' opAddr (eqBlockOp libEq dstOff srcOff len) argsLo (hpCur + 4) ∧
        ∀ x, 32 ≤ x → x ∉ emitEqBlockClobbers →
          (x < opAddr ∨ opAddr + 7 ≤ x) → (x < hpCur ∨ hpCur + 4 ≤ x) → wm' x = wm x) := by
  intro om rem hwm hrem
  obtain ⟨wm', rem', he, hr, h1, h2, h3, h4⟩ :=
    evalMemStmt_hEmitEqBlockOp (R := R) (A := A) (u := u) (Dc := Dc) (om := om) (rem := rem)
      hw (eC libEq) libEq dstOff srcOff len opAddr argsLo hpCur (by simp [HExpr.depth]) trivial
      h300_op h300_hp hOpEnd hHpEnd (Or.inl hDisj) hLoHp hwm hD5 hD6 hD7 hOp hHp
      (fun _ _ => ⟨trivial, evalHExpr_const hLib_w⟩)
      (by dsimp only [emitEqBlockOpCost, hExprCost]; omega)
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  dsimp only [emitEqBlockOpCost, hExprCost] at hr
  exact ⟨wm', rem', he, le_trans (Nat.sub_le_sub_left (by decide) rem) hr,
    hw', h1, h2, h3, h4⟩

lemma tieRuns_for0 {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (idx bnd hiS : ℕ) (body : MemStmt) (stepCost hi : ℕ)
    (hidx : 32 ≤ idx ∧ idx < 294) (hbnd : 32 ≤ bnd ∧ bnd < 294)
    (hhiS : 32 ≤ hiS ∧ hiS < 294) (hne : idx ≠ bnd) (hhi_ne : hiS ≠ idx)
    (hno : body.NoStoreOut = true) (hhi : wm hiS = hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ idx → a ≠ bnd → w2 a = w1 a) →
      Inv k w1 → Inv k w2)
    (hInit : Inv 0 wm)
    (hStep : ∀ k, k < hi → ∀ wk, wk idx = k → wk bnd = hi → Inv k wk →
      tieRuns w R A u Dc body stepCost wk fun wk' =>
        wk' idx = k ∧ wk' bnd = hi ∧ Inv (k + 1) wk') :
    tieRuns w R A u Dc (hForRange idx bnd (eC 0) (eV hiS) body)
      (200 + hi * (stepCost + 200)) wm (Inv hi) := by
  intro om rem hwm hrem
  have h512 := tie_512 hw
  have hhi_w : hi < 2 ^ w := hhi ▸ hwm hiS
  have hcost_le : (hExprCost w (eC 0) + 24) + (hExprCost w (eV hiS) + 24) +
      ((hi - 0) * (stepCost + 174) + 36) ≤ 200 + hi * (stepCost + 200) := by
    dsimp only [hExprCost]
    rw [Nat.sub_zero]
    have hm : hi * (stepCost + 174) ≤ hi * (stepCost + 200) :=
      Nat.mul_le_mul_left hi (by omega)
    omega
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun m w' =>
    m ≤ hi ∧ w' bnd = hi ∧ w' idx = hi - m ∧ Inv (hi - m) w'
  obtain ⟨wm', om', rem', he, hr, hfin⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      idx bnd ⟨hidx.1, by omega⟩ ⟨hbnd.1, by omega⟩ hne (eC 0) (eV hiS) body stepCost
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial ⟨hhiS.1, by omega⟩
      wm om rem 0 hi hwm trivial (evalHExpr_const (by omega))
      (fun w1 hf => ⟨trivial, tie_ev_v ((hf hiS hhiS.1 hhi_ne).trans hhi)⟩)
      (Nat.zero_le _) hhi_w Inv'
      (fun m w1 w2 hf ⟨hm, hb, hi', hI⟩ =>
        ⟨hm, (hf bnd hbnd.1).symm.trans hb, (hf idx hidx.1).symm.trans hi',
          hInv_fr (hi - m) w1 w2 (fun a ha _ _ => (hf a ha).symm) hI⟩)
      (fun w2 hf => by
        rw [Nat.sub_zero]
        refine ⟨le_rfl, ?_, ?_, ?_⟩
        · rw [hf bnd hbnd.1, Function.update_self]
        · rw [hf idx hidx.1, Function.update_of_ne hne, Function.update_self, Nat.sub_self]
        · rw [Nat.sub_self]
          refine hInv_fr 0 wm w2 (fun a ha h1 h2 => ?_) hInit
          rw [hf a ha, Function.update_of_ne h2, Function.update_of_ne h1])
      (fun m w' ⟨hm, hb, hi', _⟩ => ⟨hb, hi', fun hpos => by omega⟩)
      (fun m wk omk remk hpos ⟨hm, hb, hi', hI⟩ hwk hremk => by
        have hklt : hi - m < hi := by omega
        obtain ⟨w1, r1, e1, hr1, _, hi1, hb1, hI1⟩ :=
          hStep (hi - m) hklt wk hi' hb hI omk remk hwk hremk
        refine ⟨w1, omk, r1, e1, hr1, hi1.trans hi'.symm, hb1.trans hb.symm,
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hne.symm, hb1]
        · rw [Function.update_self, hi']; omega
        · rw [show hi - (m - 1) = hi - m + 1 by omega]
          exact hInv_fr (hi - m + 1) w1 _
            (fun a _ h1 _ => Function.update_of_ne h1 _ _) hI1)
      (le_trans hcost_le hrem)
  have hom : om' = om := evalMemStmt_hForRange_om_eq (by omega) hno he
  rw [hom] at he
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  have hIhi : Inv hi wm' := by simpa [Nat.sub_zero] using hfin.2.2.2
  exact ⟨wm', rem', he, le_trans (Nat.sub_le_sub_left hcost_le rem) hr, hw', hIhi⟩

/-! ##### Small frame and interval helpers -/

def tieKeep (cl : List ℕ) (w0 w1 : ℕ → ℕ) : Prop :=
  ∀ x, 32 ≤ x → x ∉ cl → w1 x = w0 x

lemma tieKeep_refl (cl : List ℕ) (w0 : ℕ → ℕ) : tieKeep cl w0 w0 :=
  fun _ _ _ => rfl

lemma tieKeep_step {cl : List ℕ} {w0 w1 w2 : ℕ → ℕ} {d : ℕ}
    (hk : tieKeep cl w0 w1) (hd : d ∈ cl)
    (hf : ∀ x, 32 ≤ x → x ≠ d → w2 x = w1 x) : tieKeep cl w0 w2 :=
  fun x hx hn => (hf x hx (fun h => hn (h ▸ hd))).trans (hk x hx hn)

lemma tieKeep_reg {cl : List ℕ} {w0 w1 : ℕ → ℕ} {s v : ℕ}
    (hk : tieKeep cl w0 w1) (hs : 32 ≤ s ∧ s ∉ cl) (hv : w0 s = v) : w1 s = v :=
  (hk s hs.1 hs.2).trans hv

lemma tieKeep_mem {cl : List ℕ} {w0 w1 : ℕ → ℕ} {x v : ℕ}
    (hk : tieKeep cl w0 w1) (hcl : ∀ y ∈ cl, y < 300) (hx : 300 ≤ x) (hv : w0 x = v) :
    w1 x = v :=
  (hk x (by omega) (fun h => by have := hcl x h; omega)).trans hv

lemma tie_fs {w0 w1 : ℕ → ℕ} {d s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ d → w1 x = w0 x) (hs : 32 ≤ s ∧ s ≠ d) (hv : w0 s = v) :
    w1 s = v := (hf s hs.1 hs.2).trans hv

lemma tie_fh {w0 w1 : ℕ → ℕ} {a s v : ℕ}
    (hf : ∀ x, 32 ≤ x → x ≠ a → w1 x = w0 x) (hs : 32 ≤ s ∧ s < 300) (ha : 300 ≤ a)
    (hv : w0 s = v) : w1 s = v := (hf s hs.1 (by omega)).trans hv

lemma tie_frg {w0 w1 : ℕ → ℕ} {a len s v : ℕ}
    (hf : ∀ x, 32 ≤ x → (x < a ∨ a + len ≤ x) → w1 x = w0 x)
    (hs : 32 ≤ s ∧ s < 300) (ha : 300 ≤ a) (hv : w0 s = v) : w1 s = v :=
  (hf s hs.1 (Or.inl (by omega))).trans hv

lemma tie_nm300 {cl : List ℕ} (hcl : ∀ y ∈ cl, y < 300) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ cl := fun h => by have := hcl x h; omega

lemma tie_nmsub {l1 l2 : List ℕ} (hs : ∀ y ∈ l1, y ∈ l2) {x : ℕ} (hx : x ∉ l2) :
    x ∉ l1 := fun h => hx (hs x h)

lemma tie_ne_nm {l : List ℕ} {d x : ℕ} (hd : d ∈ l) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ hd)

def tieDisjOut (lo len x : ℕ) : Prop := x < lo ∨ lo + len ≤ x

lemma tieDisjOut_of_lt {lo len x : ℕ} (h : x < lo) : tieDisjOut lo len x := Or.inl h
lemma tieDisjOut_of_ge {lo len x : ℕ} (h : lo + len ≤ x) : tieDisjOut lo len x := Or.inr h

lemma tieDisjOut_of_disj_l {a la b lb x : ℕ}
    (hx : a ≤ x ∧ x < a + la) (hd : a + la ≤ b) : tieDisjOut b lb x := Or.inl (by omega)

lemma tieDisjOut_of_disj_r {a la b lb x : ℕ}
    (hx : a ≤ x ∧ x < a + la) (hd : b + lb ≤ a) : tieDisjOut b lb x := Or.inr (by omega)

lemma tieDisjOut_stride {base k i j x : ℕ} (hne : i ≠ j)
    (hx : base + i * k ≤ x ∧ x < base + i * k + k) : tieDisjOut (base + j * k) k x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right k h
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inl (by omega)
  · have hm : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k h
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inr (by omega)

lemma tieDisjOut_stride_l {base k i j x : ℕ} (hne : i ≠ j)
    (hx : base + k * i ≤ x ∧ x < base + k * i + k) : tieDisjOut (base + k * j) k x := by
  rw [Nat.mul_comm k j]
  rw [Nat.mul_comm k i] at hx
  exact tieDisjOut_stride hne hx

lemma tie_mul_add_lt {i m j n : ℕ} (hi : i < m) (hj : j < n) :
    i * n + j < m * n := by
  have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

lemma tie_blk_le {i m k : ℕ} (hi : i < m) : i * k + k ≤ m * k := by
  have h1 : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k hi
  rwa [Nat.add_mul, Nat.one_mul] at h1

lemma tie_blk_le_l {i m k : ℕ} (hi : i < m) : k * i + k ≤ k * m := by
  rw [Nat.mul_comm k i, Nat.mul_comm k m]
  exact tie_blk_le hi

end TieExecMicro

/-! ### §4a: Layout, Phase 0, and Early Pass 1 Execution Proofs -/

section TieExecP0P1a

lemma tie_lin_le {x a b c d t : ℕ} (he : t = a * x + b) (ha : a ≤ c) (hb : b ≤ d) :
    t ≤ c * x + d :=
  he ▸ Nat.add_le_add (Nat.mul_le_mul_right x ha) hb

lemma tie_32 {x : ℕ} (h : 300 ≤ x) : 32 ≤ x := le_trans (by decide) h
lemma tie_300_add {a : ℕ} (h : 300 ≤ a) (b : ℕ) : 300 ≤ a + b :=
  le_trans h (Nat.le_add_right a b)
lemma tie_reg_lt {s a : ℕ} (hs : s < 300) (ha : 300 ≤ a) : s < a := lt_of_lt_of_le hs ha
lemma tie_reg_ne {s a : ℕ} (hs : s < 300) (ha : 300 ≤ a) : s ≠ a :=
  ne_of_lt (lt_of_lt_of_le hs ha)
lemma tie_ne_reg {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : x ≠ s :=
  ne_of_gt (lt_of_lt_of_le hs hx)
lemma tie_add_lt {a i k b : ℕ} (hi : i < k) (hb : a + k ≤ b) : a + i < b :=
  lt_of_lt_of_le (Nat.add_lt_add_left hi a) hb
lemma tie_add2_lt {a i j k b : ℕ} (h : i + j < k) (hb : a + k ≤ b) : a + i + j < b := by
  omega
lemma tie_str_lt {a s i m t b : ℕ} (hi : i < m) (ht : t < s) (hb : a + s * m ≤ b) :
    a + s * i + t < b := by
  have := tie_blk_le_l (k := s) hi; omega
lemma tie_str_le {a s i m b : ℕ} (hi : i < m) (hb : a + s * m ≤ b) :
    a + s * i + s ≤ b := by
  have := tie_blk_le_l (k := s) hi; omega
lemma tie_out_sub {a la b lb x : ℕ} (h1 : a ≤ b) (h2 : b + lb ≤ a + la)
    (h : tieDisjOut a la x) : tieDisjOut b lb x :=
  h.imp (fun hx => lt_of_lt_of_le hx h1) (fun hx => le_trans h2 hx)
lemma tie_out_ne {a la y x : ℕ} (h1 : a ≤ y) (h2 : y < a + la)
    (h : tieDisjOut a la x) : x ≠ y :=
  h.elim (fun hx => ne_of_lt (lt_of_lt_of_le hx h1)) (fun hx => ne_of_gt (lt_of_lt_of_le h2 hx))
lemma tie_out_l {a d x : ℕ} (h : tieDisjOut a (2 * d) x) : tieDisjOut a d x :=
  tie_out_sub le_rfl (by omega) h
lemma tie_out_r {a d x : ℕ} (h : tieDisjOut a (2 * d) x) : tieDisjOut (a + d) d x :=
  tie_out_sub (Nat.le_add_right a d) (by omega) h
lemma tie_out_1l {a d x : ℕ} (h : tieDisjOut a (1 + 2 * d) x) :
    tieDisjOut (a + 1) d x := tie_out_sub (Nat.le_add_right a 1) (by omega) h
lemma tie_out_1r {a d x : ℕ} (h : tieDisjOut a (1 + 2 * d) x) :
    tieDisjOut (a + 1 + d) d x := tie_out_sub (by omega) (by omega) h
lemma tie_out_10 {a d x : ℕ} (h : tieDisjOut a (1 + 2 * d) x) : x ≠ a :=
  tie_out_ne le_rfl (by omega) h
lemma tie_out_ops {o c1 c2 d x : ℕ} (hc : c1 + c2 ≤ 28)
    (h : tieDisjOut o (28 * d + 3) x) : tieDisjOut (o + c1 * d) (c2 * d) x :=
  tie_out_sub (Nat.le_add_right _ _) (by
    have := Nat.mul_le_mul_right d hc; rw [Nat.add_mul] at this; omega) h
lemma tie_slot_0 (m : ℕ) : 0 < 1 + 2 * m := by omega
lemma tie_slot_t {i m : ℕ} (h : i < m) : 1 + i < 1 + 2 * m := by omega
lemma tie_slot_f {i m : ℕ} (h : i < m) : 1 + m + i < 1 + 2 * m := by omega
lemma tie_slot_2 {i m : ℕ} (h : i < 2 * m) : 1 + i < 1 + 2 * m := by omega

structure TieLayout where
  hp0 : ℕ
  d : ℕ
  numPos : ℕ

def TieLayout.deg (ly : TieLayout) : ℕ := 1 + 2 * ly.d
def TieLayout.numA1 (ly : TieLayout) : ℕ := ly.numPos * ly.deg
def TieLayout.permP (ly : TieLayout) : ℕ := ly.hp0
def TieLayout.blkP (ly : TieLayout) : ℕ := ly.hp0 + ly.d
def TieLayout.oldP (ly : TieLayout) : ℕ := ly.blkP + ly.numPos * ly.d
def TieLayout.inLoP (ly : TieLayout) : ℕ := ly.oldP + ly.numPos
def TieLayout.outBufP (ly : TieLayout) : ℕ := ly.inLoP + ly.numPos
def TieLayout.inBufP (ly : TieLayout) : ℕ := ly.outBufP + ly.numA1
def TieLayout.outHdrP (ly : TieLayout) : ℕ := ly.inBufP + ly.numA1
def TieLayout.inHdrP (ly : TieLayout) : ℕ := ly.outHdrP + 2 * ly.numPos
def TieLayout.arcInP (ly : TieLayout) : ℕ := ly.inHdrP + 2 * ly.numPos
def TieLayout.hp1 (ly : TieLayout) : ℕ := ly.arcInP + 3 * ly.numA1

lemma tieLayout_hp1_eq (ly : TieLayout) :
    ly.hp1 = ly.hp0 + ly.d + ly.numPos * (11 + 11 * ly.d) := by
  dsimp only [TieLayout.hp1, TieLayout.arcInP, TieLayout.inHdrP, TieLayout.outHdrP,
    TieLayout.inBufP, TieLayout.outBufP, TieLayout.inLoP, TieLayout.oldP, TieLayout.blkP,
    TieLayout.numA1, TieLayout.deg]
  ring

lemma tieLayout_ord (ly : TieLayout) :
    ly.permP + ly.d = ly.blkP ∧
    ly.blkP + ly.numPos * ly.d = ly.oldP ∧
    ly.oldP + ly.numPos = ly.inLoP ∧
    ly.inLoP + ly.numPos = ly.outBufP ∧
    ly.outBufP + ly.numA1 = ly.inBufP ∧
    ly.inBufP + ly.numA1 = ly.outHdrP ∧
    ly.outHdrP + 2 * ly.numPos = ly.inHdrP ∧
    ly.inHdrP + 2 * ly.numPos = ly.arcInP ∧
    ly.arcInP + 3 * ly.numA1 = ly.hp1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def tieP0aClobs : List ℕ :=
  [dvS0Ptr, dvHeap, dvStageM, dvTmp1, dvStageN, dvRoundK, dvS0Flag, dvStepLibEq, dvTermRet, dvP2]

def tieP0bClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvCurOps2, dvS1Ptr, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvS5Ptr, dvWorkA, dvWorkB,
    dvWorkC, dvHeap]

structure TieP0Regs (ly : TieLayout) (L' eqPtr : ℕ) (wm : ℕ → ℕ) : Prop where
  perm : wm dvS0Ptr = ly.permP
  blk : wm dvS1Ptr = ly.blkP
  old : wm dvS2Ptr = ly.oldP
  inLo : wm dvS3Ptr = ly.inLoP
  outB : wm dvS4Ptr = ly.outBufP
  inB : wm dvS5Ptr = ly.inBufP
  outH : wm dvWorkA = ly.outHdrP
  inH : wm dvWorkB = ly.inHdrP
  arcI : wm dvWorkC = ly.arcInP
  hp : wm dvHeap = ly.hp1
  rLp : wm dvStageM = L'
  rMask : wm dvStageN = 2 ^ L' - 1
  rTwoD : wm dvRoundK = 2 * ly.d
  rDeg : wm dvS0Flag = ly.deg
  rFwd : wm dvStepLibEq = eqPtr + 8
  rInv : wm dvTermRet = eqPtr + 8 + ly.d
  rP2 : wm dvP2 = ly.numPos
  rNA : wm dvCurOps2 = ly.numA1

lemma tieP0Regs_frame {ly : TieLayout} {L' eqPtr : ℕ} {w0 w1 : ℕ → ℕ}
    {cl : List ℕ} (h : TieP0Regs ly L' eqPtr w0)
    (hdisj : ∀ s ∈ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvS5Ptr, dvWorkA, dvWorkB,
      dvWorkC, dvHeap, dvStageM, dvStageN, dvRoundK, dvS0Flag, dvStepLibEq, dvTermRet, dvP2,
      dvCurOps2], s ∉ cl)
    (hf : ∀ x, 32 ≤ x → x < 300 → x ∉ cl → w1 x = w0 x) :
    TieP0Regs ly L' eqPtr w1 := by
  have g : ∀ s, 32 ≤ s → s < 300 →
      s ∈ [dvS0Ptr, dvS1Ptr, dvS2Ptr, dvS3Ptr, dvS4Ptr, dvS5Ptr, dvWorkA, dvWorkB,
        dvWorkC, dvHeap, dvStageM, dvStageN, dvRoundK, dvS0Flag, dvStepLibEq, dvTermRet, dvP2,
        dvCurOps2] → w1 s = w0 s := fun s h1 h2 hm => hf s h1 h2 (hdisj s hm)
  exact ⟨(g _ (by decide) (by decide) (by decide)).trans h.perm,
    (g _ (by decide) (by decide) (by decide)).trans h.blk,
    (g _ (by decide) (by decide) (by decide)).trans h.old,
    (g _ (by decide) (by decide) (by decide)).trans h.inLo,
    (g _ (by decide) (by decide) (by decide)).trans h.outB,
    (g _ (by decide) (by decide) (by decide)).trans h.inB,
    (g _ (by decide) (by decide) (by decide)).trans h.outH,
    (g _ (by decide) (by decide) (by decide)).trans h.inH,
    (g _ (by decide) (by decide) (by decide)).trans h.arcI,
    (g _ (by decide) (by decide) (by decide)).trans h.hp,
    (g _ (by decide) (by decide) (by decide)).trans h.rLp,
    (g _ (by decide) (by decide) (by decide)).trans h.rMask,
    (g _ (by decide) (by decide) (by decide)).trans h.rTwoD,
    (g _ (by decide) (by decide) (by decide)).trans h.rDeg,
    (g _ (by decide) (by decide) (by decide)).trans h.rFwd,
    (g _ (by decide) (by decide) (by decide)).trans h.rInv,
    (g _ (by decide) (by decide) (by decide)).trans h.rP2,
    (g _ (by decide) (by decide) (by decide)).trans h.rNA⟩

private lemma tie_ws_perm {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n hp0 : ℕ) (h300 : 300 ≤ hp0) (hend : hp0 + 2 ^ n < 2 ^ w) (hHp : wm dvHeap = hp0) :
    tieRuns w R A u Dc (hWriteStaticList dvHeap (tieFinPermInvWords n)) (180 * 2 ^ n) wm
      (fun wm' => wm' dvHeap = hp0 + 2 ^ n ∧
        (∀ r : Fin (2 ^ n), wm' (hp0 + r.val) = ((tieFinPerm n).symm r).val) ∧
        ∀ x, 32 ≤ x → x ≠ dvHeap → (x < hp0 ∨ hp0 + 2 ^ n ≤ x) → wm' x = wm x) := by
  intro om rem hwm hrem
  have hlen := tieFinPermInvWords_length n
  obtain ⟨wm', rem', he, hr, hhp', hmem, hfr⟩ :=
    evalMemStmt_hWriteStaticList (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      dvHeap (by decide) (tieFinPermInvWords n) wm om hp0 rem hwm hHp (by omega)
      (by rwa [hlen]) (Or.inl (by dsimp [dvHeap]; omega))
      (fun v hv => lt_of_lt_of_le (tieFinPermInvWords_mem_lt n v hv) (by omega))
      (by rwa [hlen])
  have hw' := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm' om rem' he hwm).2
  rw [hlen] at hr hhp' hfr
  refine ⟨wm', rem', he, hr, hw', hhp', fun r => ?_, hfr⟩
  exact (hmem ⟨r.val, by rw [hlen]; exact r.isLt⟩).trans (tie_finPermInvWords_get n r)

lemma tie_run_p0a {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L hp0 eqPtr numPos : ℕ) (hL : L = n + L') (hLw : L < w)
    (h300 : 300 ≤ hp0) (hEnd : hp0 + 2 ^ n < 2 ^ w) (hDeg_w : 1 + 2 * 2 ^ n < 2 ^ w)
    (hEq_w : eqPtr + 8 + 2 ^ n < 2 ^ w)
    (hHp : wm dvHeap = hp0) (hCurL : wm dvCurL = L) (hCurD : wm dvCurD = 2 ^ n)
    (hCurNP : wm dvCurNumPos = numPos) (hEqP : wm dvEqTblPtr = eqPtr) :
    tieRuns w R A u Dc (tieHPhase0a n) (180 * 2 ^ n + 1000) wm
      (fun wm' => wm' dvS0Ptr = hp0 ∧ wm' dvHeap = hp0 + 2 ^ n ∧
        wm' dvStageM = L' ∧ wm' dvStageN = 2 ^ L' - 1 ∧
        wm' dvRoundK = 2 * 2 ^ n ∧ wm' dvS0Flag = 1 + 2 * 2 ^ n ∧
        wm' dvStepLibEq = eqPtr + 8 ∧ wm' dvTermRet = eqPtr + 8 + 2 ^ n ∧
        wm' dvP2 = numPos ∧
        (∀ r : Fin (2 ^ n), wm' (hp0 + r.val) = ((tieFinPerm n).symm r).val) ∧
        ∀ x, 32 ≤ x → x ∉ tieP0aClobs → (x < hp0 ∨ hp0 + 2 ^ n ≤ x) → wm' x = wm x) := by
  have hL_lt : L < 2 ^ w := lt_trans hLw Nat.lt_two_pow_self
  have h2Lp_w : 2 ^ L' < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2Lp_pos : 1 ≤ 2 ^ L' := Nat.two_pow_pos L'
  have h2d_eq : 2 ^ n * 2 ^ 1 = 2 * 2 ^ n := by rw [pow_one, Nat.mul_comm]
  have hcost : 50 + (180 * 2 ^ n + (120 + (120 + (120 + (120 +
      (120 + (120 + (120 + 50)))))))) ≤ 180 * 2 ^ n + 1000 :=
    tie_lin_le (a := 180) (b := 940) (by ring) le_rfl (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHPhase0a, mSeqList]
  refine tieRuns_bind hw (tie_a_v hw dvS0Ptr dvHeap (by decide) hHp) fun w1 ⟨v1, f1⟩ => ?_
  refine tieRuns_bind hw (tie_ws_perm hw n hp0 h300 hEnd (tie_fs f1 (by decide) hHp))
    fun w2 ⟨v2, hperm, f2⟩ => ?_
  have k2 : ∀ x, 32 ≤ x → x ∉ tieP0aClobs → (x < hp0 ∨ hp0 + 2 ^ n ≤ x) → w2 x = wm x :=
    fun x hx hn hr => (f2 x hx (tie_ne_nm (by decide) hn) hr).trans
      (f1 x hx (tie_ne_nm (by decide) hn))
  have r2 : ∀ s v, 32 ≤ s → s < 300 → s ∉ tieP0aClobs → wm s = v → w2 s = v :=
    fun s _ h1 h2 hn hv => (k2 s h1 hn (Or.inl (by omega))).trans hv
  have h2_s0 : w2 dvS0Ptr = hp0 :=
    (f2 _ (by decide) (by decide) (Or.inl (by dsimp [dvS0Ptr]; omega))).trans v1
  let cl := [dvStageM, dvTmp1, dvStageN, dvRoundK, dvS0Flag, dvStepLibEq, dvTermRet, dvP2]
  refine tieRuns_bind hw (tie_a_sub_c hw dvStageM dvCurL n (by decide)
    (r2 _ _ (by decide) (by decide) (by decide) hCurL) (by omega) hL_lt) fun w3 ⟨v3, f3⟩ => ?_
  have v3' : w3 dvStageM = L' := by omega
  have k3 : tieKeep cl w2 w3 := tieKeep_step (tieKeep_refl cl w2) (by decide) f3
  refine tieRuns_bind hw (tie_a_shl1_v hw dvTmp1 dvStageM (by decide) v3' (by omega))
    fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_sub_c hw dvStageN dvTmp1 1 (by decide) v4 h2Lp_pos h2Lp_w)
    fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_shl_c hw dvRoundK dvCurD 1 (by decide)
    (tieKeep_reg k5 (by decide) (r2 _ _ (by decide) (by decide) (by decide) hCurD))
    (by omega) (by rw [h2d_eq]; omega)) fun w6 ⟨v6, f6⟩ => ?_
  have v6' : w6 dvRoundK = 2 * 2 ^ n := v6.trans h2d_eq
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_add_c hw dvS0Flag dvRoundK 1 (by decide) v6' (by omega))
    fun w7 ⟨v7, f7⟩ => ?_
  have k7 := tieKeep_step k6 (by decide) f7
  refine tieRuns_bind hw (tie_a_add_c hw dvStepLibEq dvEqTblPtr 8 (by decide)
    (tieKeep_reg k7 (by decide) (r2 _ _ (by decide) (by decide) (by decide) hEqP)) (by omega))
    fun w8 ⟨v8, f8⟩ => ?_
  have k8 := tieKeep_step k7 (by decide) f8
  refine tieRuns_bind hw (tie_a_add_v hw dvTermRet dvStepLibEq dvCurD (by decide) (by decide)
    v8 (tieKeep_reg k8 (by decide) (r2 _ _ (by decide) (by decide) (by decide) hCurD)) hEq_w)
    fun w9 ⟨v9, f9⟩ => ?_
  have k9 := tieKeep_step k8 (by decide) f9
  refine tieRuns_post (tie_a_v hw dvP2 dvCurNumPos (by decide)
    (tieKeep_reg k9 (by decide) (r2 _ _ (by decide) (by decide) (by decide) hCurNP)))
    fun w10 ⟨v10, f10⟩ => ?_
  have k10 := tieKeep_step k9 (by decide) f10
  have hcl300 : ∀ y ∈ cl, y < 300 := by decide
  refine ⟨tieKeep_reg k10 (by decide) h2_s0, tieKeep_reg k10 (by decide) v2,
    tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide) (tie_fs f7 (by decide)
      (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide) v3')))))),
    tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide) (tie_fs f7 (by decide)
      (tie_fs f6 (by decide) v5)))),
    tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide)
      (tie_fs f7 (by decide) v6'))),
    tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide) (by omega))),
    tie_fs f10 (by decide) (tie_fs f9 (by decide) v8),
    tie_fs f10 (by decide) v9, v10,
    fun r => tieKeep_mem k10 hcl300 (by omega) (hperm r),
    fun x hx hn hr => (k10 x hx (tie_nmsub (by decide) hn)).trans (k2 x hx hn hr)⟩

lemma tie_run_p0b {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n : ℕ) (ly : TieLayout) (hd : ly.d = 2 ^ n) (hnw : n < w) (hHp1_w : ly.hp1 < 2 ^ w)
    (hCurNP : wm dvCurNumPos = ly.numPos) (hHp : wm dvHeap = ly.blkP) :
    tieRuns w R A u Dc (tieHPhase0b n) (200 * w + 1700) wm
      (fun wm' => wm' dvCurOps2 = ly.numA1 ∧ wm' dvS1Ptr = ly.blkP ∧
        wm' dvS2Ptr = ly.oldP ∧ wm' dvS3Ptr = ly.inLoP ∧ wm' dvS4Ptr = ly.outBufP ∧
        wm' dvS5Ptr = ly.inBufP ∧ wm' dvWorkA = ly.outHdrP ∧ wm' dvWorkB = ly.inHdrP ∧
        wm' dvWorkC = ly.arcInP ∧ wm' dvHeap = ly.hp1 ∧
        tieKeep tieP0bClobs wm wm') := by
  obtain ⟨_, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hna : ly.numPos + ly.numPos * ly.d * 2 = ly.numA1 := by
    dsimp only [TieLayout.numA1, TieLayout.deg]; ring
  have hnd : ly.numPos * 2 ^ n = ly.numPos * ly.d := by rw [hd]
  have hnd2 : ly.numPos * ly.d * 2 ^ 1 = ly.numPos * ly.d * 2 := by rw [pow_one]
  have hle_ai : ly.arcInP ≤ ly.hp1 := o8 ▸ Nat.le_add_right _ _
  have hle_ih : ly.inHdrP ≤ ly.hp1 := le_trans (o7 ▸ Nat.le_add_right _ _) hle_ai
  have hle_oh : ly.outHdrP ≤ ly.hp1 := le_trans (o6 ▸ Nat.le_add_right _ _) hle_ih
  have hle_ib : ly.inBufP ≤ ly.hp1 := le_trans (o5 ▸ Nat.le_add_right _ _) hle_oh
  have hle_ob : ly.outBufP ≤ ly.hp1 := le_trans (o4 ▸ Nat.le_add_right _ _) hle_ib
  have hle_il : ly.inLoP ≤ ly.hp1 := le_trans (o3 ▸ Nat.le_add_right _ _) hle_ob
  have hle_ol : ly.oldP ≤ ly.hp1 := le_trans (o2 ▸ Nat.le_add_right _ _) hle_il
  have hna_le : ly.numA1 ≤ ly.hp1 := le_trans (o4 ▸ Nat.le_add_left _ _) hle_ib
  have hnd2_le : ly.numPos * ly.d * 2 ≤ ly.numA1 := hna ▸ Nat.le_add_left _ _
  have hnd_le : ly.numPos * ly.d ≤ ly.numPos * ly.d * 2 :=
    Nat.le_mul_of_pos_right _ (by decide)
  have hcost : 120 + (120 + (120 + (50 + (120 + (120 + (120 + (120 +
      (120 + ((66 * w + 210) + ((66 * w + 210) + (66 * w + 210))))))))))) ≤ 200 * w + 1700 :=
    tie_lin_le (a := 198) (b := 1640) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHPhase0b, mSeqList]
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp1 dvCurNumPos n (by decide) hCurNP hnw
    (hnd.symm ▸ lt_of_le_of_lt (le_trans hnd_le (le_trans hnd2_le hna_le)) hHp1_w))
    fun w1 ⟨v1, f1⟩ => ?_
  have v1' : w1 dvTmp1 = ly.numPos * ly.d := v1.trans hnd
  have k1 := tieKeep_step (tieKeep_refl tieP0bClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp2 dvTmp1 1 (by decide) v1'
    (lt_of_lt_of_le (by decide) hw)
    (hnd2.symm ▸ lt_of_le_of_lt (le_trans hnd2_le hna_le) hHp1_w)) fun w2 ⟨v2, f2⟩ => ?_
  have v2' : w2 dvTmp2 = ly.numPos * ly.d * 2 := v2.trans hnd2
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_v hw dvCurOps2 dvCurNumPos dvTmp2 (by decide) (by decide)
    (tieKeep_reg k2 (by decide) hCurNP) v2'
    (hna.symm ▸ lt_of_le_of_lt hna_le hHp1_w)) fun w3 ⟨v3, f3⟩ => ?_
  have v3' : w3 dvCurOps2 = ly.numA1 := v3.trans hna
  have k3 := tieKeep_step k2 (by decide) f3
  have h3_hp : w3 dvHeap = ly.blkP :=
    tie_fs f3 (by decide) (tie_fs f2 (by decide) (tie_fs f1 (by decide) hHp))
  have h3_t1 : w3 dvTmp1 = ly.numPos * ly.d := tie_fs f3 (by decide) (tie_fs f2 (by decide) v1')
  refine tieRuns_bind hw (tie_a_v hw dvS1Ptr dvHeap (by decide) h3_hp) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_add_v hw dvS2Ptr dvS1Ptr dvTmp1 (by decide) (by decide)
    v4 (tie_fs f4 (by decide) h3_t1)
    (o1.symm ▸ lt_of_le_of_lt hle_ol hHp1_w)) fun w5 ⟨v5, f5⟩ => ?_
  have v5' : w5 dvS2Ptr = ly.oldP := v5.trans o1
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_add_v hw dvS3Ptr dvS2Ptr dvCurNumPos (by decide) (by decide)
    v5' (tieKeep_reg k5 (by decide) hCurNP)
    (o2.symm ▸ lt_of_le_of_lt hle_il hHp1_w)) fun w6 ⟨v6, f6⟩ => ?_
  have v6' : w6 dvS3Ptr = ly.inLoP := v6.trans o2
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_add_v hw dvS4Ptr dvS3Ptr dvCurNumPos (by decide) (by decide)
    v6' (tieKeep_reg k6 (by decide) hCurNP)
    (o3.symm ▸ lt_of_le_of_lt hle_ob hHp1_w)) fun w7 ⟨v7, f7⟩ => ?_
  have v7' : w7 dvS4Ptr = ly.outBufP := v7.trans o3
  have k7 := tieKeep_step k6 (by decide) f7
  have h7_na : w7 dvCurOps2 = ly.numA1 :=
    tie_fs f7 (by decide) (tie_fs f6 (by decide)
      (tie_fs f5 (by decide) (tie_fs f4 (by decide) v3')))
  refine tieRuns_bind hw (tie_a_add_v hw dvS5Ptr dvS4Ptr dvCurOps2 (by decide) (by decide)
    v7' h7_na (o4.symm ▸ lt_of_le_of_lt hle_ib hHp1_w)) fun w8 ⟨v8, f8⟩ => ?_
  have v8' : w8 dvS5Ptr = ly.inBufP := v8.trans o4
  have k8 := tieKeep_step k7 (by decide) f8
  have h8_na := tie_fs f8 (by decide) h7_na
  refine tieRuns_bind hw (tie_a_add_v hw dvWorkA dvS5Ptr dvCurOps2 (by decide) (by decide)
    v8' h8_na (o5.symm ▸ lt_of_le_of_lt hle_oh hHp1_w)) fun w9 ⟨v9, f9⟩ => ?_
  have v9' : w9 dvWorkA = ly.outHdrP := v9.trans o5
  have k9 := tieKeep_step k8 (by decide) f9
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvWorkB dvWorkA dvCurNumPos 2 (by decide) (by decide)
    (by decide) v9' (tieKeep_reg k9 (by decide) hCurNP)
    (o6.symm ▸ lt_of_le_of_lt hle_ih hHp1_w)) fun w10 ⟨v10, f10⟩ => ?_
  have v10' : w10 dvWorkB = ly.inHdrP := v10.trans o6
  have k10 := tieKeep_step k9 (by decide) f10
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvWorkC dvWorkB dvCurNumPos 2 (by decide) (by decide)
    (by decide) v10' (tieKeep_reg k10 (by decide) hCurNP)
    (o7.symm ▸ lt_of_le_of_lt hle_ai hHp1_w)) fun w11 ⟨v11, f11⟩ => ?_
  have v11' : w11 dvWorkC = ly.arcInP := v11.trans o7
  have k11 := tieKeep_step k10 (by decide) f11
  have h11_na := tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide) h8_na))
  refine tieRuns_post (tie_a_add_mul_c hw dvHeap dvWorkC dvCurOps2 3 (by decide) (by decide)
    (by decide) v11' h11_na (o8.symm ▸ hHp1_w)) fun w12 ⟨v12, f12⟩ => ?_
  have k12 := tieKeep_step k11 (by decide) f12
  refine ⟨tie_fs f12 (by decide) h11_na,
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide)
      (tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide)
        (tie_fs f5 (by decide) v4))))))),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide)
      (tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide) v5')))))),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide)
      (tie_fs f8 (by decide) (tie_fs f7 (by decide) v6'))))),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide)
      (tie_fs f8 (by decide) v7')))),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide)
      (tie_fs f9 (by decide) v8'))),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) (tie_fs f10 (by decide) v9')),
    tie_fs f12 (by decide) (tie_fs f11 (by decide) v10'),
    tie_fs f12 (by decide) v11', v12.trans o8, k12⟩

def tieDecAClobs : List ℕ :=
  [dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvWorkD, dvWorkE]

def tieDecBClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvWorkF, dvWorkG, dvWorkH, dvScore0, dvScore1]

lemma tie_run_decA {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx ig site v ix graphP : ℕ)
    (hL : L = n + L') (hLw : L < w) (hix : ix < nX) (hv : v < 2 ^ n) (hig : ig < 2 ^ L')
    (hsite : site = ix * 2 ^ n + v)
    (hp_mod : pIdx % 2 ^ L' = ig) (hp_div : pIdx / 2 ^ L' = site)
    (hs_mod : site % 2 ^ n = v) (hs_div : site / 2 ^ n = ix)
    (hp_w : pIdx < 2 ^ w) (hnp_w : nX * 2 ^ L < 2 ^ w)
    (hg_w : graphP + 6 * (nX * 2 ^ n) < 2 ^ w)
    (rV : wm dvV = pIdx) (rLp : wm dvStageM = L') (rMk : wm dvStageN = 2 ^ L' - 1)
    (rG : wm dvCurGraph = graphP) (rL : wm dvCurL = L) :
    tieRuns w R A u Dc (tieHDecodeA n) (70 * w + 1000) wm
      (fun wm' => wm' dvAux0 = ig ∧ wm' dvAux1 = site ∧ wm' dvAux2 = v ∧
        wm' dvAux3 = ix ∧ wm' dvAux4 = graphP + 6 * site ∧
        wm' dvWorkD = ig * 2 ^ n ∧ wm' dvWorkE = ix * 2 ^ L ∧
        tieKeep tieDecAClobs wm wm') := by
  have h2n_w : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2L_w : 2 ^ L < 2 ^ w := Nat.pow_lt_pow_right (by decide) hLw
  have hsite_lt : site < nX * 2 ^ n := hsite ▸ tie_mul_add_lt hix hv
  have hsite_w : site < 2 ^ w := by omega
  have hgSh_w : ig * 2 ^ n < 2 ^ w := by
    have : ig * 2 ^ n < 2 ^ L' * 2 ^ n := Nat.mul_lt_mul_of_pos_right hig (Nat.two_pow_pos n)
    rw [Nat.mul_comm (2 ^ L'), ← pow_add, ← hL] at this; omega
  have hxL_w : ix * 2 ^ L < 2 ^ w :=
    lt_trans (Nat.mul_lt_mul_of_pos_right hix (Nat.two_pow_pos L)) hnp_w
  have hcost : 120 + (120 + (120 + (120 + ((66 * w + 210) +
      (120 + 120))))) ≤ 70 * w + 1000 :=
    tie_lin_le (a := 66) (b := 930) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHDecodeA, mSeqList]
  refine tieRuns_bind hw (tie_a_and_mask hw dvAux0 dvV dvStageN L' (by decide) (by decide)
    rV rMk) fun w1 ⟨v1, f1⟩ => ?_
  have v1' : w1 dvAux0 = ig := v1.trans hp_mod
  have k1 := tieKeep_step (tieKeep_refl tieDecAClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_shr_v hw dvAux1 dvV dvStageM (by decide) (by decide)
    (tieKeep_reg k1 (by decide) rV) (tieKeep_reg k1 (by decide) rLp) (by omega) hp_w)
    fun w2 ⟨v2, f2⟩ => ?_
  have v2' : w2 dvAux1 = site := v2.trans hp_div
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_and_c hw dvAux2 dvAux1 n (by decide) v2' (by omega))
    fun w3 ⟨v3, f3⟩ => ?_
  have v3' : w3 dvAux2 = v := v3.trans hs_mod
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_shr_c hw dvAux3 dvAux1 n (by decide)
    (tie_fs f3 (by decide) v2') (by omega) hsite_w) fun w4 ⟨v4, f4⟩ => ?_
  have v4' : w4 dvAux3 = ix := v4.trans hs_div
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvAux4 dvCurGraph dvAux1 6 (by decide) (by decide)
    (by decide) (tieKeep_reg k4 (by decide) rG)
    (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2')) (by omega)) fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_shl_c hw dvWorkD dvAux0 n (by decide)
    (tie_fs f5 (by decide) (tie_fs f4 (by decide) (tie_fs f3 (by decide)
      (tie_fs f2 (by decide) v1')))) (by omega) hgSh_w) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_post (tie_a_shl_v hw dvWorkE dvAux3 dvCurL (by decide) (by decide)
    (tie_fs f6 (by decide) (tie_fs f5 (by decide) v4'))
    (tieKeep_reg k6 (by decide) rL) hLw hxL_w) fun w7 ⟨v7, f7⟩ => ?_
  have k7 := tieKeep_step k6 (by decide) f7
  exact ⟨tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide) (tie_fs f4 (by decide)
      (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1'))))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
      (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2')))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
      (tie_fs f4 (by decide) v3'))),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide) v4')),
    tie_fs f7 (by decide) (tie_fs f6 (by decide) v5),
    tie_fs f7 (by decide) v6, v7, k7⟩

lemma tie_run_decB {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX ig v ix uV idxInvP numPos : ℕ)
    (hL : L = n + L') (hLw : L < w) (hnp : numPos = nX * 2 ^ L)
    (hix : ix < nX) (hv : v < 2 ^ n) (hig : ig < 2 ^ L') (huV : uV < 2 ^ n)
    (hinv300 : 300 ≤ idxInvP) (hinv_w : idxInvP + 2 ^ n < 2 ^ w)
    (hA_w : numPos * (1 + 2 * 2 ^ n) < 2 ^ w)
    (hmU : wm (idxInvP + v) = uV)
    (rInv : wm dvTermRet = idxInvP) (rV2 : wm dvAux2 = v) (rIg : wm dvAux0 = ig)
    (rIx : wm dvAux3 = ix) (rGSh : wm dvWorkD = ig * 2 ^ n) (rXL : wm dvWorkE = ix * 2 ^ L)
    (rLp : wm dvStageM = L') (rNP : wm dvCurNumPos = numPos) (rD : wm dvCurD = 2 ^ n) :
    let d := 2 ^ n
    let grp := ix * 2 ^ L' + ig
    tieRuns w R A u Dc (tieHDecodeB n) 1400 wm
      (fun wm' => wm' dvWorkF = ig * d + uV ∧
        wm' dvWorkG = ix * 2 ^ L + (ig * d + uV) ∧
        wm' dvWorkH = grp ∧
        wm' dvScore0 = numPos + grp * 2 * (d * d) ∧
        wm' dvScore1 = numPos + (grp * 2 + 1) * (d * d) ∧
        tieKeep tieDecBClobs wm wm') := by
  intro d grp
  have hd_pos : 0 < d := Nat.two_pow_pos n
  have h2L_eq : d * 2 ^ L' = 2 ^ L := by dsimp only [d]; rw [hL, pow_add]
  have hoL_lt : ig * d + uV < 2 ^ L := by
    have := tie_mul_add_lt hig huV
    rwa [show 2 ^ L' * 2 ^ n = 2 ^ L by rw [Nat.mul_comm, ← pow_add, ← hL]] at this
  have hoP_lt : ix * 2 ^ L + (ig * d + uV) < numPos := hnp ▸ tie_mul_add_lt hix hoL_lt
  have hgrp_lt : grp < nX * 2 ^ L' := tie_mul_add_lt hix hig
  have htot : numPos + nX * 2 ^ L' * 2 * (d * d) = numPos * (1 + 2 * d) := by
    have h1 : nX * d * 2 ^ L' = numPos := by rw [Nat.mul_assoc, h2L_eq, hnp]
    have h2 := tie_numA1_eq nX d L'
    rwa [h1] at h2
  have hg2_le : (grp * 2 + 2) * (d * d) ≤ nX * 2 ^ L' * 2 * (d * d) :=
    Nat.mul_le_mul_right (d * d) (by omega)
  have hdd_le : d * d ≤ (grp * 2 + 2) * (d * d) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hg2_d : grp * 2 * d ≤ grp * 2 * (d * d) := by
    rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hd_pos
  have hg2_1 : grp * 2 ≤ grp * 2 * d := Nat.le_mul_of_pos_right _ hd_pos
  have hgrp_exp : (grp * 2 + 2) * (d * d) = grp * 2 * (d * d) + d * d + d * d := by ring
  have hbaseT_eq : numPos + grp * 2 * (d * d) + d * d = numPos + (grp * 2 + 1) * (d * d) := by
    ring
  change numPos * (1 + 2 * d) < 2 ^ w at hA_w
  change wm dvWorkD = ig * d at rGSh
  have hnp_le : numPos ≤ numPos * (1 + 2 * d) := Nat.le_mul_of_pos_right _ (by omega)
  refine tieRuns_le ?_ (by decide : 150 + (120 + (120 + (120 + (120 + (120 + (120 + (120 +
    (120 + (120 + 120))))))))) ≤ 1400)
  dsimp only [tieHDecodeB, mSeqList]
  refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp1 dvTermRet dvAux2 (by decide) (by decide)
    rInv rV2 (by omega) (by omega) hmU) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieDecBClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_v hw dvWorkF dvWorkD dvTmp1 (by decide) (by decide)
    (tieKeep_reg k1 (by decide) rGSh) v1 (by omega)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_v hw dvWorkG dvWorkE dvWorkF (by decide) (by decide)
    (tieKeep_reg k2 (by decide) rXL) v2 (by omega)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_shl_v hw dvTmp1 dvAux3 dvStageM (by decide) (by decide)
    (tieKeep_reg k3 (by decide) rIx) (tieKeep_reg k3 (by decide) rLp) (by omega) (by omega))
    fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_a_add_v hw dvWorkH dvTmp1 dvAux0 (by decide) (by decide)
    v4 (tieKeep_reg k4 (by decide) rIg) (by omega)) fun w5 ⟨v5, f5⟩ => ?_
  have k5 := tieKeep_step k4 (by decide) f5
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp1 dvWorkH 1 (by decide) v5 (by omega)
    (by rw [pow_one]; omega)) fun w6 ⟨v6, f6⟩ => ?_
  have v6' : w6 dvTmp1 = grp * 2 := by simpa [pow_one] using v6
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp2 dvTmp1 n (by decide) v6' (by omega)
    (by change grp * 2 * d < 2 ^ w; omega)) fun w7 ⟨v7, f7⟩ => ?_
  have k7 := tieKeep_step k6 (by decide) f7
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp2 dvTmp2 n (by decide) v7 (by omega)
    (by change grp * 2 * d * d < 2 ^ w; rw [Nat.mul_assoc]; omega)) fun w8 ⟨v8, f8⟩ => ?_
  have v8' : w8 dvTmp2 = grp * 2 * (d * d) := by
    change w8 dvTmp2 = grp * 2 * d * d at v8; rwa [Nat.mul_assoc] at v8
  have k8 := tieKeep_step k7 (by decide) f8
  refine tieRuns_bind hw (tie_a_add_v hw dvScore0 dvCurNumPos dvTmp2 (by decide) (by decide)
    (tieKeep_reg k8 (by decide) rNP) v8' (by omega)) fun w9 ⟨v9, f9⟩ => ?_
  have k9 := tieKeep_step k8 (by decide) f9
  refine tieRuns_bind hw (tie_a_shl_c hw dvTmp1 dvCurD n (by decide)
    (tieKeep_reg k9 (by decide) rD) (by omega) (by change d * d < 2 ^ w; omega))
    fun w10 ⟨v10, f10⟩ => ?_
  have k10 := tieKeep_step k9 (by decide) f10
  refine tieRuns_post (tie_a_add_v hw dvScore1 dvScore0 dvTmp1 (by decide) (by decide)
    (tie_fs f10 (by decide) v9) v10
    (by change numPos + grp * 2 * (d * d) + d * d < 2 ^ w; omega)) fun w11 ⟨v11, f11⟩ => ?_
  have k11 := tieKeep_step k10 (by decide) f11
  refine ⟨tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide)
      (tie_fs f8 (by decide) (tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
        (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2)))))))),
    tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide)
      (tie_fs f7 (by decide) (tie_fs f6 (by decide) (tie_fs f5 (by decide)
        (tie_fs f4 (by decide) v3))))))),
    tie_fs f11 (by decide) (tie_fs f10 (by decide) (tie_fs f9 (by decide) (tie_fs f8 (by decide)
      (tie_fs f7 (by decide) (tie_fs f6 (by decide) v5))))),
    tie_fs f11 (by decide) (tie_fs f10 (by decide) v9),
    v11.trans hbaseT_eq, k11⟩

def tieShiftClobs : List ℕ := [dvTmp4, dvTmp5, dvTmp6, dvTmp7]

lemma tie_run_shiftPos {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX x s disp ig : ℕ) (hL : L = n + L') (hLw : L < w)
    (hx : x < nX) (hs : s < 2 ^ n) (hdisp : disp < 2 ^ L) (hig : ig < 2 ^ L')
    (hnp_w : nX * 2 ^ L < 2 ^ w)
    (r1 : wm dvTmp1 = x) (r2 : wm dvTmp2 = s) (r3 : wm dvTmp3 = disp)
    (rIg : wm dvAux0 = ig) (rLp : wm dvStageM = L') :
    tieRuns w R A u Dc (tieHShiftPos n) 600 wm
      (fun wm' => wm' dvTmp7 = (x * 2 ^ n + s) * 2 ^ L' + (ig ^^^ (disp / 2 ^ n)) ∧
        tieKeep tieShiftClobs wm wm') := by
  have h2L_w : 2 ^ L < 2 ^ w := Nat.pow_lt_pow_right (by decide) hLw
  have hsite : x * 2 ^ n + s < nX * 2 ^ n := tie_mul_add_lt hx hs
  have hsite_w : s + x * 2 ^ n < 2 ^ w := by
    have hle : nX * 2 ^ n ≤ nX * 2 ^ L :=
      Nat.mul_le_mul_left nX (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hdhi : disp / 2 ^ n < 2 ^ L' := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), Nat.mul_comm, ← pow_add, ← hL]; exact hdisp
  have hxor : ig ^^^ (disp / 2 ^ n) < 2 ^ L' := Nat.xor_lt_two_pow hig hdhi
  have hres_lt : (x * 2 ^ n + s) * 2 ^ L' + (ig ^^^ (disp / 2 ^ n)) < nX * 2 ^ L := by
    have := tie_mul_add_lt hsite hxor
    rwa [Nat.mul_assoc, ← pow_add, ← hL] at this
  refine tieRuns_le ?_ (by omega : 180 + (120 + (120 + 180)) ≤ 600)
  dsimp only [tieHShiftPos, mSeqList]
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp4 dvTmp2 dvTmp1 n (by decide) (by decide)
    r2 r1 (by omega) hsite_w) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieShiftClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_shr_c hw dvTmp5 dvTmp3 n (by decide)
    (tieKeep_reg k1 (by decide) r3) (by omega) (by omega)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_xor_v hw dvTmp6 dvAux0 dvTmp5 (by decide) (by decide)
    (tieKeep_reg k2 (by decide) rIg) v2) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_post (tie_a_add_shl_v hw dvTmp7 dvTmp6 dvTmp4 dvStageM
    (by decide) (by decide) (by decide) v3
    (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1))
    (tieKeep_reg k3 (by decide) rLp) (by omega)
    (by rw [Nat.add_comm s (x * 2 ^ n), Nat.add_comm (ig ^^^ _)]; omega)) fun w4 ⟨v4, f4⟩ => ?_
  refine ⟨?_, tieKeep_step k3 (by decide) f4⟩
  rw [v4, Nat.add_comm s (x * 2 ^ n), Nat.add_comm (ig ^^^ _)]

def tieExtMetaClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]

lemma tie_run_extMeta {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx oldPosV gRow dstX dstS outDisp ig acc oldP arcInP : ℕ)
    (hL : L = n + L') (hLw : L < w)
    (hdX : dstX < nX) (hdS : dstS < 2 ^ n) (hdD : outDisp < 2 ^ L) (hig : ig < 2 ^ L')
    (hnp_w : nX * 2 ^ L < 2 ^ w)
    (hg300 : 300 ≤ gRow) (hg_lt : gRow + 3 ≤ oldP)
    (ho300 : 300 ≤ oldP) (ho_lt : oldP + pIdx < arcInP)
    (ha_w : arcInP + 3 * pIdx + 2 < 2 ^ w)
    (hm0 : wm gRow = dstX) (hm1 : wm (gRow + 1) = dstS) (hm2 : wm (gRow + 2) = outDisp)
    (rOld : wm dvS2Ptr = oldP) (rV : wm dvV = pIdx) (rOP : wm dvWorkG = oldPosV)
    (rGR : wm dvAux4 = gRow) (rIg : wm dvAux0 = ig) (rLp : wm dvStageM = L')
    (rAI : wm dvWorkC = arcInP) (rAcc : wm dvAcc1 = acc) :
    let dstIdx := (dstX * 2 ^ n + dstS) * 2 ^ L' + (ig ^^^ (outDisp / 2 ^ n))
    tieRuns w R A u Dc (tieHExtMeta n) (70 * w + 1700) wm
      (fun wm' => wm' (oldP + pIdx) = oldPosV ∧
        wm' (arcInP + 3 * pIdx) = pIdx ∧
        wm' (arcInP + 3 * pIdx + 1) = dstIdx ∧
        wm' (arcInP + 3 * pIdx + 2) = acc ∧
        ∀ x, 32 ≤ x → x ∉ tieExtMetaClobs → x ≠ oldP + pIdx →
          tieDisjOut (arcInP + 3 * pIdx) 3 x → wm' x = wm x) := by
  intro dstIdx
  have hcl300 : ∀ y ∈ tieExtMetaClobs, y < 300 := by decide
  have hcost : 150 + (80 + (150 + (150 + (600 + ((66 * w + 210) + 360))))) ≤ 70 * w + 1700 :=
    tie_lin_le (a := 66) (b := 1700) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHExtMeta, mSeqList]
  refine tieRuns_bind hw (tie_s_vv hw dvS2Ptr dvV dvWorkG (by decide) (by decide) (by decide)
    rOld rV rOP (by omega)) fun w1 ⟨s1, f1⟩ => ?_
  have h1_gr := tie_fh f1 (by decide) (by omega) rGR
  have h1_m0 : w1 gRow = dstX := (f1 _ (by omega) (by omega)).trans hm0
  have h1_m1 : w1 (gRow + 1) = dstS := (f1 _ (by omega) (by omega)).trans hm1
  have h1_m2 : w1 (gRow + 2) = outDisp := (f1 _ (by omega) (by omega)).trans hm2
  refine tieRuns_bind hw (tie_a_ld_v hw dvTmp1 dvAux4 (by decide) h1_gr (by omega) h1_m0)
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step (tieKeep_refl tieExtMetaClobs w1) (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp2 dvAux4 1 (by decide)
    (tieKeep_reg k2 (by decide) h1_gr) (by omega) (by omega)
    (tieKeep_mem k2 hcl300 (by omega) h1_m1)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp3 dvAux4 2 (by decide)
    (tieKeep_reg k3 (by decide) h1_gr) (by omega) (by omega)
    (tieKeep_mem k3 hcl300 (by omega) h1_m2)) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_run_shiftPos hw n L' L nX dstX dstS outDisp ig hL hLw
    hdX hdS hdD hig hnp_w
    (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2))
    (tie_fs f4 (by decide) v3) v4
    (tieKeep_reg k4 (by decide) (tie_fh f1 (by decide) (by omega) rIg))
    (tieKeep_reg k4 (by decide) (tie_fh f1 (by decide) (by omega) rLp))) fun w5 ⟨v5, k5s⟩ => ?_
  have k5 : tieKeep tieExtMetaClobs w1 w5 := fun x hx hn =>
    (k5s x hx (tie_nmsub (by decide) hn)).trans (k4 x hx hn)
  have h5_v := tieKeep_reg k5 (by decide) (tie_fh f1 (by decide) (by omega) rV)
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp8 dvWorkC dvV 3 (by decide) (by decide)
    (by decide) (tieKeep_reg k5 (by decide) (tie_fh f1 (by decide) (by omega) rAI))
    h5_v (by omega)) fun w6 ⟨v6, f6⟩ => ?_
  have k6 := tieKeep_step k5 (by decide) f6
  refine tieRuns_post (tie_s3 hw dvTmp8 dvV dvTmp7 dvAcc1
    (by decide) (by decide) (by decide) (by decide) v6
    (tie_fs f6 (by decide) h5_v) (tie_fs f6 (by decide) v5)
    (tieKeep_reg k6 (by decide) (tie_fh f1 (by decide) (by omega) rAcc))
    (by omega) ha_w) fun w7 ⟨a0, a1, a2, f7⟩ => ?_
  refine ⟨(f7 _ (by omega) (Or.inl (by omega))).trans (tieKeep_mem k6 hcl300 (by omega) s1),
    a0, a1, a2, fun x hx hn hno hna => (f7 x hx hna).trans ((k6 x hx hn).trans (f1 x hx hno))⟩

def tieExtHdrAClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7]

lemma tie_run_extHdrA {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx gRow inX inH inDisp ig inLoP : ℕ)
    (hL : L = n + L') (hLw : L < w)
    (hiX : inX < nX) (hiH : inH < 2 ^ n) (hiD : inDisp < 2 ^ L) (hig : ig < 2 ^ L')
    (hnp_w : nX * 2 ^ L < 2 ^ w)
    (hg300 : 300 ≤ gRow) (hg_w : gRow + 5 < 2 ^ w)
    (hi300 : 300 ≤ inLoP) (hi_w : inLoP + pIdx < 2 ^ w)
    (hm3 : wm (gRow + 3) = inX) (hm4 : wm (gRow + 4) = inH) (hm5 : wm (gRow + 5) = inDisp)
    (rGR : wm dvAux4 = gRow) (rIL : wm dvS3Ptr = inLoP) (rV : wm dvV = pIdx)
    (rIg : wm dvAux0 = ig) (rLp : wm dvStageM = L') :
    tieRuns w R A u Dc (tieHExtHdrA n) 1400 wm
      (fun wm' => wm' (inLoP + pIdx) = inDisp % 2 ^ n ∧
        wm' dvTmp7 = (inX * 2 ^ n + inH) * 2 ^ L' + (ig ^^^ (inDisp / 2 ^ n)) ∧
        ∀ x, 32 ≤ x → x ∉ tieExtHdrAClobs → x ≠ inLoP + pIdx → wm' x = wm x) := by
  have h2n_w : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcl300 : ∀ y ∈ tieExtHdrAClobs, y < 300 := by decide
  refine tieRuns_le ?_ (by omega : 150 + (150 + (150 + (120 + (150 + 600)))) ≤ 1400)
  dsimp only [tieHExtHdrA, mSeqList]
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp1 dvAux4 3 (by decide) rGR (by omega) (by omega) hm3)
    fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieExtHdrAClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp2 dvAux4 4 (by decide)
    (tieKeep_reg k1 (by decide) rGR) (by omega) (by omega)
    (tieKeep_mem k1 hcl300 (by omega) hm4)) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_ld_c hw dvTmp3 dvAux4 5 (by decide)
    (tieKeep_reg k2 (by decide) rGR) (by omega) hg_w
    (tieKeep_mem k2 hcl300 (by omega) hm5)) fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  refine tieRuns_bind hw (tie_a_and_c hw dvTmp4 dvTmp3 n (by decide) v3 (by omega))
    fun w4 ⟨v4, f4⟩ => ?_
  have k4 := tieKeep_step k3 (by decide) f4
  refine tieRuns_bind hw (tie_s_vv hw dvS3Ptr dvV dvTmp4 (by decide) (by decide) (by decide)
    (tieKeep_reg k4 (by decide) rIL) (tieKeep_reg k4 (by decide) rV) v4 hi_w)
    fun w5 ⟨s5, f5⟩ => ?_
  have h5_1 := tie_fh f5 (by decide) (by omega)
    (tie_fs f4 (by decide) (tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)))
  have h5_2 := tie_fh f5 (by decide) (by omega) (tie_fs f4 (by decide) (tie_fs f3 (by decide) v2))
  have h5_3 := tie_fh f5 (by decide) (by omega) (tie_fs f4 (by decide) v3)
  refine tieRuns_post (tie_run_shiftPos hw n L' L nX inX inH inDisp ig hL hLw
    hiX hiH hiD hig hnp_w h5_1 h5_2 h5_3
    (tie_fh f5 (by decide) (by omega) (tieKeep_reg k4 (by decide) rIg))
    (tie_fh f5 (by decide) (by omega) (tieKeep_reg k4 (by decide) rLp))) fun w6 ⟨v6, k6⟩ => ?_
  exact ⟨tieKeep_mem k6 (by decide) (by omega) s5, v6, fun x hx hn hne =>
    (k6 x hx (tie_nmsub (by decide) hn)).trans ((f5 x hx hne).trans (k4 x hx hn))⟩

def tieExtHdrBClobs : List ℕ := [dvP0, dvP1, dvTmp8]

lemma tie_run_extHdrB {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (ly : TieLayout) (pIdx inExtIdx : ℕ)
    (h300 : 300 ≤ ly.hp0) (hp : pIdx < ly.numPos)
    (hdeg_h : ly.deg < 2 ^ (w - 1)) (hHp1_w : ly.hp1 < 2 ^ w)
    (rOB : wm dvS4Ptr = ly.outBufP) (rIB : wm dvS5Ptr = ly.inBufP)
    (rOH : wm dvWorkA = ly.outHdrP) (rIH : wm dvWorkB = ly.inHdrP)
    (rV : wm dvV = pIdx) (rDeg : wm dvS0Flag = ly.deg) (rIE : wm dvTmp7 = inExtIdx) :
    let outLP := ly.outBufP + pIdx * ly.deg
    let inLP := ly.inBufP + pIdx * ly.deg
    tieRuns w R A u Dc tieHExtHdrB (270 * w + 1500) wm
      (fun wm' => wm' dvP0 = outLP ∧ wm' dvP1 = inLP ∧
        wm' (ly.outHdrP + 2 * pIdx) = outLP ∧ wm' (ly.outHdrP + 2 * pIdx + 1) = ly.deg ∧
        wm' (ly.inHdrP + 2 * pIdx) = inLP ∧ wm' (ly.inHdrP + 2 * pIdx + 1) = ly.deg ∧
        wm' outLP = pIdx ∧ wm' inLP = inExtIdx ∧
        ∀ x, 32 ≤ x → x ∉ tieExtHdrBClobs →
          tieDisjOut (ly.outHdrP + 2 * pIdx) 2 x → tieDisjOut (ly.inHdrP + 2 * pIdx) 2 x →
          x ≠ outLP → x ≠ inLP → wm' x = wm x) := by
  intro outLP inLP
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8⟩ := tieLayout_ord ly
  have hperm : ly.permP = ly.hp0 := rfl
  have hdeg_pos : 1 ≤ ly.deg := by dsimp only [TieLayout.deg]; omega
  have hpd : pIdx * ly.deg + ly.deg ≤ ly.numA1 := tie_blk_le hp
  have h300_o : 300 ≤ outLP := by dsimp only [outLP]; omega
  have ho_i : outLP < inLP := by dsimp only [outLP, inLP]; omega
  have hi_oh : inLP < ly.outHdrP + 2 * pIdx := by dsimp only [inLP]; omega
  have hoh_ih : ly.outHdrP + 2 * pIdx + 2 ≤ ly.inHdrP + 2 * pIdx := by omega
  have hih_w : ly.inHdrP + 2 * pIdx + 1 < 2 ^ w := by omega
  have h300_i : 300 ≤ inLP := le_trans h300_o (le_of_lt ho_i)
  have h300_oh : 300 ≤ ly.outHdrP + 2 * pIdx := le_trans h300_i (le_of_lt hi_oh)
  have h300_ih : 300 ≤ ly.inHdrP + 2 * pIdx :=
    le_trans h300_oh (le_trans (Nat.le_add_right _ 2) hoh_ih)
  have hoh_w : ly.outHdrP + 2 * pIdx + 1 < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hoh_ih)
      (le_of_lt (lt_trans (Nat.lt_succ_self _) hih_w))
  have hcost : (66 * w + 210) + ((66 * w + 210) + ((66 * w + 210) +
      (220 + ((66 * w + 210) + (220 + (80 + 80)))))) ≤ 270 * w + 1500 :=
    tie_lin_le (a := 264) (b := 1440) (by ring) (by decide) (by decide)
  refine tieRuns_le ?_ hcost; clear hcost
  dsimp only [tieHExtHdrB, mSeqList]
  refine tieRuns_bind hw (tie_a_add_mul_v hw dvP0 dvS4Ptr dvV dvS0Flag
    (by decide) (by decide) (by decide) rOB rV rDeg hdeg_h
    (lt_trans ho_i (lt_trans hi_oh (lt_trans (Nat.lt_succ_self _) hoh_w))))
    fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl tieExtHdrBClobs wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_mul_v hw dvP1 dvS5Ptr dvV dvS0Flag
    (by decide) (by decide) (by decide) (tieKeep_reg k1 (by decide) rIB)
    (tieKeep_reg k1 (by decide) rV) (tieKeep_reg k1 (by decide) rDeg) hdeg_h
    (lt_trans hi_oh (lt_trans (Nat.lt_succ_self _) hoh_w)))
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp8 dvWorkA dvV 2 (by decide) (by decide)
    (by decide) (tieKeep_reg k2 (by decide) rOH) (tieKeep_reg k2 (by decide) rV)
    (lt_trans (Nat.lt_succ_self _) hoh_w))
    fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  have h3_p0 : w3 dvP0 = outLP := tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)
  have h3_p1 : w3 dvP1 = inLP := tie_fs f3 (by decide) v2
  refine tieRuns_bind hw (tie_s2 hw dvTmp8 dvP0 dvS0Flag (by decide) (by decide) (by decide)
    v3 h3_p0 (tieKeep_reg k3 (by decide) rDeg) h300_oh hoh_w) fun w4 ⟨oh0, oh1, f4⟩ => ?_
  refine tieRuns_bind hw (tie_a_add_mul_c hw dvTmp8 dvWorkB dvV 2 (by decide) (by decide)
    (by decide) (tie_frg f4 (by decide) h300_oh (tieKeep_reg k3 (by decide) rIH))
    (tie_frg f4 (by decide) h300_oh (tieKeep_reg k3 (by decide) rV))
    (lt_trans (Nat.lt_succ_self _) hih_w))
    fun w5 ⟨v5, f5⟩ => ?_
  have h5_p0 := tie_fs f5 (by decide) (tie_frg f4 (by decide) h300_oh h3_p0)
  have h5_p1 := tie_fs f5 (by decide) (tie_frg f4 (by decide) h300_oh h3_p1)
  have h5_deg := tie_fs f5 (by decide) (tie_frg f4 (by decide) h300_oh
    (tieKeep_reg k3 (by decide) rDeg))
  refine tieRuns_bind hw (tie_s2 hw dvTmp8 dvP1 dvS0Flag (by decide) (by decide) (by decide)
    v5 h5_p1 h5_deg h300_ih hih_w) fun w6 ⟨ih0, ih1, f6⟩ => ?_
  have h6_p0 := tie_frg f6 (by decide) h300_ih h5_p0
  have h6_p1 := tie_frg f6 (by decide) h300_ih h5_p1
  have h6_v := tie_frg f6 (by decide) h300_ih (tie_fs f5 (by decide)
    (tie_frg f4 (by decide) h300_oh (tieKeep_reg k3 (by decide) rV)))
  have h6_ie := tie_frg f6 (by decide) h300_ih (tie_fs f5 (by decide)
    (tie_frg f4 (by decide) h300_oh (tieKeep_reg k3 (by decide) rIE)))
  refine tieRuns_bind hw (tie_s_v hw dvP0 dvV (by decide) (by decide) h6_p0 h6_v)
    fun w7 ⟨so, f7⟩ => ?_
  refine tieRuns_post (tie_s_v hw dvP1 dvTmp7 (by decide) (by decide)
    (tie_fh f7 (by decide) h300_o h6_p1) (tie_fh f7 (by decide) h300_o h6_ie))
    fun w8 ⟨si, f8⟩ => ?_
  have m68 : ∀ x, inLP < x → w8 x = w6 x := fun x hx =>
    have hx32 : 32 ≤ x := le_trans (by decide) (le_trans h300_i (le_of_lt hx))
    (f8 x hx32 (ne_of_gt hx)).trans (f7 x hx32 (ne_of_gt (lt_trans ho_i hx)))
  have m48 : ∀ x, inLP < x → x < ly.inHdrP + 2 * pIdx → w8 x = w4 x := fun x h1 h2 =>
    have hx300 : 300 ≤ x := le_trans h300_i (le_of_lt h1)
    have hx32 : 32 ≤ x := le_trans (by decide) hx300
    (m68 x h1).trans ((f6 x hx32 (Or.inl h2)).trans
      (f5 x hx32 (ne_of_gt (lt_of_lt_of_le (by decide : dvTmp8 < 300) hx300))))
  have hoh0_lt : ly.outHdrP + 2 * pIdx < ly.inHdrP + 2 * pIdx :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoh_ih
  have hoh1_lt : ly.outHdrP + 2 * pIdx + 1 < ly.inHdrP + 2 * pIdx :=
    lt_of_lt_of_le (Nat.lt_succ_self _) hoh_ih
  refine ⟨tie_fh f8 (by decide) h300_i (tie_fh f7 (by decide) h300_o h6_p0),
    tie_fh f8 (by decide) h300_i (tie_fh f7 (by decide) h300_o h6_p1),
    (m48 _ hi_oh hoh0_lt).trans oh0,
    (m48 _ (lt_trans hi_oh (Nat.lt_succ_self _)) hoh1_lt).trans oh1,
    (m68 _ (lt_trans hi_oh hoh0_lt)).trans ih0,
    (m68 _ (lt_trans (lt_trans hi_oh hoh0_lt) (Nat.lt_succ_self _))).trans ih1,
    (f8 _ (le_trans (by decide) h300_o) (ne_of_lt ho_i)).trans so, si,
    fun x hx hn hoh hih hno hni =>
      (f8 x hx hni).trans ((f7 x hx hno).trans ((f6 x hx hih).trans
        ((f5 x hx (tie_ne_nm (by decide) hn)).trans ((f4 x hx hoh).trans (k3 x hx hn)))))⟩

def tieExtLoopBodyClobs : List ℕ :=
  [dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvAcc1]

def tieExtLoopClobs : List ℕ :=
  [dvTmp1, dvTmp8, dvI, dvIBnd] ++ tieExtLoopBodyClobs

lemma tie_run_extLoop {w R A u : ℕ} {Dc wm : ℕ → ℕ} (hw : 9 ≤ w)
    (n L' L nX pIdx ig v ix permP blkP idxInvP widthsP : ℕ)
    (invF : Fin (2 ^ n) → ℕ) (wdF : Fin (2 ^ n) → ℕ)
    (hL : L = n + L') (hLw : L < w) (hix : ix < nX) (hv : v < 2 ^ n) (hig : ig < 2 ^ L')
    (hinv_lt : ∀ i : Fin (2 ^ n), invF i < 2 ^ n)
    (hperm300 : 300 ≤ permP) (hperm_le : permP + 2 ^ n ≤ blkP)
    (hinv300 : 300 ≤ idxInvP) (hinv_le : idxInvP + 2 ^ n ≤ blkP)
    (hwd300 : 300 ≤ widthsP) (hwd_le : widthsP + nX * 2 ^ L * 2 ^ n ≤ blkP)
    (hblk_w : blkP + pIdx * 2 ^ n + 2 ^ n < 2 ^ w)
    (hsum_w : (∑ i : Fin (2 ^ n), wdF i) < 2 ^ w)
    (hmPerm : ∀ r : Fin (2 ^ n), wm (permP + r.val) = ((tieFinPerm n).symm r).val)
    (hmInv : ∀ i : Fin (2 ^ n), wm (idxInvP + i.val) = invF i)
    (hmWd : ∀ i : Fin (2 ^ n),
      wm (widthsP + (ix * 2 ^ L + (ig * 2 ^ n + invF i)) * 2 ^ n + v) = wdF i)
    (rS0 : wm dvS0Ptr = permP) (rS1 : wm dvS1Ptr = blkP) (rInv : wm dvTermRet = idxInvP)
    (rW : wm dvCurWidths = widthsP) (rD : wm dvCurD = 2 ^ n) (rV : wm dvV = pIdx)
    (rV2 : wm dvAux2 = v) (rGSh : wm dvWorkD = ig * 2 ^ n) (rXL : wm dvWorkE = ix * 2 ^ L) :
    let blkBase := blkP + pIdx * 2 ^ n
    tieRuns w R A u Dc (tieHExtLoop n) (600 + 2 ^ n * 1300) wm
      (fun wm' => wm' dvAcc1 = ∑ i : Fin (2 ^ n), wdF i ∧
        (∀ i : Fin (2 ^ n), wm' (blkBase + i.val) = blockOff wdF i) ∧
        ∀ x, 32 ≤ x → x ∉ tieExtLoopClobs → tieDisjOut blkBase (2 ^ n) x → wm' x = wm x) := by
  intro blkBase
  have h2L_eq : 2 ^ L' * 2 ^ n = 2 ^ L := by rw [Nat.mul_comm, ← pow_add, ← hL]
  have hnp_le : nX * 2 ^ L ≤ nX * 2 ^ L * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have hxLg_lt : ix * 2 ^ L + ig * 2 ^ n < nX * 2 ^ L := by
    have hg : ig * 2 ^ n < 2 ^ L := by
      have := Nat.mul_lt_mul_of_pos_right hig (Nat.two_pow_pos n); rwa [h2L_eq] at this
    exact tie_mul_add_lt hix hg
  let g : Fin (2 ^ n) → ℕ := fun r => wdF ((tieFinPerm n).symm r)
  have hgs : ∑ r : Fin (2 ^ n), g r = ∑ i : Fin (2 ^ n), wdF i :=
    Fintype.sum_equiv (tieFinPerm n).symm g wdF fun _ => rfl
  let lcl := dvI :: dvIBnd :: tieExtLoopBodyClobs
  have hlcl300 : ∀ y ∈ lcl, y < 300 := by decide
  have hbcl300 : ∀ y ∈ tieExtLoopBodyClobs, y < 300 := by decide
  refine tieRuns_le ?_ (by
    have : 2 ^ n * (1100 + 200) = 2 ^ n * 1300 := rfl
    omega : 180 + (120 + (50 + (200 + 2 ^ n * (1100 + 200)))) ≤ 600 + 2 ^ n * 1300)
  dsimp only [tieHExtLoop, mSeqList]
  refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp1 dvS1Ptr dvV n (by decide) (by decide)
    rS1 rV (by omega) (by omega)) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := tieKeep_step (tieKeep_refl [dvTmp1, dvTmp8, dvAcc1] wm) (by decide) f1
  refine tieRuns_bind hw (tie_a_add_v hw dvTmp8 dvWorkE dvWorkD (by decide) (by decide)
    (tieKeep_reg k1 (by decide) rXL) (tieKeep_reg k1 (by decide) rGSh) (by omega))
    fun w2 ⟨v2, f2⟩ => ?_
  have k2 := tieKeep_step k1 (by decide) f2
  refine tieRuns_bind hw (tie_a_c hw dvAcc1 0 (by have := tie_512 hw; omega))
    fun w3 ⟨v3, f3⟩ => ?_
  have k3 := tieKeep_step k2 (by decide) f3
  have h3_t1 : w3 dvTmp1 = blkBase := tie_fs f3 (by decide) (tie_fs f2 (by decide) v1)
  have h3_t8 : w3 dvTmp8 = ix * 2 ^ L + ig * 2 ^ n := tie_fs f3 (by decide) v2
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q wk =>
    wk dvAcc1 = finPrefixTake g q ∧
    (∀ r : Fin (2 ^ n), r.val < q →
      wk (blkBase + ((tieFinPerm n).symm r).val) = finPrefixTake g r.val) ∧
    ∀ x, 32 ≤ x → x ∉ lcl → tieDisjOut blkBase (2 ^ n) x → wk x = w3 x
  refine tieRuns_post (tieRuns_for0 hw dvI dvIBnd dvCurD _ 1100 (2 ^ n)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (tieKeep_reg k3 (by decide) rD) Inv
    (fun q wa wb hf ⟨ha, hb, hk⟩ =>
      ⟨(hf _ (by decide) (by decide) (by decide)).trans ha,
       fun r hr => (hf _ (by omega) (by dsimp [dvI]; omega) (by dsimp [dvIBnd]; omega)).trans
         (hb r hr),
       fun x hx hn ho => (hf x hx (tie_ne_nm (by decide) hn) (tie_ne_nm (by decide) hn)).trans
         (hk x hx hn ho)⟩)
    ⟨v3.trans (finPrefixTake_zero g).symm, fun _ hr => by omega, fun _ _ _ _ => rfl⟩
    (fun q hq wk hki hkb ⟨hacc, hprev, hfr⟩ => ?_)) fun wf ⟨hacc, hprev, hfr⟩ => ?_
  · let rf : Fin (2 ^ n) := ⟨q, hq⟩
    let ii : Fin (2 ^ n) := (tieFinPerm n).symm rf
    have hreg : ∀ s val, 32 ≤ s → s < 300 → s ∉ lcl → w3 s = val → wk s = val :=
      fun s _ h1 h2 hn hv0 => (hfr s h1 hn (Or.inl (by omega))).trans hv0
    have hmem : ∀ x val, 300 ≤ x → x < blkP → wm x = val → wk x = val := fun x _ h1 h2 hv0 =>
      (hfr x (by omega) (tie_nm300 hlcl300 h1) (Or.inl (by omega))).trans
        (tieKeep_mem k3 (by decide) h1 hv0)
    have hoL : ig * 2 ^ n + invF ii < 2 ^ L := by
      have := tie_mul_add_lt hig (hinv_lt ii); rwa [h2L_eq] at this
    have hoP : ix * 2 ^ L + (ig * 2 ^ n + invF ii) < nX * 2 ^ L := tie_mul_add_lt hix hoL
    have hwI : (ix * 2 ^ L + (ig * 2 ^ n + invF ii)) * 2 ^ n + v < nX * 2 ^ L * 2 ^ n :=
      tie_mul_add_lt hoP hv
    have hnext_w : finPrefixTake g q + wdF ii < 2 ^ w := by
      have h1 : finPrefixTake g q + wdF ii = finPrefixTake g (q + 1) :=
        (finPrefixTake_succ g hq).symm
      have h2 := tie_finPrefixTake_le_sum g (q + 1)
      omega
    refine tieRuns_le ?_ (by omega : 150 + (150 + (150 + (120 + (180 + (150 + 120))))) ≤ 1100)
    refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp2 dvS0Ptr dvI (by decide) (by decide)
      (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k3 (by decide) rS0))
      hki (by omega) (by omega) (hmem _ _ (by omega) (by omega) (hmPerm rf)))
      fun u1 ⟨t2, g1⟩ => ?_
    refine tieRuns_bind hw (tie_s_vv hw dvTmp1 dvTmp2 dvAcc1 (by decide) (by decide) (by decide)
      (tie_fs g1 (by decide) (hreg _ _ (by decide) (by decide) (by decide) h3_t1))
      t2 (tie_fs g1 (by decide) hacc) (by have := ii.isLt; omega)) fun u2 ⟨hs2, g2⟩ => ?_
    have h2_reg : ∀ s val, 32 ≤ s → s < 300 → s ≠ dvTmp2 → wk s = val → u2 s = val :=
      fun s _ h1 h2 hn hv0 => (g2 s h1 (by omega)).trans ((g1 s h1 hn).trans hv0)
    have h2_mem : ∀ x val, 300 ≤ x → x < blkP → wm x = val → u2 x = val := fun x _ h1 h2 hv0 =>
      (g2 x (by omega) (by omega)).trans ((g1 x (by omega) (by dsimp [dvTmp2]; omega)).trans
        (hmem x _ h1 h2 hv0))
    refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp3 dvTermRet dvTmp2 (by decide) (by decide)
      (h2_reg _ _ (by decide) (by decide) (by decide)
        (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k3 (by decide) rInv)))
      (tie_fh g2 (by decide) (by omega) t2) (by omega) (by have := ii.isLt; omega)
      (h2_mem _ _ (by omega) (by have := ii.isLt; omega) (hmInv ii))) fun u3 ⟨t3, g3⟩ => ?_
    have j3 := tieKeep_step (tieKeep_refl tieExtLoopBodyClobs u2) (by decide) g3
    refine tieRuns_bind hw (tie_a_add_v hw dvTmp4 dvTmp8 dvTmp3 (by decide) (by decide)
      (tieKeep_reg j3 (by decide) (h2_reg _ _ (by decide) (by decide) (by decide)
        (hreg _ _ (by decide) (by decide) (by decide) h3_t8)))
      t3 (by omega)) fun u4 ⟨t4, g4⟩ => ?_
    have t4' : u4 dvTmp4 = ix * 2 ^ L + (ig * 2 ^ n + invF ii) := by rw [t4, Nat.add_assoc]
    have j4 := tieKeep_step j3 (by decide) g4
    refine tieRuns_bind hw (tie_a_add_shl_c hw dvTmp5 dvAux2 dvTmp4 n (by decide) (by decide)
      (tieKeep_reg j4 (by decide) (h2_reg _ _ (by decide) (by decide) (by decide)
        (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k3 (by decide) rV2))))
      t4' (by omega) (by omega)) fun u5 ⟨t5, g5⟩ => ?_
    have j5 := tieKeep_step j4 (by decide) g5
    have hwa : widthsP + (v + (ix * 2 ^ L + (ig * 2 ^ n + invF ii)) * 2 ^ n) =
        widthsP + (ix * 2 ^ L + (ig * 2 ^ n + invF ii)) * 2 ^ n + v := by omega
    refine tieRuns_bind hw (tie_a_ld_vv hw dvTmp6 dvCurWidths dvTmp5 (by decide) (by decide)
      (tieKeep_reg j5 (by decide) (h2_reg _ _ (by decide) (by decide) (by decide)
        (hreg _ _ (by decide) (by decide) (by decide) (tieKeep_reg k3 (by decide) rW))))
      t5 (by omega) (by omega)
      ((congrArg u5 hwa).trans (tieKeep_mem j5 hbcl300 (by omega)
        (h2_mem _ _ (by omega) (by omega) (hmWd ii))))) fun u6 ⟨t6, g6⟩ => ?_
    have j6 := tieKeep_step j5 (by decide) g6
    have h6_acc : u6 dvAcc1 = finPrefixTake g q :=
      tie_fs g6 (by decide) (tie_fs g5 (by decide) (tie_fs g4 (by decide) (tie_fs g3 (by decide)
        (h2_reg _ _ (by decide) (by decide) (by decide) hacc))))
    refine tieRuns_post (tie_a_add_v hw dvAcc1 dvAcc1 dvTmp6 (by decide) (by decide)
      h6_acc t6 hnext_w) fun u7 ⟨t7, g7⟩ => ?_
    have j7 := tieKeep_step j6 (by decide) g7
    have hstep_fr : ∀ x, 32 ≤ x → x ∉ tieExtLoopBodyClobs → x ≠ blkBase + ii.val → u7 x = wk x :=
      fun x hx hn hne => (j7 x hx hn).trans ((g2 x hx hne).trans
        (g1 x hx (tie_ne_nm (by decide) hn)))
    refine ⟨(hstep_fr _ (by decide) (by decide) (by dsimp [dvI]; omega)).trans hki,
      (hstep_fr _ (by decide) (by decide) (by dsimp [dvIBnd]; omega)).trans hkb,
      t7.trans (finPrefixTake_succ g hq).symm, fun r hr => ?_, fun x hx hn ho => ?_⟩
    · by_cases hreq : r.val = q
      · have hrr : r = rf := Fin.ext hreq
        subst hrr
        exact tieKeep_mem j7 hbcl300 (by omega) hs2
      · have hne : ((tieFinPerm n).symm r).val ≠ ii.val := fun he =>
          hreq (congrArg Fin.val ((tieFinPerm n).symm.injective (Fin.ext he)))
        exact (hstep_fr _ (by omega) (tie_nm300 hbcl300 (by omega)) (by omega)).trans
          (hprev r (by omega))
    · have := ii.isLt
      exact (hstep_fr x hx (tie_nmsub (by decide) hn) (by rcases ho with h | h <;> omega)).trans
        (hfr x hx hn ho)
  · refine ⟨by rw [hacc, finPrefixTake_full, hgs], fun i => ?_, fun x hx hn ho => ?_⟩
    · have hp := hprev (tieFinPerm n i) (tieFinPerm n i).isLt
      rw [Equiv.symm_apply_apply] at hp
      exact hp.trans (tie_blockOff_pow n wdF i).symm
    · exact (hfr x hx (tie_nmsub (by decide) hn) ho).trans (k3 x hx (tie_nmsub (by decide) hn))

end TieExecP0P1a

end Superlinear.CompressionBridge
