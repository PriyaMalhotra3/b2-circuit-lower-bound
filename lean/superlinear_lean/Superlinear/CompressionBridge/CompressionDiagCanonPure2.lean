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

public import Superlinear.CompressionBridge.CompressionDiagCanonPure

/-!
# Compression-to-Diag Canonical Step Facts (`§4B.3c.9`, `canonPack` pure part)

`MemStmt`-independent `Fin` enumerations, cardinality formulas, and pure `refineFineList` /
`toLane` obligations for `canonPack` Moves 1–9 (`St3`, `St8`, `St9`), importing only
`CompressionDiagCanonPure`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section CanonPackPure

/-! #### §4B.3c.9: `canonPack` St1–St9 enumerations, `card` formulas, and St3/St8/St9 facts -/

/-- Product-index equivalence `Fin (m * n) ≃ Fin m × Fin n` without requiring `0 < n`. -/
def pureFinMulEquiv0 (m : ℕ) : (n : ℕ) → Fin (m * n) ≃ Fin m × Fin n
  | 0 =>
    { toFun := fun k => absurd k.isLt (by simp)
      invFun := fun p => Fin.elim0 p.2
      left_inv := fun k => absurd k.isLt (by simp)
      right_inv := fun p => Fin.elim0 p.2 }
  | n + 1 => canonFinMulEquiv m (n + 1) (Nat.succ_pos n)

lemma pureFinMulEquiv0_symm_val (m n : ℕ) (a : Fin m) (b : Fin n) :
    ((pureFinMulEquiv0 m n).symm (a, b)).val = a.val * n + b.val := by
  cases n with
  | zero => exact Fin.elim0 b
  | succ _ => rfl

lemma packD_pos {G : LaneBaseGraph} (P : LanePackSetup G) : 0 < G.d := by
  rw [P.hd]; exact two_pow_pos_nat P.m

lemma packJ_pos {G : LaneBaseGraph} (P : LanePackSetup G) : 0 < lanePackJ (2 ^ P.m) :=
  lt_trans Nat.zero_lt_one P.one_lt_lanePackJ

lemma packDPrime_pos (m : ℕ) : 0 < lanePackDPrime m := by
  obtain ⟨j, hj⟩ := lanePackDPrime_isPow m
  rw [hj]; exact two_pow_pos_nat j

/-- Enumeration of `P.NewPos = P.NewBase × (Fin P.L' → ZMod 2)` via `canonPackedNewBaseEquiv`. -/
def packNewPosEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L') ≃ P.NewPos :=
  pureFinProdEquiv (Nat.two_pow_pos _) (canonPackedNewBaseEquiv P eX) (finVecEquiv P.L').symm

/-- Output `CanonCfg` of `canonPackStep` (definitionally `.next` when `P := canonPackSetup`). -/
noncomputable def canonPackCfg {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) : CanonCfg :=
  ⟨canonPackedGraph P hφ hc ℓ, nX * lanePackJ (2 ^ P.m), canonPackedNewBaseEquiv P eX⟩

/-- Enumeration of `(canonPackedGraph P hφ hc ℓ).Pos` (defeq `packNewPosEquiv P eX`). -/
noncomputable def packPackedPosEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L') ≃ (canonPackedGraph P hφ hc ℓ).Pos :=
  lanePosEquiv (canonPackCfg P eX hφ hc ℓ)

/-- Enumeration of `(canonPackedGraph P hφ hc ℓ).Arc` (defeq `canonArcEquiv`). -/
noncomputable def packPackedArcEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m) ≃
      (canonPackedGraph P hφ hc ℓ).Arc :=
  laneArcEquiv (canonPackCfg P eX hφ hc ℓ) (packDPrime_pos P.m)

/-- Enumeration of `P.Bundle = G.X × Fin G.d × LaneTag (2^P.m) × (Fin P.L' → ZMod 2)`. -/
def packBundleEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L') ≃ P.Bundle :=
  (pureFinProdEquiv (Nat.two_pow_pos _)
    (pureFinProdEquiv (packJ_pos P)
      (pureFinProdEquiv (packD_pos P) eX (Equiv.refl (Fin G.d)))
      (canonTagEquiv P.m))
    (finVecEquiv P.L').symm).trans
    { toFun := fun (((x, h), j), g) => (x, h, j, g)
      invFun := fun (x, h, j, g) => (((x, h), j), g)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

lemma packBundleEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (β : P.Bundle) :
    ((packBundleEquiv P eX).symm β).val =
      (((eX.symm β.1).val * G.d + β.2.1.val) * lanePackJ (2 ^ P.m) +
        ((canonTagEquiv P.m).symm β.2.2.1).val) * 2 ^ P.L' +
      (finVecEquiv P.L' β.2.2.2).val :=
  rfl

/-- Enumeration of `P.Piece = P.Bundle × Fin (lanePackQ (2^P.m))` (also `cΓ` for `St5`). -/
def packPieceEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) ≃ P.Piece :=
  pureFinProdEquiv P.lanePackQ_pos (packBundleEquiv P eX) (Equiv.refl _)

lemma packPieceEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (β : P.Bundle) (q : Fin (lanePackQ (2 ^ P.m))) :
    ((packPieceEquiv P eX).symm (β, q)).val =
      ((packBundleEquiv P eX).symm β).val * lanePackQ (2 ^ P.m) + q.val :=
  rfl

/-- Enumeration of `P.Phase1Pos = P.NewPos ⊕ G.Pos ⊕ (P.Piece × Fin 2)`. -/
def packPhase1PosEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (nX * 2 ^ G.L +
        nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2)) ≃ P.Phase1Pos :=
  padZeroArcEquiv (packNewPosEquiv P eX)
    (padZeroArcEquiv
      (pureFinProdEquiv (Nat.two_pow_pos _) eX (finVecEquiv G.L).symm)
      (pureFinProdEquiv (by decide : 0 < 2) (packPieceEquiv P eX) (Equiv.refl (Fin 2))))

lemma packPhase1PosEquiv_symm_inl {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (p : P.NewPos) :
    ((packPhase1PosEquiv P eX).symm (.inl p)).val = ((packNewPosEquiv P eX).symm p).val :=
  padZeroArcEquiv_symm_inl _ _ p

lemma packPhase1PosEquiv_symm_inr_inl {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (w : G.Pos) :
    ((packPhase1PosEquiv P eX).symm (.inr (.inl w))).val =
      nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        ((eX.symm w.1).val * 2 ^ G.L + (finVecEquiv G.L w.2).val) :=
  (padZeroArcEquiv_symm_inr (packNewPosEquiv P eX) _ (Sum.inl w : G.Pos ⊕ (P.Piece × Fin 2))).trans
    (congrArg (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' + ·) (padZeroArcEquiv_symm_inl
      (pureFinProdEquiv (Nat.two_pow_pos _) eX (finVecEquiv G.L).symm) _ w))

lemma packPhase1PosEquiv_symm_inr_inr {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (γ : P.Piece) (k : Fin 2) :
    ((packPhase1PosEquiv P eX).symm (.inr (.inr (γ, k)))).val =
      nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
        (nX * 2 ^ G.L + (((packPieceEquiv P eX).symm γ).val * 2 + k.val)) :=
  (padZeroArcEquiv_symm_inr (packNewPosEquiv P eX) _
      (Sum.inr (γ, k) : G.Pos ⊕ (P.Piece × Fin 2))).trans
    (congrArg (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' + ·) (padZeroArcEquiv_symm_inr
      (pureFinProdEquiv (Nat.two_pow_pos _) eX (finVecEquiv G.L).symm) _ (γ, k)))

/-- Filtered list of non-thick-to-thick arcs of `P.phase1 S` along any `cA1`. -/
noncomputable def packNonTTList {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {numA1 : ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    List {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} :=
  letI := Classical.decPred fun e : (P.phase1 S).Arc => ¬ P.thickThick e.1
  pureSubtypeList cA1 (fun e => ¬ P.thickThick e.1)

lemma packNonTTList_length_le {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {numA1 : ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    (packNonTTList P S cA1).length ≤ numA1 :=
  letI := Classical.decPred fun e : (P.phase1 S).Arc => ¬ P.thickThick e.1
  pureSubtypeList_length_le cA1 (fun e => ¬ P.thickThick e.1)

/-- Enumeration of non-thick-to-thick phase-1 arcs induced by `cA1` (e.g. `mergeExtArcEquiv`). -/
noncomputable def packNonTTEquiv {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {numA1 : ℕ} (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    Fin (packNonTTList P S cA1).length ≃ {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} :=
  letI := Classical.decEq (P.phase1 S).Arc
  letI := Classical.decPred fun e : (P.phase1 S).Arc => ¬ P.thickThick e.1
  pureSubtypeEquiv cA1 (fun e => ¬ P.thickThick e.1)

/-- Default pure enumeration of `(P.phase1 S).Arc` (external arcs of `phase1Map`). -/
noncomputable def packPhase1ArcList {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) : List (P.phase1 S).Arc :=
  letI := Classical.decPred fun e : G.Arc => ¬ P.phase1Map (G.arcSrc e) = P.phase1Map (G.arcDst e)
  pureSubtypeList (laneArcEquiv ⟨G, nX, eX⟩ (packD_pos P))
    (fun e => ¬ P.phase1Map (G.arcSrc e) = P.phase1Map (G.arcDst e))

/-- Default pure `Fin` enumeration of `(P.phase1 S).Arc`. -/
noncomputable def packPhase1ArcEquiv {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fin (packPhase1ArcList P S eX).length ≃ (P.phase1 S).Arc :=
  letI := Classical.decEq G.Arc
  letI := Classical.decPred fun e : G.Arc => ¬ P.phase1Map (G.arcSrc e) = P.phase1Map (G.arcDst e)
  pureSubtypeEquiv (laneArcEquiv ⟨G, nX, eX⟩ (packD_pos P))
    (fun e => ¬ P.phase1Map (G.arcSrc e) = P.phase1Map (G.arcDst e))

/-- Enumeration of `P.Phase2Arc S` given any phase-1 arc enumeration `cA1` (for `St2` `cC`). -/
noncomputable def packPhase2ArcEquiv {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX numA1 : ℕ} (eX : Fin nX ≃ G.X) (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (packNonTTList P S cA1).length) ≃
      P.Phase2Arc S :=
  padZeroArcEquiv (packBundleEquiv P eX) (packNonTTEquiv P S cA1)

/-- Enumeration of `P.Phase3Arc S` given any phase-1 arc enumeration `cA1` (for `St3`/`St4`). -/
noncomputable def packPhase3ArcEquiv {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX numA1 : ℕ} (eX : Fin nX ≃ G.X) (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    Fin (nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
      (packNonTTList P S cA1).length) ≃ P.Phase3Arc S :=
  padZeroArcEquiv (packPieceEquiv P eX) (packNonTTEquiv P S cA1)

/-- Empty enumeration of `(canonPackPlacement P R_fn S).toDummy.NonDem` (for `St5` `cND`). -/
noncomputable def packNonDemEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) : Fin 0 ≃ (canonPackPlacement P R_fn S).toDummy.NonDem :=
  have he : IsEmpty (canonPackPlacement P R_fn S).toDummy.NonDem := canonIsEmpty_nonDem P R_fn S
  { toFun := fun k => absurd k.isLt (Nat.not_lt_zero _)
    invFun := fun x => he.elim x
    left_inv := fun k => absurd k.isLt (Nat.not_lt_zero _)
    right_inv := fun x => he.elim x }

/-- Enumeration of `P.PadZ ℓ = (P.NewBase × Fin (P.padCount ℓ)) × (Fin P.L' → ZMod 2)` (`St7`). -/
noncomputable def packPadZEquiv {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X)
    (ℓ : Bool) : Fin (nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L') ≃ P.PadZ ℓ :=
  pureFinProdEquiv (Nat.two_pow_pos _)
    ((pureFinMulEquiv0 (nX * lanePackJ (2 ^ P.m)) (P.padCount ℓ)).trans
      (Equiv.prodCongr (canonPackedNewBaseEquiv P eX) (Equiv.refl (Fin (P.padCount ℓ)))))
    (finVecEquiv P.L').symm

lemma packPadZEquiv_symm_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) (z : P.PadZ ℓ) :
    ((packPadZEquiv P eX ℓ).symm z).val =
      (((canonPackedNewBaseEquiv P eX).symm z.1.1).val * P.padCount ℓ + z.1.2.val) * 2 ^ P.L' +
      (finVecEquiv P.L' z.2).val := by
  dsimp only [packPadZEquiv]
  rw [pureFinProdEquiv_symm_val]
  congr 1
  congr 1
  exact pureFinMulEquiv0_symm_val _ _ _ _

/-- Cardinality formulas for the `canonPack` intermediate and output types. -/
lemma packNewBase_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fintype.card P.NewBase = nX * lanePackJ (2 ^ P.m) := by
  simpa using (Fintype.card_congr (canonPackedNewBaseEquiv P eX)).symm

lemma packNewPos_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fintype.card P.NewPos = nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' := by
  simpa using (Fintype.card_congr (packNewPosEquiv P eX)).symm

lemma packBundle_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fintype.card P.Bundle = nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' := by
  simpa using (Fintype.card_congr (packBundleEquiv P eX)).symm

lemma packPiece_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fintype.card P.Piece = nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) := by
  simpa using (Fintype.card_congr (packPieceEquiv P eX)).symm

lemma packPhase1Pos_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X) :
    Fintype.card P.Phase1Pos = nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' +
      (nX * 2 ^ G.L +
        nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) * 2) := by
  simpa using (Fintype.card_congr (packPhase1PosEquiv P eX)).symm

lemma packPhase2Arc_card {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX numA1 : ℕ} (eX : Fin nX ≃ G.X) (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    Fintype.card (P.Phase2Arc S) =
      nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' + (packNonTTList P S cA1).length := by
  simpa using (Fintype.card_congr (packPhase2ArcEquiv P S eX cA1)).symm

lemma packPhase3Arc_card {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    {nX numA1 : ℕ} (eX : Fin nX ≃ G.X) (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) :
    Fintype.card (P.Phase3Arc S) =
      nX * G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m) +
        (packNonTTList P S cA1).length := by
  simpa using (Fintype.card_congr (packPhase3ArcEquiv P S eX cA1)).symm

lemma packPadZ_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (ℓ : Bool) : Fintype.card (P.PadZ ℓ) = nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L' := by
  simpa using (Fintype.card_congr (packPadZEquiv P eX ℓ)).symm

lemma packPackedArc_card {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ} (eX : Fin nX ≃ G.X)
    (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool) :
    Fintype.card (canonPackedGraph P hφ hc ℓ).Arc =
      nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m := by
  simpa using (Fintype.card_congr (packPackedArcEquiv P eX hφ hc ℓ)).symm

lemma packNonDem_card {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) : Fintype.card (canonPackPlacement P R_fn S).toDummy.NonDem = 0 := by
  simpa using (Fintype.card_congr (packNonDemEquiv P R_fn S)).symm

/-! ##### `canonPackSt3` (`refine`) pure obligations -/

section CanonPackSt3Facts

variable {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)

lemma canonPackS3_nBits_eq (w : P.Phase1Pos) :
    (canonPackS3 P S).nBits w = (canonPackS2 P S).nBits w :=
  refine_nBits_eq (canonPackS2 P S) (P.pieceGroup S) (P.pieceWidth S)
    (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
    (canonPhase3_hsum P S) w

lemma canonPackS4_nBits_eq (w : P.Phase1Pos) :
    (canonPackS4 P S).nBits w = (canonPackS2 P S).nBits w :=
  (@flip_nBits_eq _ (canonPackS3 P S) (P.cdRev S) (P.decCdRev S) w).trans
    (canonPackS3_nBits_eq P S w)

lemma canonPackSt3_refineFineList_length_le {numA2 numA3 : ℕ}
    (cA2 : Fin numA2 ≃ (P.phase2 S).shape.Arc) (cA3 : Fin numA3 ≃ P.Phase3Arc S)
    (c : Fin numA2) :
    (refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3 c).length ≤
      lanePackQ (2 ^ P.m) := by
  rw [refineFineList_length]
  exact canonPhase3Fine_length_le P S (cA2 c)

/-- Length of `canonPackSt3`'s `refineFineList` on a bundle arc `Sum.inl β`. -/
lemma canonPackSt3_fineList_inl_length {numA2 numA3 : ℕ}
    (cA2 : Fin numA2 ≃ (P.phase2 S).shape.Arc) (cA3 : Fin numA3 ≃ P.Phase3Arc S) (β : P.Bundle) :
    (refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
      (cA2.symm (Sum.inl β))).length = lanePackQ (2 ^ P.m) :=
  (refineFineList_symm_length (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    (Sum.inl β)).trans ((List.length_map _).trans (List.length_finRange))

/-- Exact entry values of `canonPackSt3`'s `refineFineList` on a bundle arc `Sum.inl β`. -/
lemma canonPackSt3_fineList_inl_getElem {nX numA1 : ℕ} (eX : Fin nX ≃ G.X)
    (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) (β : P.Bundle) (k : Fin (lanePackQ (2 ^ P.m))) :
    let cA2 : Fin _ ≃ (P.phase2 S).shape.Arc := packPhase2ArcEquiv P S eX cA1
    let cA3 := packPhase3ArcEquiv P S eX cA1
    ((refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
      (cA2.symm (Sum.inl β)))[k.val]'(Nat.lt_of_lt_of_eq k.isLt
        (canonPackSt3_fineList_inl_length P S cA2 cA3 β).symm)).val =
      ((packBundleEquiv P eX).symm β).val * lanePackQ (2 ^ P.m) + k.val := by
  intro cA2 cA3
  have hk0 : k.val < (canonPhase3Fine P S (Sum.inl β)).length :=
    Nat.lt_of_lt_of_eq k.isLt ((List.length_map _).trans (List.length_finRange)).symm
  have hg := refineFineList_symm_getElem (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    (Sum.inl β) k.val (Nat.lt_of_lt_of_eq k.isLt
      (canonPackSt3_fineList_inl_length P S cA2 cA3 β).symm) hk0
  have hmem : ((canonPhase3Fine P S (Sum.inl β))[k.val]'hk0).1 = Sum.inl (β, k) := by
    simp [canonPhase3Fine]
  have hval : (refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
      (cA2.symm (Sum.inl β)))[k.val]'(Nat.lt_of_lt_of_eq k.isLt
        (canonPackSt3_fineList_inl_length P S cA2 cA3 β).symm) =
      cA3.symm (Sum.inl (β, k)) :=
    cA3.injective ((hg.trans hmem).trans (cA3.apply_symm_apply _).symm)
  exact (congrArg Fin.val hval).trans
    ((padZeroArcEquiv_symm_inl _ _ (β, k)).trans (packPieceEquiv_symm_val P eX β k))

/-- Exact `refineFineList` of `canonPackSt3` on a non-thick-to-thick arc `Sum.inr e`. -/
lemma canonPackSt3_fineList_inr {nX numA1 : ℕ} (eX : Fin nX ≃ G.X)
    (cA1 : Fin numA1 ≃ (P.phase1 S).Arc) (e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1}) :
    let cA2 : Fin _ ≃ (P.phase2 S).shape.Arc := packPhase2ArcEquiv P S eX cA1
    let cA3 := packPhase3ArcEquiv P S eX cA1
    refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
        (cA2.symm (Sum.inr e)) =
      [cA3.symm (Sum.inr e)] := by
  intro cA2 cA3
  have hlen : (refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
      (cA2.symm (Sum.inr e))).length = 1 :=
    refineFineList_symm_length (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3 (Sum.inr e)
  apply List.ext_getElem hlen
  intro k hk1 _
  have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq hk1 hlen)
  subst hk0
  have hg := refineFineList_symm_getElem (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    (Sum.inr e) 0 hk1 Nat.zero_lt_one
  exact cA3.injective (hg.trans (cA3.apply_symm_apply _).symm)

/-- `hOutList`/`hInList`/`hFineSum` obligations of `evalMemStmt_hBuildRefine` for `canonPackSt3`. -/
lemma canonPackSt3_refine_obligations {numV numA2 numA3 : ℕ}
    (cV : Fin numV ≃ P.Phase1Pos) (cA2 : Fin numA2 ≃ (P.phase2 S).shape.Arc)
    (cA3 : Fin numA3 ≃ P.Phase3Arc S) :
    let S2 := canonPackS2 P S
    let S3 := canonPackS3 P S
    let fineList := refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    (∀ vIdx : Fin numV,
      (List.finRange (S3.outDeg (cV vIdx))).map
          (fun j => (cA3.symm (S3.outSlots (cV vIdx) j).1).val) =
      ((List.finRange (S2.outDeg (cV vIdx))).map fun i =>
        (fineList (cA2.symm (S2.outSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ vIdx : Fin numV,
      (List.finRange (S3.inDeg (cV vIdx))).map
          (fun j => (cA3.symm (S3.inSlots (cV vIdx) j).1).val) =
      ((List.finRange (S2.inDeg (cV vIdx))).map fun i =>
        (fineList (cA2.symm (S2.inSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ c : Fin numA2, ∑ k : Fin (fineList c).length,
      P.pieceWidth S (cA3 ((fineList c)[k.val]'k.isLt)) = (P.phase2 S).b (cA2 c)) :=
  ⟨fun vIdx => refine_outList_eq (canonPackS2 P S) (P.pieceGroup S) (P.pieceWidth S)
      (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
      cA2 cA3 (cV vIdx),
    fun vIdx => refine_inList_eq (canonPackS2 P S) (P.pieceGroup S) (P.pieceWidth S)
      (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
      cA2 cA3 (cV vIdx),
    fun c => refine_fineSum (sh := (P.phase2 S).shape) (canonPhase3_hsum P S) cA2 cA3 c⟩

lemma canonPackSt3_step_facts (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    (∀ w, (canonPackSt3 P S lib libEq hLibOK).children w = [⟨w, rfl⟩]) ∧
    (∀ w, (canonPackSt3 P S lib libEq hLibOK).τ w = 0) ∧
    (∀ w, ((canonPackSt3 P S lib libEq hLibOK).pK w).numHid = 0 ∧
      ((canonPackSt3 P S lib libEq hLibOK).pK w).ops = []) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

lemma canonPackSt3_hCp (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    {numA2 numA3 : ℕ} (cA2 : Fin numA2 ≃ (P.phase2 S).shape.Arc)
    (cA3 : Fin numA3 ≃ P.Phase3Arc S) (v : P.Phase1Pos)
    (i0 : Fin ((canonPackSt3 P S lib libEq hLibOK).children v).length) :
    let S2 := canonPackS2 P S
    let S3 := canonPackS3 P S
    let fineList := refineFineList (sh := (P.phase2 S).shape) (canonPhase3Fine P S) cA2 cA3
    (canonPackSt3 P S lib libEq hLibOK).copies v i0 =
      ((List.finRange (S2.outDeg v)).map fun i =>
        (List.finRange (fineList (cA2.symm (S2.outSlots v i).1)).length).map fun k =>
          let c := cA2.symm (S2.outSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S2.outOff v i + finPrefixTake (fun q =>
            P.pieceWidth S (cA3 ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S3.outDeg v),
             if (S3.outSlots v j).1 = cA3 e then S3.outOff v j else 0,
           P.pieceWidth S (cA3 e))).flatten ++
      ((List.finRange (S2.inDeg v)).map fun i =>
        (List.finRange (fineList (cA2.symm (S2.inSlots v i).1)).length).map fun k =>
          let c := cA2.symm (S2.inSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S2.inOff v i + finPrefixTake (fun q =>
            P.pieceWidth S (cA3 ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S3.inDeg v),
             if (S3.inSlots v j).1 = cA3 e then S3.inOff v j else 0,
           P.pieceWidth S (cA3 e))).flatten :=
  flatStep_refine_hCp (canonPackS2 P S) (P.pieceGroup S) (P.pieceWidth S)
    (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
    (canonPhase3_hsum P S) lib libEq hLibOK cA2 cA3 v i0

end CanonPackSt3Facts

/-! ##### `canonPackSt8` (`refine`) and `canonPackSt9` (`toLane`) pure obligations -/

section CanonPackSt89Facts

variable {G : LaneBaseGraph} (P : LanePackSetup G) (hφ : P.PhiGood) (hc : P.RoleCounts)
  {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
  (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
  (S : LaneState G)
  (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)

lemma canonPackS7_nBits_eq (w : P.NewPos) :
    (canonPackS7 P Rs S ι ℓ).nBits w = (canonPackS6 P Rs S ι ℓ).nBits w :=
  padZero_nBits_eq (canonPackS6 P Rs S ι ℓ) (P.PadZ ℓ) (fun z => (z.1.1, z.2))
    (fun z => (canonTagShift P z.1.1, z.2))
    (canonPackPadOutList P ℓ) (canonPackPadOutList_nodup P ℓ) (canonPackPadOutList_mem P ℓ)
    (canonPackPadInList P ℓ) (canonPackPadInList_nodup P ℓ) (canonPackPadInList_mem P ℓ) w

lemma canonPackS8_nBits_eq (w : P.NewPos) :
    (canonPackS8 P hφ hc Rs S ι ℓ).nBits w = (canonPackS7 P Rs S ι ℓ).nBits w :=
  refine_nBits_eq (canonPackS7 P Rs S ι ℓ)
    (canonPackArc P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (canonPackWidth P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (canonPhase5Fine P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (canonPhase5Fine_nodup P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (canonPhase5Fine_mem P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (canonPhase5_hsum P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) w

lemma canonPackS8_deg_eq (w : P.NewPos) :
    (canonPackS8 P hφ hc Rs S ι ℓ).outDeg w = lanePackDPrime P.m ∧
      (canonPackS8 P hφ hc Rs S ι ℓ).inDeg w = lanePackDPrime P.m :=
  let Rz := fun a => (Rs a).toOuterWireRealization
  ⟨toLane_outDeg_eq_old (canonPackS8 P hφ hc Rs S ι ℓ) (canonPackedGraph P hφ hc ℓ)
      (Equiv.refl _) (Equiv.refl _) (canonPhase5_src P Rz hφ hc S ι ℓ) w,
    toLane_inDeg_eq_old (canonPackS8 P hφ hc Rs S ι ℓ) (canonPackedGraph P hφ hc ℓ)
      (Equiv.refl _) (Equiv.refl _) (canonPhase5_dst P Rz hφ hc S ι ℓ) w⟩

lemma canonPackSt9_nBits_eq (w : (canonPackedGraph P hφ hc ℓ).Pos) :
    let Rz := fun a => (Rs a).toOuterWireRealization
    (laneCanonSlots (canonPackedGraph P hφ hc ℓ) (canonPackWidth P Rz hφ hc S ι ℓ)).nBits w =
      (canonPackS8 P hφ hc Rs S ι ℓ).nBits w :=
  let Rz := fun a => (Rs a).toOuterWireRealization
  toLane_nBits_eq (canonPackS8 P hφ hc Rs S ι ℓ) (canonPackedGraph P hφ hc ℓ)
    (Equiv.refl _) (Equiv.refl _) (canonPhase5_src P Rz hφ hc S ι ℓ)
    (canonPhase5_dst P Rz hφ hc S ι ℓ) w

lemma canonPackSt8_refineFineList_length_le {numA7 numA8 : ℕ}
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc) (c : Fin numA7) :
    let Rz := fun a => (Rs a).toOuterWireRealization
    (refineFineList (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8 c).length ≤ lanePackDPrime P.m :=
  (refineFineList_length
      (sh := (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape)
      _ cA7 cA8 c).trans_le
    (canonPhase5Fine_length_le P (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ (cA7 c))

/-- `hOutList`/`hInList`/`hFineSum` obligations of `evalMemStmt_hBuildRefine` for `canonPackSt8`. -/
lemma canonPackSt8_refine_obligations {numV numA7 numA8 : ℕ}
    (cV : Fin numV ≃ P.NewPos)
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc) :
    let Rz := fun a => (Rs a).toOuterWireRealization
    let S7 := canonPackS7 P Rs S ι ℓ
    let S8 := canonPackS8 P hφ hc Rs S ι ℓ
    let fineList := refineFineList (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    (∀ vIdx : Fin numV,
      (List.finRange (S8.outDeg (cV vIdx))).map
          (fun j => (cA8.symm (S8.outSlots (cV vIdx) j).1).val) =
      ((List.finRange (S7.outDeg (cV vIdx))).map fun i =>
        (fineList (cA7.symm (S7.outSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ vIdx : Fin numV,
      (List.finRange (S8.inDeg (cV vIdx))).map
          (fun j => (cA8.symm (S8.inSlots (cV vIdx) j).1).val) =
      ((List.finRange (S7.inDeg (cV vIdx))).map fun i =>
        (fineList (cA7.symm (S7.inSlots (cV vIdx) i).1)).map (·.val)).flatten) ∧
    (∀ c : Fin numA7, ∑ k : Fin (fineList c).length,
      canonPackWidth P Rz hφ hc S ι ℓ (cA8 ((fineList c)[k.val]'k.isLt)) =
        (canonPhase4Pad P Rz S ι ℓ).b (cA7 c)) :=
  let Rz := fun a => (Rs a).toOuterWireRealization
  ⟨fun vIdx => refine_outList_eq (canonPackS7 P Rs S ι ℓ) (canonPackArc P Rz hφ hc S ι ℓ)
      (canonPackWidth P Rz hφ hc S ι ℓ) (canonPhase5Fine P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ) (canonPhase5Fine_mem P Rz hφ hc S ι ℓ)
      cA7 cA8 (cV vIdx),
    fun vIdx => refine_inList_eq (canonPackS7 P Rs S ι ℓ) (canonPackArc P Rz hφ hc S ι ℓ)
      (canonPackWidth P Rz hφ hc S ι ℓ) (canonPhase5Fine P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ) (canonPhase5Fine_mem P Rz hφ hc S ι ℓ)
      cA7 cA8 (cV vIdx),
    fun c => refine_fineSum (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      (canonPhase5_hsum P Rz hφ hc S ι ℓ) cA7 cA8 c⟩

lemma canonPackSt8_step_facts (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    (∀ w, (canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).children w = [⟨w, rfl⟩]) ∧
    (∀ w, (canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).τ w = 0) ∧
    (∀ w, ((canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).pK w).numHid = 0 ∧
      ((canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).pK w).ops = []) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

lemma canonPackSt8_hCp (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    {numA7 numA8 : ℕ}
    (cA7 : Fin numA7 ≃ (canonPhase4Pad P (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Arc)
    (cA8 : Fin numA8 ≃ (canonPackedGraph P hφ hc ℓ).Arc) (v : P.NewPos)
    (i0 : Fin ((canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).children v).length) :
    let Rz := fun a => (Rs a).toOuterWireRealization
    let S7 := canonPackS7 P Rs S ι ℓ
    let S8 := canonPackS8 P hφ hc Rs S ι ℓ
    let fineList := refineFineList (sh := (canonPhase4Pad P Rz S ι ℓ).shape)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) cA7 cA8
    (canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK).copies v i0 =
      ((List.finRange (S7.outDeg v)).map fun i =>
        (List.finRange (fineList (cA7.symm (S7.outSlots v i).1)).length).map fun k =>
          let c := cA7.symm (S7.outSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S7.outOff v i + finPrefixTake (fun q =>
            canonPackWidth P Rz hφ hc S ι ℓ (cA8 ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S8.outDeg v),
             if (S8.outSlots v j).1 = cA8 e then S8.outOff v j else 0,
           canonPackWidth P Rz hφ hc S ι ℓ (cA8 e))).flatten ++
      ((List.finRange (S7.inDeg v)).map fun i =>
        (List.finRange (fineList (cA7.symm (S7.inSlots v i).1)).length).map fun k =>
          let c := cA7.symm (S7.inSlots v i).1
          let e := (fineList c)[k.val]'k.isLt
          (S7.inOff v i + finPrefixTake (fun q =>
            canonPackWidth P Rz hφ hc S ι ℓ (cA8 ((fineList c)[q.val]'q.isLt))) k.val,
           ∑ j : Fin (S8.inDeg v),
             if (S8.inSlots v j).1 = cA8 e then S8.inOff v j else 0,
           canonPackWidth P Rz hφ hc S ι ℓ (cA8 e))).flatten :=
  let Rz := fun a => (Rs a).toOuterWireRealization
  flatStep_refine_hCp (canonPackS7 P Rs S ι ℓ) (canonPackArc P Rz hφ hc S ι ℓ)
    (canonPackWidth P Rz hφ hc S ι ℓ) (canonPhase5Fine P Rz hφ hc S ι ℓ)
    (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ) (canonPhase5Fine_mem P Rz hφ hc S ι ℓ)
    (canonPhase5_hsum P Rz hφ hc S ι ℓ) lib libEq hLibOK cA7 cA8 v i0

end CanonPackSt89Facts

lemma canonPackSt9_oldV_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (k : Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ (canonPackedGraph P hφ hc ℓ).L)) :
    ((packNewPosEquiv P eX).symm
      (lanePosEquiv (canonPackCfg P eX hφ hc ℓ) k)).val = k.val :=
  congrArg Fin.val ((packNewPosEquiv P eX).symm_apply_apply k)

lemma canonPackSt9_arcSrc_val {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (hφ : P.PhiGood) (hc : P.RoleCounts) (ℓ : Bool)
    (e : Fin (nX * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackDPrime P.m)) :
    let cf' := canonPackCfg P eX hφ hc ℓ
    let cA' := packPackedArcEquiv P eX hφ hc ℓ
    ((lanePosEquiv cf').symm (cf'.G.arcSrc (cA' e))).val = e.val / lanePackDPrime P.m ∧
      (cA' e).1.2.val = e.val % lanePackDPrime P.m :=
  ⟨laneArcEquiv_src_div (canonPackCfg P eX hφ hc ℓ) (packDPrime_pos P.m) e,
    laneArcEquiv_slot_mod (canonPackCfg P eX hφ hc ℓ) (packDPrime_pos P.m) e⟩

lemma canonPack_padZ_finRange_length {G : LaneBaseGraph} (P : LanePackSetup G) {nX : ℕ}
    (eX : Fin nX ≃ G.X) (ℓ : Bool) :
    (List.finRange (nX * lanePackJ (2 ^ P.m) * P.padCount ℓ * 2 ^ P.L')).length =
      Fintype.card (P.PadZ ℓ) := by
  rw [List.length_finRange, packPadZ_card P eX ℓ]

end CanonPackPure

end Superlinear.CompressionBridge
