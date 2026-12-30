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

public import Superlinear.CompressionBridge.CircuitToRAMDiag
public import Superlinear.CompressionBridge.CompressionDiagFlat
public import Superlinear.CompressionBridge.LaneSymChain
public import Superlinear.GeometryBridge.GeometryAssembly

/-!
# Compression-to-Diag `MemStmt` Core, Static Tables, and `S1` Predicates (`§4B.0–§4B.2a`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ### §4B.0–§4B.2a: `MemStmt` Helpers, Static Tables, and `S1` Predicates -/

section MemStmtDiag

/-! #### §4B.0 Pointwise Ops Bound, Tight `Q_k` Bridge, and Schedule Margins -/

lemma applyFlatStep_ops_ptw_le {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    (St : FlatStep D S S' lib libEq)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (C : CanonSymFactors S F lib)
    {Fst Kops Lμ M0 : ℕ}
    (hCh : ∀ w, (St.children w).length ≤ Fst)
    (hK : ∀ w, (St.pK w).ops.length ≤ Kops)
    (hCp : ∀ w i, (St.copies w i).length ≤ Lμ)
    (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : sh'.Pos) :
    ((applyFlatStep St heqLib hLibOK C).p w).ops.length ≤ Kops + Fst * Lμ + Fst * M0 := by
  rw [applyFlatStep_ops_length]
  have hsum : (∑ i : Fin (St.children w).length,
      ((St.copies w i).length +
        (C.p (((St.children w)[i]'i.isLt).1)).ops.length)) ≤
      Fst * (Lμ + M0) := by
    calc (∑ i : Fin (St.children w).length,
          ((St.copies w i).length +
            (C.p (((St.children w)[i]'i.isLt).1)).ops.length))
        ≤ ∑ _i : Fin (St.children w).length, (Lμ + M0) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add (hCp w i) (hC _)
      _ = (St.children w).length * (Lμ + M0) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ Fst * (Lμ + M0) := Nat.mul_le_mul_right _ (hCh w)
  have hk := hK w
  have hm : Fst * (Lμ + M0) = Fst * Lμ + Fst * M0 := Nat.mul_add Fst Lμ M0
  omega

lemma flatStepBound_ops_ptw_le {sh sh' : FGShape} {D : LocalData sh sh'}
    {S : CanonSlots sh} {S' : CanonSlots sh'} {lib : List TermCircuit} {libEq : ℕ}
    {St : FlatStep D S S' lib libEq} {Fst Kops Lμ Hst Mst Ast : ℕ}
    (B : FlatStepBound St Fst Kops Lμ Hst Mst Ast)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib []) {F : sh.Factors} (C : CanonSymFactors S F lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) (w : sh'.Pos) :
    ((applyFlatStep St heqLib hLibOK C).p w).ops.length ≤ Kops + Fst * Lμ + Fst * M0 :=
  applyFlatStep_ops_ptw_le St heqLib hLibOK C B.children_le B.pK_ops_le B.copies_le hC w

lemma pairedInitProgAt_ops_length_le (M w eBeta eHigh eu A L : ℕ) (hL : 1 ≤ L)
    (hfit : (4 + A) * w +
      4 * L * 2 ^ eu * (31 + 5 * Compression.bitonicLayerCount L) * w ≤ M / 2)
    (C : ModelTransfer.B2Circuit (M / 2)) (Dc : Fin (2 ^ (eBeta + eHigh) * A) → ℕ)
    (pos : (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C).Pos)
    (off : SlotOffsets (pairedLaneBaseGraph eBeta eHigh eu w A L hL hfit C)
      (pairedInitWidths eBeta eHigh eu w A L hL hfit C) pos) :
    (pairedInitProgAt M w eBeta eHigh eu A L hL hfit C Dc pos off).ops.length ≤
      max (2 * eBeta + 2) (2 ^ eBeta) :=
  (pairedInitProgAt_wf_ok M w eBeta eHigh eu A L hL hfit C Dc pos off).2.2.2.2.2

/-- Prefix-lift `CanonSymFactors` over `lib₀` into a larger empty-trie library `lib`. -/
noncomputable def CanonSymFactors.liftLibPrefix {sh : FGShape} {S : CanonSlots sh} {F : sh.Factors}
    {lib₀ lib : List TermCircuit} (C : CanonSymFactors S F lib₀)
    (hlt : LibTrieOK lib []) (hsub : ∀ i (hi : i < lib₀.length), lib[i]? = some lib₀[i]) :
    CanonSymFactors S F lib where
  p w := (C.p w).shiftLib lib [] 0 0
  lib_eq _ := SymbolicTermProg.shiftLib_lib _ _ _ _ _
  trie_eq _ := SymbolicTermProg.shiftLib_trie _ _ _ _ _
  wf w := (C.p w).shiftLib_wellFormed lib [] 0 0 hlt
    (fun i hi => by
      have hi' : i < lib₀.length := (C.lib_eq w).symm ▸ hi
      simpa [C.lib_eq w] using hsub i hi')
    (fun i hi => by simp [C.trie_eq w] at hi) (C.wf w)
  isAnd w op hop := by
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop
    obtain ⟨op0, hop0, rfl⟩ := hop
    exact (SymOp.shiftLib_isAnd 0 0 op0).mpr (C.isAnd w op0 hop0)
  numIn w := (SymbolicTermProg.shiftLib_numIn _ _ _ _ _).trans (C.numIn w)
  parity w x y := by
    have hsh := SymbolicTermProg.shiftLib_parity lib [] 0 0 (C.p w)
      (fun i hi => by
        have hi' : i < lib₀.length := (C.lib_eq w).symm ▸ hi
        simpa [C.lib_eq w] using hsub i hi')
      (fun i hi => by simp [C.trie_eq w] at hi) (C.wf w)
      (S.enc w (x, y) ∘ Fin.cast (C.numIn w))
    exact hsh.trans (C.parity w x y)

lemma CanonSymFactors.liftLibPrefix_ops_length {sh : FGShape} {S : CanonSlots sh}
    {F : sh.Factors} {lib₀ lib : List TermCircuit} (C : CanonSymFactors S F lib₀)
    (hlt : LibTrieOK lib []) (hsub : ∀ i (hi : i < lib₀.length), lib[i]? = some lib₀[i])
    (w : sh.Pos) :
    ((C.liftLibPrefix hlt hsub).p w).ops.length = (C.p w).ops.length := by
  simp [CanonSymFactors.liftLibPrefix, SymbolicTermProg.shiftLib]

lemma CanonSymFactors.liftLibPrefix_numHid {sh : FGShape} {S : CanonSlots sh}
    {F : sh.Factors} {lib₀ lib : List TermCircuit} (C : CanonSymFactors S F lib₀)
    (hlt : LibTrieOK lib []) (hsub : ∀ i (hi : i < lib₀.length), lib[i]? = some lib₀[i])
    (w : sh.Pos) :
    ((C.liftLibPrefix hlt hsub).p w).numHid = (C.p w).numHid := rfl

lemma CanonSymFactors.liftLibPrefix_maxCount {sh : FGShape} {S : CanonSlots sh}
    {F : sh.Factors} {lib₀ lib : List TermCircuit} (C : CanonSymFactors S F lib₀)
    (hlt : LibTrieOK lib []) (hsub : ∀ i (hi : i < lib₀.length), lib[i]? = some lib₀[i])
    (w : sh.Pos) :
    ((C.liftLibPrefix hlt hsub).p w).maxCount = (C.p w).maxCount :=
  SymbolicTermProg.shiftLib_maxCount _ _ _ _ _

lemma CanonSymFactors.liftLibPrefix_argsLen {sh : FGShape} {S : CanonSlots sh}
    {F : sh.Factors} {lib₀ lib : List TermCircuit} (C : CanonSymFactors S F lib₀)
    (hlt : LibTrieOK lib []) (hsub : ∀ i (hi : i < lib₀.length), lib[i]? = some lib₀[i])
    (w : sh.Pos) :
    ∀ op ∈ ((C.liftLibPrefix hlt hsub).p w).ops,
      ∃ op0 ∈ (C.p w).ops, op.argsLen = op0.argsLen := by
  intro op hop
  simp only [CanonSymFactors.liftLibPrefix, SymbolicTermProg.shiftLib, List.mem_map] at hop
  obtain ⟨op0, hop0, rfl⟩ := hop
  exact ⟨op0, hop0, SymOp.shiftLib_argsLen 0 0 op0⟩

lemma canonRaiseFine_length_le (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (c : cf.G.Arc) :
    (canonRaiseFine cf m n L hmn hd hL c).length ≤ 2 ^ (n - m) := by
  unfold canonRaiseFine
  simp [List.length_map, List.length_finRange]

lemma canonRaiseSymStep_ops_ptw_le (m n L : ℕ) (hmn : m ≤ n)
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 fun b => b 0 == b 1))
    (hLibOK : LibTrieOK lib [])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ m ∧ cf.G.L = L) (b : cf.G.Arc → ℕ)
    (ι : (canonRaiseStep m n L hmn).Idx cf h b) {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonRaiseStep m n L hmn).next cf h b ι).G.Pos) :
    (((canonRaiseSymStep m n L hmn lib libEq heqLib hLibOK).compile
      cf h b ι C).p w).ops.length ≤ 4 * 2 ^ n + M0 := by
  let S0 := laneCanonSlots cf.G b
  let G' := canonRaiseGraph cf m n L hmn h.1 h.2
  let old := canonRaiseOld cf m n L hmn h.1 h.2
  let b' := canonRaiseWidth cf m n L hmn h.1 h.2 b
  let fine := canonRaiseFine cf m n L hmn h.1 h.2
  let St1 := flatStep_refine S0 old b' fine
    (canonRaiseFine_nodup cf m n L hmn h.1 h.2)
    (canonRaiseFine_mem cf m n L hmn h.1 h.2)
    (canonRaise_hsum cf m n L hmn h.1 h.2 b) lib libEq hLibOK
  let S1 := S0.refine old b' fine
    (canonRaiseFine_nodup cf m n L hmn h.1 h.2)
    (canonRaiseFine_mem cf m n L hmn h.1 h.2)
  let St2 := flatStep_toLane S1 G' (canonRaisePosEquiv cf m n L hmn h.1 h.2)
    (Equiv.refl G'.Arc) (canonRaise_hsrc cf m n L hmn h.1 h.2 b)
    (canonRaise_hdst cf m n L hmn h.1 h.2 b) lib libEq hLibOK
  let W0 := maxWidth b
  let W1 := Finset.univ.sup (fun e : G'.Arc => b' e)
  have hb0 : ∀ e, (laneShape cf.G b).b e ≤ W0 := fun e =>
    Finset.le_sup (f := b) (Finset.mem_univ e)
  have hb1 : ∀ e, ((laneShape cf.G b).refineShape old b').b e ≤ W1 := fun e =>
    Finset.le_sup (f := b') (Finset.mem_univ e)
  have hd0_out : ∀ v, S0.outDeg v ≤ 2 ^ m := fun _ => by
    dsimp only [S0, laneCanonSlots]; exact le_of_eq h.1
  have hd0_in : ∀ v, S0.inDeg v ≤ 2 ^ m := fun _ => by
    dsimp only [S0, laneCanonSlots]; exact le_of_eq h.1
  have hk : ∀ c, (fine c).length ≤ 2 ^ (n - m) :=
    fun c => canonRaiseFine_length_le cf m n L hmn h.1 h.2 c
  have B1 := flatStepBound_refine S0 old b' fine
    (canonRaiseFine_nodup cf m n L hmn h.1 h.2)
    (canonRaiseFine_mem cf m n L hmn h.1 h.2)
    (canonRaise_hsum cf m n L hmn h.1 h.2 b) lib libEq hLibOK
    hd0_out hd0_in hk hb1
  have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hd1_out : ∀ v, S1.outDeg v ≤ 2 ^ n := fun v =>
    (S0.refine_outDeg_le old b' fine
      (canonRaiseFine_nodup cf m n L hmn h.1 h.2)
      (canonRaiseFine_mem cf m n L hmn h.1 h.2) hd0_out hk v).trans_eq hpow
  have hd1_in : ∀ v, S1.inDeg v ≤ 2 ^ n := fun v =>
    (S0.refine_inDeg_le old b' fine
      (canonRaiseFine_nodup cf m n L hmn h.1 h.2)
      (canonRaiseFine_mem cf m n L hmn h.1 h.2) hd0_in hk v).trans_eq hpow
  have B2 := flatStepBound_toLane S1 G' (canonRaisePosEquiv cf m n L hmn h.1 h.2)
    (Equiv.refl G'.Arc) (canonRaise_hsrc cf m n L hmn h.1 h.2 b)
    (canonRaise_hdst cf m n L hmn h.1 h.2 b) lib libEq hLibOK
    hd1_out hd1_in hb1
  have hC1 : ∀ v, ((applyFlatStep St1 heqLib hLibOK C).p v).ops.length ≤
      2 * 2 ^ n + M0 := by
    intro v
    have hstep := flatStepBound_ops_ptw_le B1 heqLib hLibOK C hC v
    rw [zero_add, one_mul, one_mul, show (2 ^ m + 2 ^ m) * 2 ^ (n - m) = 2 * 2 ^ n by
      calc (2 ^ m + 2 ^ m) * 2 ^ (n - m) = 2 * (2 ^ m * 2 ^ (n - m)) := by ring
        _ = 2 * 2 ^ n := by rw [hpow]] at hstep
    exact hstep
  have hC2 := flatStepBound_ops_ptw_le B2 heqLib hLibOK
    (applyFlatStep St1 heqLib hLibOK C) hC1 w
  rw [zero_add, one_mul, one_mul] at hC2
  calc (((canonRaiseSymStep m n L hmn lib libEq heqLib hLibOK).compile cf h b ι C).p w).ops.length
      = ((applyFlatStep St2 heqLib hLibOK (applyFlatStep St1 heqLib hLibOK C)).p w).ops.length :=
        rfl
    _ ≤ 2 ^ n + 2 ^ n + (2 * 2 ^ n + M0) := hC2
    _ = 4 * 2 ^ n + M0 := by ring

lemma canonPtwRest_deg4_sliceLen_le (D : ℕ) (Dg : Deg4Graph D) (hD : 0 < D)
    (v₀ : (deg4_matrix_net Dg hD).V) :
    (incDemSrc (deg4_matrix_net Dg hD) v₀).length +
      (incDemDst (deg4_matrix_net Dg hD) v₀).length +
      (incSupSrc (deg4_matrix_net Dg hD) v₀).length +
      (incSupDst (deg4_matrix_net Dg hD) v₀).length ≤ 10 * D ^ 2 := by
  have hDS : (incDemSrc (deg4_matrix_net Dg hD) v₀).length ≤ D := by
    rw [incDemSrc, Finset.length_toList]
    let v0 : Fin D := v₀
    change (Finset.univ.filter fun p : Fin D × Fin D => p.1 = v0).card ≤ D
    have hle : (Finset.univ.filter fun p : Fin D × Fin D => p.1 = v0) ⊆
        (Finset.univ : Finset (Fin D)).image (fun j => (v0, j)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext hp.symm rfl⟩
    exact (Finset.card_le_card hle).trans
      ((Finset.card_image_le).trans (by simp))
  have hDD : (incDemDst (deg4_matrix_net Dg hD) v₀).length ≤ D := by
    rw [incDemDst, Finset.length_toList]
    let v0 : Fin D := v₀
    change (Finset.univ.filter fun p : Fin D × Fin D => p.2 = v0).card ≤ D
    have hle : (Finset.univ.filter fun p : Fin D × Fin D => p.2 = v0) ⊆
        (Finset.univ : Finset (Fin D)).image (fun i => (i, v0)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩
    exact (Finset.card_le_card hle).trans
      ((Finset.card_image_le).trans (by simp))
  have hSS : (incSupSrc (deg4_matrix_net Dg hD) v₀).length ≤ 4 * D := by
    rw [incSupSrc, Finset.length_toList]
    have hcard : (Finset.univ.filter fun e : (deg4_matrix_net Dg hD).E =>
        (deg4_matrix_net Dg hD).supSrc e = v₀).card ≤
        Fintype.card (Fin D × Fin 4) := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1.2.1, e.1.2.2))
        (fun _ _ => Finset.mem_univ _) (fun e₁ he₁ e₂ he₂ heq => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext
      exact Prod.ext (by exact he₁.trans he₂.symm) heq
    exact hcard.trans (by simp [mul_comm])
  have hSD : (incSupDst (deg4_matrix_net Dg hD) v₀).length ≤ 4 * D := by
    rw [incSupDst, Finset.length_toList]
    have hcard : (Finset.univ.filter fun e : (deg4_matrix_net Dg hD).E =>
        (deg4_matrix_net Dg hD).supDst e = v₀).card ≤
        Fintype.card (Fin D × Fin 4) := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1.1, e.1.2.2))
        (fun _ _ => Finset.mem_univ _) (fun e₁ he₁ e₂ he₂ heq => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      dsimp only at heq
      have hfst : e₁.1.1 = e₂.1.1 := (Prod.mk.inj heq).1
      have hsnd : e₁.1.2.2 = e₂.1.2.2 := (Prod.mk.inj heq).2
      apply Subtype.ext
      exact Prod.ext hfst (Prod.ext (he₁.trans he₂.symm) hsnd)
    exact hcard.trans (by simp [mul_comm])
  have hD_le : D ≤ D ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left D hD
  omega

noncomputable def flatStep_subst_of_eq {sh : FGShape} (S : CanonSlots sh)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : Γ → WireNetworkSpec}
    {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ} {Csym : ℕ}
    {libSub : List TermCircuit} {trieSub : List PrefixTrieNode}
    (Rs : ∀ γ, SymOuterWireRealization (N γ) (a γ) H' C₀ Csym libSub trieSub)
    (htrie : ∀ γ v₀ ιγ, ((Rs γ).Kprog ιγ v₀).trie = [])
    (Rz_tgt : ∀ γ, OuterWireRealization (N γ) (a γ) H' C₀)
    (hEq : (fun γ => (Rs γ).toOuterWireRealization) = Rz_tgt)
    (P : FGState.DemandPlacement sh.dummy (familyLocal Rz_tgt))
    (ι : (familyLocal Rz_tgt).Idx)
    (supOut : ∀ p, List {e : Σ γ, (N γ).E // P.site ⟨e.1, (N e.1).supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ γ, (N γ).E // P.site ⟨e.1, (N e.1).supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ γ, (N γ).I // P.site ⟨i.1, (N i.1).demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ γ, (N γ).I // P.site ⟨i.1, (N i.1).demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ γ, (N γ).V // P.site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p)
    (lib : List TermCircuit) (libEq libOff : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibSub : ∀ i (hi : i < libSub.length), lib[libOff + i]? = some (libSub[i]'hi)) :
    FlatStep (sh.substLocal P ι) S
      (S.subst P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem) lib libEq := by
  cases hEq
  exact flatStep_subst S Rs htrie P ι supOut supOut_nd supOut_mem supIn supIn_nd supIn_mem
    demU demU_nd demU_mem demW demW_nd demW_mem sites sites_nd sites_mem
    lib libEq libOff heqLib hLibOK hLibSub

lemma flatStepBound_subst_of_eq {sh : FGShape} (S : CanonSlots sh)
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : Γ → WireNetworkSpec}
    {a : (γ : Γ) → (N γ).I → ℕ} {H' C₀ : ℝ} {Csym : ℕ}
    {libSub : List TermCircuit} {trieSub : List PrefixTrieNode}
    (Rs : ∀ γ, SymOuterWireRealization (N γ) (a γ) H' C₀ Csym libSub trieSub)
    (htrie : ∀ γ v₀ ιγ, ((Rs γ).Kprog ιγ v₀).trie = [])
    (Rz_tgt : ∀ γ, OuterWireRealization (N γ) (a γ) H' C₀)
    (hEq : (fun γ => (Rs γ).toOuterWireRealization) = Rz_tgt)
    (P : FGState.DemandPlacement sh.dummy (familyLocal Rz_tgt))
    (ι : (familyLocal Rz_tgt).Idx)
    (supOut : ∀ p, List {e : Σ γ, (N γ).E // P.site ⟨e.1, (N e.1).supSrc e.2⟩ = p})
    (supOut_nd : ∀ p, (supOut p).Nodup) (supOut_mem : ∀ p e, e ∈ supOut p)
    (supIn : ∀ p, List {e : Σ γ, (N γ).E // P.site ⟨e.1, (N e.1).supDst e.2⟩ = p})
    (supIn_nd : ∀ p, (supIn p).Nodup) (supIn_mem : ∀ p e, e ∈ supIn p)
    (demU : ∀ p, List {i : Σ γ, (N γ).I // P.site ⟨i.1, (N i.1).demSrc i.2⟩ = p})
    (demU_nd : ∀ p, (demU p).Nodup) (demU_mem : ∀ p i, i ∈ demU p)
    (demW : ∀ p, List {i : Σ γ, (N γ).I // P.site ⟨i.1, (N i.1).demDst i.2⟩ = p})
    (demW_nd : ∀ p, (demW p).Nodup) (demW_mem : ∀ p i, i ∈ demW p)
    (sites : ∀ p, List {v : Σ γ, (N γ).V // P.site v = p})
    (sites_nd : ∀ p, (sites p).Nodup) (sites_mem : ∀ p v, v ∈ sites p)
    (lib : List TermCircuit) (libEq libOff : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibSub : ∀ i (hi : i < libSub.length), lib[libOff + i]? = some (libSub[i]'hi))
    {S_cnt D_u D_w D_out D_in L_sl M_dem W_sup W_old : ℕ}
    (hSit : ∀ p, (sites p).length ≤ S_cnt)
    (hDemU : ∀ p, (demU p).length ≤ D_u)
    (hDemW : ∀ p, (demW p).length ≤ D_w)
    (hOutS : ∀ p, S.outDeg p ≤ D_out)
    (hInS : ∀ p, S.inDeg p ≤ D_in)
    (hSl : ∀ p (v : {v : (familyLocal Rz_tgt).V // P.site v = p}),
      (incDemSrc (N v.1.1) v.1.2).length + (incDemDst (N v.1.1) v.1.2).length +
        (incSupSrc (N v.1.1) v.1.2).length + (incSupDst (N v.1.1) v.1.2).length ≤ L_sl)
    (hDem : ∀ γ, maxDem (N γ) (a γ) ≤ M_dem)
    (hSup : ∀ γ e, (ι γ).1.1 + (ι γ).1.2 e ≤ W_sup)
    (hOld : ∀ e, sh.b e ≤ W_old) :
    FlatStepBound
      (flatStep_subst_of_eq S Rs htrie Rz_tgt hEq P ι supOut supOut_nd supOut_mem
        supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
        sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibSub)
      1 (S_cnt * (L_sl + Csym)) (D_out + D_in)
      ((D_u + D_w) * M_dem +
        S_cnt * (L_sl * max M_dem W_sup +
          Csym * (M_dem + 1) ^ 2 * (Nat.clog 2 (M_dem + 2) + 2)))
      (max (max (max M_dem W_sup) W_old)
        (Csym * (M_dem + 1) ^ 2 * (Nat.clog 2 (M_dem + 2) + 2)))
      (max 2 Csym) := by
  cases hEq
  exact flatStepBound_subst S Rs htrie P ι supOut supOut_nd supOut_mem
    supIn supIn_nd supIn_mem demU demU_nd demU_mem demW demW_nd demW_mem
    sites sites_nd sites_mem lib libEq libOff heqLib hLibOK hLibSub
    hSit hDemU hDemW hOutS hInS hSl hDem hSup hOld

private lemma congrFactors_p_ops_le {sh : FGShape} {S : CanonSlots sh}
    {F F' : sh.Factors} {lib : List TermCircuit}
    {hF : F = F'} {C : CanonSymFactors S F lib} {w : sh.Pos} {n : ℕ}
    (h : (C.p w).ops.length ≤ n) : ((C.congrFactors hF).p w).ops.length ≤ n :=
  h

private lemma congrFactors_p_sum_ops_le {sh : FGShape} {S : CanonSlots sh}
    {F F' : sh.Factors} {lib : List TermCircuit}
    {hF : F = F'} {C : CanonSymFactors S F lib} {n : ℕ}
    (h : ∑ w, (C.p w).ops.length ≤ n) : ∑ w, ((C.congrFactors hF).p w).ops.length ≤ n :=
  h

private lemma congrFactors_p_numHid_le {sh : FGShape} {S : CanonSlots sh}
    {F F' : sh.Factors} {lib : List TermCircuit}
    {hF : F = F'} {C : CanonSymFactors S F lib} {w : sh.Pos} {n : ℕ}
    (h : (C.p w).numHid ≤ n) : ((C.congrFactors hF).p w).numHid ≤ n :=
  h

private lemma congrFactors_p_maxCount_le {sh : FGShape} {S : CanonSlots sh}
    {F F' : sh.Factors} {lib : List TermCircuit}
    {hF : F = F'} {C : CanonSymFactors S F lib} {w : sh.Pos} {n : ℕ}
    (h : (C.p w).maxCount ≤ n) : ((C.congrFactors hF).p w).maxCount ≤ n :=
  h

private lemma congrFactors_p_argsLen {sh : FGShape} {S : CanonSlots sh}
    {F F' : sh.Factors} {lib : List TermCircuit}
    {hF : F = F'} {C : CanonSymFactors S F lib} {w : sh.Pos} {op : SymOp}
    (h : op ∈ ((C.congrFactors hF).p w).ops) : op ∈ (C.p w).ops :=
  h

noncomputable def canonRestPtwCh3 (R : RestorationData) :
    ∀ p : R.NPos, List {v : R.NPos // (_root_.id : R.NPos → R.NPos) v = p} :=
  fun p => [⟨p, rfl⟩]

noncomputable def canonRestPtwRsT {cf : CanonCfg} {n L' : ℕ} (hn : 2 ≤ n)
    {Dg : Deg4Graph (2 ^ n)} (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD []) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    ∀ γ : R.TieGrp, SymOuterWireRealization (deg4_matrix_net R.Dg R.d_pos)
      (fun ih => R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2) H' C₀ Csym libD [] :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  fun γ => Rzs' fun ih => R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2

noncomputable def canonRestPtwRzT {cf : CanonCfg} {n L' : ℕ} (hn : 2 ≤ n)
    {Dg : Deg4Graph (2 ^ n)} (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ}
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    ∀ γ : R.TieGrp, OuterWireRealization (deg4_matrix_net R.Dg R.d_pos)
      (fun ih => R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2) H' C₀ :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
  fun γ => Rz' fun ih => R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2

noncomputable def canonRestPtwS1 (R : RestorationData) (b : R.G.Arc → ℕ) :=
  canonTieSlots R b

noncomputable def canonRestPtwSt1 (R : RestorationData) (b : R.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ)
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i]) :=
  canonTieFlatStep R b lib libEq libOffB hLibOK hLibB

noncomputable def canonRestPtwS2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
  (canonRestPtwS1 R b).subst (R.tiePl b Rz') ι
    (canonRestSupOut R b Rz') (canonRestSupOut_nodup R b Rz') (canonRestSupOut_mem R b Rz')
    (canonRestSupIn R b Rz') (canonRestSupIn_nodup R b Rz') (canonRestSupIn_mem R b Rz')

noncomputable def canonRestPtwSt2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
  let hEqT : (fun γ => (canonRestPtwRsT hn hd hL b Rzs' γ).toOuterWireRealization) =
      canonRestPtwRzT hn hd hL b Rz := funext fun _ => congrFun hEq _
  flatStep_subst_of_eq (canonRestPtwS1 R b) (canonRestPtwRsT hn hd hL b Rzs')
    (fun _ v₀ ιγ => hRzT _ v₀ ιγ) (canonRestPtwRzT hn hd hL b Rz) hEqT
    (R.tiePl b Rz') ι
    (canonRestSupOut R b Rz') (canonRestSupOut_nodup R b Rz') (canonRestSupOut_mem R b Rz')
    (canonRestSupIn R b Rz') (canonRestSupIn_nodup R b Rz') (canonRestSupIn_mem R b Rz')
    (canonRestDemU R b Rz') (canonRestDemU_nodup R b Rz') (canonRestDemU_mem R b Rz')
    (canonRestDemW R b Rz') (canonRestDemW_nodup R b Rz') (canonRestDemW_mem R b Rz')
    (canonRestSites R b Rz') (canonRestSites_nodup R b Rz') (canonRestSites_mem R b Rz')
    lib libEq libOffD heqLib hLibOK hLibD

noncomputable def canonRestPtwS3 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  (canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).merge _root_.id (canonRestPtwCh3 R)
    (fun _ => List.nodup_singleton _) (fun _ v => List.mem_singleton.mpr (Subtype.ext v.2))

noncomputable def canonRestPtwSt3 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :=
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  flatStep_merge (canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι) _root_.id
    (canonRestPtwCh3 R)
    (fun _ => List.nodup_singleton _) (fun _ v => List.mem_singleton.mpr (Subtype.ext v.2))
    lib libEq hLibOK

noncomputable def canonRestPtwS4 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :=
  (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).padZero (CanonRestPadArc cf n L' hn Dg)
    (canonRestPadSrc cf n L' hn Dg hd hL) (canonRestPadDst cf n L' hn Dg hd hL)
    (canonRestPadOutList cf n L' hn Dg hd hL) (canonRestPadOutList_nodup cf n L' hn Dg hd hL)
    (canonRestPadOutList_mem cf n L' hn Dg hd hL)
    (canonRestPadInList cf n L' hn Dg hd hL) (canonRestPadInList_nodup cf n L' hn Dg hd hL)
    (canonRestPadInList_mem cf n L' hn Dg hd hL)

noncomputable def canonRestPtwSt4 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :=
  flatStep_padZero (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι)
    (CanonRestPadArc cf n L' hn Dg)
    (canonRestPadSrc cf n L' hn Dg hd hL) (canonRestPadDst cf n L' hn Dg hd hL)
    (canonRestPadOutList cf n L' hn Dg hd hL) (canonRestPadOutList_nodup cf n L' hn Dg hd hL)
    (canonRestPadOutList_mem cf n L' hn Dg hd hL)
    (canonRestPadInList cf n L' hn Dg hd hL) (canonRestPadInList_nodup cf n L' hn Dg hd hL)
    (canonRestPadInList_mem cf n L' hn Dg hd hL) lib libEq hLibOK

noncomputable def canonRestPtwSt5 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :=
  flatStep_toLane (canonRestPtwS4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι)
    (canonNewGraph cf n L' hn Dg hd hL)
    (canonRestPosEquiv cf n L' hn Dg hd hL) (canonRestArcEquiv cf n L' hn Dg hd hL b Rz ι)
    (canonRestArcEquiv_src cf n L' hn Dg hd hL b Rz ι)
    (canonRestArcEquiv_dst cf n L' hn Dg hd hL b Rz ι) lib libEq hLibOK

noncomputable def canonRestPtwC1 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) (lib : List TermCircuit) (libEq libOffB : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :=
  applyFlatStep (canonRestPtwSt1 (restData n L' hn Dg cf.G ⟨hd, hL⟩) b lib libEq libOffB
    hLibOK hLibB) heqLib hLibOK C

noncomputable def canonRestPtwC2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :=
  applyFlatStep (canonRestPtwSt2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD) heqLib hLibOK
    (canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C)

noncomputable def canonRestPtwC3 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :=
  applyFlatStep (canonRestPtwSt3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
    heqLib hLibOK
    (canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD
      heqLib hLibOK hLibB hLibD C)

noncomputable def canonRestPtwC4 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :=
  applyFlatStep (canonRestPtwSt4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
    heqLib hLibOK
    (canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD
      heqLib hLibOK hLibB hLibD C)

noncomputable def canonRestPtwC5 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :=
  applyFlatStep (canonRestPtwSt5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
    heqLib hLibOK
    (canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD
      heqLib hLibOK hLibB hLibD C)

noncomputable def canonRestCompilePtw (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :
    CanonSymFactors
      (laneCanonSlots (canonNewGraph cf n L' hn Dg hd hL)
        (canonRestoredB cf n L' hn Dg hd hL b Rz ι))
      (laneToFG (laneOfFG ((canonRestLoc cf n L' hn Dg hd hL b Rz ι).apply (laneToFG F))))
      lib :=
  (canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD
    heqLib hLibOK hLibB hLibD C).congrFactors (by
    rw [laneToFG_laneOfFG]
    exact (LocalData.apply_comp5 _ _ _ _ _ _).symm)

private lemma canonRestPtw_B1 (R : RestorationData) (b : R.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq libOffB : ℕ) (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i]) :
    FlatStepBound (canonRestPtwSt1 R b lib libEq libOffB hLibOK hLibB)
      1 (2 * R.G.d) (2 * R.G.d) 0 (maxWidth b) 2 :=
  canonTieFlatStep_bound R b lib libEq libOffB hLibOK hLibB

private lemma canonRestPtw_deg1 {n : ℕ} (R : RestorationData) (hd : R.G.d = 2 ^ n)
    (b : R.G.Arc → ℕ) :
    (∀ p, (canonRestPtwS1 R b).outDeg p ≤ 1 + 2 * 2 ^ n) ∧
    (∀ p, (canonRestPtwS1 R b).inDeg p ≤ 1 + 2 * 2 ^ n) :=
  ⟨fun _ => by simp [canonRestPtwS1, canonTieSlots, hd],
   fun _ => by simp [canonRestPtwS1, canonTieSlots, hd]⟩

private lemma canonRestPtw_deg2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :
    let S2 := canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
    (∀ p, S2.outDeg p ≤ 1 + 10 * 2 ^ n) ∧ (∀ p, S2.inDeg p ≤ 1 + 10 * 2 ^ n) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
  have h1 := canonRestPtw_deg1 R (n := n) hd b
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have hs := (canonRestSupOut_length_le R b Rz' p).trans (by rw [show R.G.d = 2 ^ n from hd])
    have ho := (canonRestPtwS1 R b).subst_outDeg_le (R.tiePl b Rz') ι (canonRestSupOut R b Rz')
      (canonRestSupOut_nodup R b Rz') (canonRestSupOut_mem R b Rz')
      (canonRestSupIn R b Rz') (canonRestSupIn_nodup R b Rz') (canonRestSupIn_mem R b Rz') p
    exact ho.trans ((Nat.add_le_add (h1.1 p) hs).trans (le_of_eq (by ring)))
  · have hs := (canonRestSupIn_length_le R b Rz' p).trans (by rw [show R.G.d = 2 ^ n from hd])
    have hi := (canonRestPtwS1 R b).subst_inDeg_le (R.tiePl b Rz') ι (canonRestSupOut R b Rz')
      (canonRestSupOut_nodup R b Rz') (canonRestSupOut_mem R b Rz')
      (canonRestSupIn R b Rz') (canonRestSupIn_nodup R b Rz') (canonRestSupIn_mem R b Rz') p
    exact hi.trans ((Nat.add_le_add (h1.2 p) hs).trans (le_of_eq (by ring)))

private lemma canonRestPtw_deg3 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :
    let S3 := canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
    (∀ p, S3.outDeg p ≤ 1 + 10 * 2 ^ n) ∧ (∀ p, S3.inDeg p ≤ 1 + 10 * 2 ^ n) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let S2 := canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  let ch3 := canonRestPtwCh3 R
  have h2 := canonRestPtw_deg2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have hm : (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).outDeg p ≤ S2.outDeg p := by
      have h := S2.merge_outDeg_le _root_.id ch3 (fun _ => List.nodup_singleton _)
        (fun _ v => List.mem_singleton.mpr (Subtype.ext v.2)) p
      dsimp only [canonRestPtwS3]
      simp only [ch3, canonRestPtwCh3, Fin.val_eq_zero] at h
      exact h
    exact hm.trans (h2.1 p)
  · have hm : (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).inDeg p ≤ S2.inDeg p := by
      have h := S2.merge_inDeg_le _root_.id ch3 (fun _ => List.nodup_singleton _)
        (fun _ v => List.mem_singleton.mpr (Subtype.ext v.2)) p
      dsimp only [canonRestPtwS3]
      simp only [ch3, canonRestPtwCh3, Fin.val_eq_zero] at h
      exact h
    exact hm.trans (h2.2 p)

private lemma canonRestPtw_deg4 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :
    let S4 := canonRestPtwS4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
    (∀ p, S4.outDeg p ≤ 1 + 73 * 2 ^ n) ∧ (∀ p, S4.inDeg p ≤ 1 + 73 * 2 ^ n) := by
  have h3 := canonRestPtw_deg3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have hp := canonRestPadOutList_length_le cf n L' hn Dg hd hL p
    have ho := h3.1 p
    dsimp only [canonRestPtwS4]
    change (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).outDeg p +
      (canonRestPadOutList cf n L' hn Dg hd hL p).length ≤ _
    omega
  · have hp := canonRestPadInList_length_le cf n L' hn Dg hd hL p
    have hi := h3.2 p
    dsimp only [canonRestPtwS4]
    change (canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι).inDeg p +
      (canonRestPadInList cf n L' hn Dg hd hL p).length ≤ _
    omega

private lemma canonRestPtw_B2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :
    let W := restWidthConst n H' C₀
    FlatStepBound
      (canonRestPtwSt2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq libOffD
        heqLib hLibOK hLibD)
      1 (2 * (10 * (2 ^ n) ^ 2 + Csym)) ((1 + 2 * 2 ^ n) + (1 + 2 * 2 ^ n))
      ((2 * 2 ^ n + 2 * 2 ^ n) * maxWidth b +
        2 * (10 * (2 ^ n) ^ 2 * max (maxWidth b) (W * (maxWidth b + 1)) +
          Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)))
      (max (max (max (maxWidth b) (W * (maxWidth b + 1))) (2 ^ n * maxWidth b))
        (Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)))
      (max 2 Csym) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
  let RsT := canonRestPtwRsT hn hd hL b Rzs'
  let RzT := canonRestPtwRzT hn hd hL b Rz
  let hEqT : (fun γ => (RsT γ).toOuterWireRealization) = RzT :=
    funext fun γ => congrFun hEq _
  have h1 := canonRestPtw_deg1 R (n := n) hd b
  have hb_1 : ∀ e, (R.tieShape b).b e ≤ 2 ^ n * maxWidth b := fun e =>
    hd ▸ tieShape_b_le R b e
  have hMdem : ∀ γ : R.TieGrp,
      maxDem (deg4_matrix_net R.Dg R.d_pos)
        (fun ih => R.tieWd (RestorationData.zeroSt R b) γ ih.1 ih.2) ≤ maxWidth b :=
    fun γ => canonRest_tieWd_maxDem_le cf n L' hn Dg hd hL b γ
  have hWsup : ∀ (γ : R.TieGrp) (e : (deg4_matrix_net R.Dg R.d_pos).E),
      (ι γ).1.1 + (ι γ).1.2 e ≤ restWidthConst n H' C₀ * (maxWidth b + 1) :=
    fun γ e => canonRest_supWd_le cf n L' hn Dg hd hL b hH' hC₀ Rz ι γ e
  have hSl : ∀ p (v : {v : (familyLocal RzT).V // (R.tiePl b Rz').site v = p}),
      (incDemSrc (deg4_matrix_net R.Dg R.d_pos) v.1.2).length +
        (incDemDst (deg4_matrix_net R.Dg R.d_pos) v.1.2).length +
        (incSupSrc (deg4_matrix_net R.Dg R.d_pos) v.1.2).length +
        (incSupDst (deg4_matrix_net R.Dg R.d_pos) v.1.2).length ≤ 10 * (2 ^ n) ^ 2 :=
    fun p v =>
      (canonPtwRest_deg4_sliceLen_le _ R.Dg R.d_pos v.1.2).trans_eq
        (by rw [show R.G.d = 2 ^ n from hd])
  exact flatStepBound_subst_of_eq (canonRestPtwS1 R b) RsT (fun _ v₀ ιγ => hRzT _ v₀ ιγ) RzT hEqT
    (R.tiePl b Rz') ι
    (canonRestSupOut R b Rz') (canonRestSupOut_nodup R b Rz') (canonRestSupOut_mem R b Rz')
    (canonRestSupIn R b Rz') (canonRestSupIn_nodup R b Rz') (canonRestSupIn_mem R b Rz')
    (canonRestDemU R b Rz') (canonRestDemU_nodup R b Rz') (canonRestDemU_mem R b Rz')
    (canonRestDemW R b Rz') (canonRestDemW_nodup R b Rz') (canonRestDemW_mem R b Rz')
    (canonRestSites R b Rz') (canonRestSites_nodup R b Rz') (canonRestSites_mem R b Rz')
    lib libEq libOffD heqLib hLibOK hLibD
    (S_cnt := 2) (D_u := 2 * 2 ^ n) (D_w := 2 * 2 ^ n) (D_out := 1 + 2 * 2 ^ n)
    (D_in := 1 + 2 * 2 ^ n) (L_sl := 10 * (2 ^ n) ^ 2) (M_dem := maxWidth b)
    (W_sup := restWidthConst n H' C₀ * (maxWidth b + 1)) (W_old := 2 ^ n * maxWidth b)
    (fun p => (canonRestSites_length R b Rz' p).le)
    (fun p => ((canonRestDemU_length R b Rz' p).trans
      (congrArg (2 * ·) (show R.G.d = 2 ^ n from hd))).le)
    (fun p => ((canonRestDemW_length R b Rz' p).trans
      (congrArg (2 * ·) (show R.G.d = 2 ^ n from hd))).le)
    h1.1 h1.2 hSl hMdem hWsup hb_1

private lemma canonRestPtw_hb2 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b) :
    let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
    let Rz' := transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz
    ∀ e, (R.shSubst b Rz' ι).b e ≤ restWidthConst n H' C₀ * (maxWidth b + 1) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  have h2n : 2 ^ n ≤ restWidthConst n H' C₀ := by
    dsimp only [restWidthConst]; exact Nat.le_add_right _ _
  dsimp only
  rintro (⟨e, _⟩ | ⟨γ, e⟩)
  · exact (hd ▸ tieShape_b_le R b e).trans (Nat.mul_le_mul h2n (Nat.le_succ _))
  · exact canonRest_supWd_le cf n L' hn Dg hd hL b hH' hC₀ Rz ι γ e

private lemma canonRestPtw_B3 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    let W := restWidthConst n H' C₀
    FlatStepBound
      (canonRestPtwSt3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
      1 0 ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n))
      (1 * (1 + 10 * 2 ^ n) * (W * (maxWidth b + 1))) (W * (maxWidth b + 1)) 2 := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let S2 := canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have h2 := canonRestPtw_deg2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  exact flatStepBound_merge S2 _root_.id (canonRestPtwCh3 R) (fun _ => List.nodup_singleton _)
    (fun _ v => List.mem_singleton.mpr (Subtype.ext v.2)) lib libEq hLibOK
    (Fst := 1) (D_out := 1 + 10 * 2 ^ n) (D_in := 1 + 10 * 2 ^ n)
    (W_old := restWidthConst n H' C₀ * (maxWidth b + 1)) (fun _ => le_rfl) h2.1 h2.2
    (canonRestPtw_hb2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι)

private lemma canonRestPtw_B4 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    let W := restWidthConst n H' C₀
    FlatStepBound
      (canonRestPtwSt4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
      1 0 ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n)) 0 (W * (maxWidth b + 1)) 2 := by
  let S3 := canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have h3 := canonRestPtw_deg3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  exact flatStepBound_padZero S3 (CanonRestPadArc cf n L' hn Dg)
    (canonRestPadSrc cf n L' hn Dg hd hL) (canonRestPadDst cf n L' hn Dg hd hL)
    (canonRestPadOutList cf n L' hn Dg hd hL) (canonRestPadOutList_nodup cf n L' hn Dg hd hL)
    (canonRestPadOutList_mem cf n L' hn Dg hd hL)
    (canonRestPadInList cf n L' hn Dg hd hL) (canonRestPadInList_nodup cf n L' hn Dg hd hL)
    (canonRestPadInList_mem cf n L' hn Dg hd hL) lib libEq hLibOK h3.1 h3.2
    (fun ⟨e, _⟩ => canonRestPtw_hb2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι e)

private lemma canonRestPtw_B5 (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib []) :
    let W := restWidthConst n H' C₀
    FlatStepBound
      (canonRestPtwSt5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK)
      1 0 ((1 + 73 * 2 ^ n) + (1 + 73 * 2 ^ n)) 0 (W * (maxWidth b + 1)) 2 := by
  let S4 := canonRestPtwS4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have h4 := canonRestPtw_deg4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have hb_4 : ∀ e, (canonRestPadShape cf n L' hn Dg hd hL b Rz ι).b e ≤
      restWidthConst n H' C₀ * (maxWidth b + 1) := by
    rintro (⟨e, _⟩ | _)
    · exact canonRestPtw_hb2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι e
    · exact Nat.zero_le _
  exact flatStepBound_toLane S4 (canonNewGraph cf n L' hn Dg hd hL)
    (canonRestPosEquiv cf n L' hn Dg hd hL) (canonRestArcEquiv cf n L' hn Dg hd hL b Rz ι)
    (canonRestArcEquiv_src cf n L' hn Dg hd hL b Rz ι)
    (canonRestArcEquiv_dst cf n L' hn Dg hd hL b Rz ι) lib libEq hLibOK h4.1 h4.2 hb_4

lemma canonRestCompilePtw_sum_ops_le (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :
    ∑ w, ((canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops.length ≤
      canonRestOpos n Csym * cf.G.numPos + ∑ v, (C.p v).ops.length := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let C1 := canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C
  let C2 := canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C3 := canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C4 := canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C5 := canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  have B1 := canonRestPtw_B1 R b lib libEq libOffB hLibOK hLibB
  have B2 := canonRestPtw_B2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD
  have B3 := canonRestPtw_B3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B4 := canonRestPtw_B4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B5 := canonRestPtw_B5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have hcardNew : Fintype.card (canonNewGraph cf n L' hn Dg hd hL).Pos =
      (canonNewGraph cf n L' hn Dg hd hL).numPos := by
    unfold LaneBaseGraph.numPos LaneBaseGraph.Pos LaneBaseGraph.Lane
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hNPos : Fintype.card R.NPos = cf.G.numPos :=
    (Fintype.card_congr (canonRestPosEquiv cf n L' hn Dg hd hL)).trans
      (hcardNew.trans (canonNewGraph_numPos cf n L' hn Dg hd hL))
  have hNewPos : (canonNewGraph cf n L' hn Dg hd hL).numPos = cf.G.numPos :=
    canonNewGraph_numPos cf n L' hn Dg hd hL
  have hcardG : Fintype.card cf.G.Pos = cf.G.numPos := by
    unfold LaneBaseGraph.numPos LaneBaseGraph.Pos LaneBaseGraph.Lane
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have s1 : ∑ w, (C1.p w).ops.length ≤
      Fintype.card R.NPos * (2 * R.G.d) + Fintype.card cf.G.Pos * (2 * R.G.d) +
        ∑ v, (C.p v).ops.length := B1.sum_ops_le heqLib hLibOK C
  have s2 : ∑ w, (C2.p w).ops.length ≤
      Fintype.card R.NPos * (2 * (10 * (2 ^ n) ^ 2 + Csym)) +
        Fintype.card R.NPos * ((1 + 2 * 2 ^ n) + (1 + 2 * 2 ^ n)) +
        ∑ v, (C1.p v).ops.length := B2.sum_ops_le heqLib hLibOK C1
  have s3 : ∑ w, (C3.p w).ops.length ≤
      Fintype.card R.NPos * 0 +
        Fintype.card R.NPos * ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n)) +
        ∑ v, (C2.p v).ops.length := B3.sum_ops_le heqLib hLibOK C2
  have s4 : ∑ w, (C4.p w).ops.length ≤
      Fintype.card R.NPos * 0 +
        Fintype.card R.NPos * ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n)) +
        ∑ v, (C3.p v).ops.length := B4.sum_ops_le heqLib hLibOK C3
  have s5 : ∑ w, (C5.p w).ops.length ≤
      Fintype.card (canonNewGraph cf n L' hn Dg hd hL).Pos * 0 +
        Fintype.card R.NPos * ((1 + 73 * 2 ^ n) + (1 + 73 * 2 ^ n)) +
        ∑ v, (C4.p v).ops.length := B5.sum_ops_le heqLib hLibOK C4
  have hRd : R.G.d = 2 ^ n := hd
  have h2n4 : 4 ≤ 2 ^ n :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  rw [hNPos, hcardG] at s1
  rw [hNPos] at s2 s3 s4
  rw [hcardNew, hNewPos, hNPos] at s5
  have hs5 : ∑ w, (C5.p w).ops.length ≤ canonRestOpos n Csym * cf.G.numPos +
      ∑ v, (C.p v).ops.length := by
    have hlin : (2 * R.G.d + 2 * R.G.d) +
        (2 * (10 * (2 ^ n) ^ 2 + Csym) + ((1 + 2 * 2 ^ n) + (1 + 2 * 2 ^ n))) +
        (0 + ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n))) +
        (0 + ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n))) +
        (0 + ((1 + 73 * 2 ^ n) + (1 + 73 * 2 ^ n))) ≤
        2 * Csym + 20 * (2 ^ n) ^ 2 + 196 * 2 ^ n + 6 := by
      rw [hRd]; omega
    have hmul : cf.G.numPos * ((2 * R.G.d + 2 * R.G.d) +
        (2 * (10 * (2 ^ n) ^ 2 + Csym) + ((1 + 2 * 2 ^ n) + (1 + 2 * 2 ^ n))) +
        (0 + ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n))) +
        (0 + ((1 + 10 * 2 ^ n) + (1 + 10 * 2 ^ n))) +
        (0 + ((1 + 73 * 2 ^ n) + (1 + 73 * 2 ^ n)))) ≤
        canonRestOpos n Csym * cf.G.numPos := by
      dsimp only [canonRestOpos]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right cf.G.numPos hlin
    linarith
  dsimp only [canonRestCompilePtw]
  exact congrFactors_p_sum_ops_le hs5

lemma canonRestCompilePtw_ops_ptw_le (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : (canonNewGraph cf n L' hn Dg hd hL).Pos) :
    ((canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops.length ≤
      canonRestOpos n Csym + M0 := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let C1 := canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C
  let C2 := canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C3 := canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C4 := canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C5 := canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  have B1 := canonRestPtw_B1 R b lib libEq libOffB hLibOK hLibB
  have B2 := canonRestPtw_B2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD
  have B3 := canonRestPtw_B3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B4 := canonRestPtw_B4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B5 := canonRestPtw_B5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have p1 := flatStepBound_ops_ptw_le B1 heqLib hLibOK C hC
  have p2 := flatStepBound_ops_ptw_le B2 heqLib hLibOK C1 p1
  have p3 := flatStepBound_ops_ptw_le B3 heqLib hLibOK C2 p2
  have p4 := flatStepBound_ops_ptw_le B4 heqLib hLibOK C3 p3
  have p5 := flatStepBound_ops_ptw_le B5 heqLib hLibOK C4 p4 w
  change (C5.p w).ops.length ≤ _ at p5
  have hRd : R.G.d = 2 ^ n := hd
  have h2n4 : 4 ≤ 2 ^ n :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have hlin : (0 + 1 * (1 + 73 * 2 ^ n + (1 + 73 * 2 ^ n))) +
      1 * ((0 + 1 * (1 + 10 * 2 ^ n + (1 + 10 * 2 ^ n))) +
        1 * ((0 + 1 * (1 + 10 * 2 ^ n + (1 + 10 * 2 ^ n))) +
          1 * (2 * (10 * (2 ^ n) ^ 2 + Csym) + 1 * (1 + 2 * 2 ^ n + (1 + 2 * 2 ^ n)) +
            1 * (2 * R.G.d + 1 * (2 * R.G.d) + 1 * M0)))) ≤
      2 * Csym + 20 * (2 ^ n) ^ 2 + 196 * 2 ^ n + 6 + M0 := by
    rw [hRd]; omega
  dsimp only [canonRestCompilePtw, canonRestOpos]
  exact congrFactors_p_ops_le (p5.trans hlin)

lemma canonRestCompilePtw_numHid_le (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (w : (canonNewGraph cf n L' hn Dg hd hL).Pos) :
    ((canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).numHid ≤
      canonRestHc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) +
        Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let S1 := canonRestPtwS1 R b
  let C1 := canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C
  let S2 := canonRestPtwS2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  let C2 := canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let S3 := canonRestPtwS3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  let C3 := canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let S4 := canonRestPtwS4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  let C4 := canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C5 := canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  have B1 := canonRestPtw_B1 R b lib libEq libOffB hLibOK hLibB
  have B2 := canonRestPtw_B2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD
  have B3 := canonRestPtw_B3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B4 := canonRestPtw_B4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B5 := canonRestPtw_B5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have hd1 := canonRestPtw_deg1 R (n := n) hd b
  have hd2 := canonRestPtw_deg2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have hd3 := canonRestPtw_deg3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have hd4 := canonRestPtw_deg4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have hRd : R.G.d = 2 ^ n := hd
  let W := restWidthConst n H' C₀
  have h2n_le_W : 2 ^ n ≤ W := by dsimp only [W, restWidthConst]; exact Nat.le_add_right _ _
  have hW_pos : 1 ≤ W := le_trans Nat.one_le_two_pow h2n_le_W
  have hb_1 : ∀ e, (R.tieShape b).b e ≤ 2 ^ n * maxWidth b := fun e => hRd ▸ tieShape_b_le R b e
  have hb_2 := canonRestPtw_hb2 cf n L' hn Dg hd hL b hH' hC₀ Rz ι
  have hb_3 : ∀ e, (R.shMerge b (transportRz hd.symm Dg (two_pow_pos_nat n) R.d_pos Rz) ι).b e ≤
      W * (maxWidth b + 1) := fun ⟨e, _⟩ => hb_2 e
  have hb_4 : ∀ e, (canonRestPadShape cf n L' hn Dg hd hL b Rz ι).b e ≤ W * (maxWidth b + 1) := by
    rintro (e | _)
    · exact hb_3 e
    · exact Nat.zero_le _
  let W1 := maxWidth b + 1
  let Lg := Nat.clog 2 (maxWidth b + 2) + 2
  have hW1 : 1 ≤ W1 := by omega
  have hLg : 2 ≤ Lg := by omega
  have hmaxW : maxWidth b ≤ W1 := by omega
  have hW_le : maxWidth b ≤ W1 ^ 2 * Lg := by
    calc maxWidth b ≤ W1 := hmaxW
      _ ≤ W1 * (W1 * Lg) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = W1 ^ 2 * Lg := by ring
  have hW1_sq : W1 ≤ W1 ^ 2 * Lg := by
    calc W1 ≤ W1 * (W1 * Lg) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = W1 ^ 2 * Lg := by ring
  let H0 := Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid
  have hh1 : ∀ p, (C1.p p).numHid ≤ H0 := fun p =>
    (B1.numHid_le heqLib hLibOK C
      (fun v => Finset.le_sup (f := fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid)
        (Finset.mem_univ v)) p).trans_eq (by dsimp only [H0]; rw [zero_add, one_mul]; congr 1)
  have hn1 : ∀ p, (C1.p p).numIn ≤ 2 * (1 + 2 * 2 ^ n) * 2 ^ n * W1 ^ 2 * Lg := fun p => by
    dsimp only [C1, canonRestPtwC1, canonRestPtwSt1, R]
    rw [CanonSymFactors.numIn]
    change S1.nBits p ≤ _
    have hn := S1.nBits_le_of hd1.1 hd1.2 hb_1 p
    calc S1.nBits p ≤ 2 * (1 + 2 * 2 ^ n) * (2 ^ n * maxWidth b) := hn
      _ = 2 * (1 + 2 * 2 ^ n) * 2 ^ n * maxWidth b := by ring
      _ ≤ 2 * (1 + 2 * 2 ^ n) * 2 ^ n * (W1 ^ 2 * Lg) := Nat.mul_le_mul_left _ hW_le
      _ = 2 * (1 + 2 * 2 ^ n) * 2 ^ n * W1 ^ 2 * Lg := by ring
  have hh2 : ∀ p, (C2.p p).numHid ≤
      (2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) *
        W1 ^ 2 * Lg + H0 := fun p => by
    have hsub : (C2.p p).numHid ≤ (2 * 2 ^ n + 2 * 2 ^ n) * maxWidth b +
        2 * (10 * (2 ^ n) ^ 2 * max (maxWidth b) (W * W1) + Csym * W1 ^ 2 * Lg) +
        1 * (2 * (1 + 2 * 2 ^ n) * 2 ^ n * W1 ^ 2 * Lg + H0) := by
      dsimp only [C2, canonRestPtwC2, W1, Lg, W]
      exact B2.numHid_le heqLib hLibOK C1 (fun v => Nat.add_le_add (hn1 v) (hh1 v)) p
    have hmx : max (maxWidth b) (W * W1) ≤ W * (W1 ^ 2 * Lg) :=
      max_le (hW_le.trans (Nat.le_mul_of_pos_left _ hW_pos)) (Nat.mul_le_mul_left _ hW1_sq)
    have h4 : (2 * 2 ^ n + 2 * 2 ^ n) * maxWidth b +
        2 * (10 * (2 ^ n) ^ 2 * max (maxWidth b) (W * W1) + Csym * W1 ^ 2 * Lg) ≤
        (4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) * W1 ^ 2 * Lg := by
      calc (2 * 2 ^ n + 2 * 2 ^ n) * maxWidth b +
            2 * (10 * (2 ^ n) ^ 2 * max (maxWidth b) (W * W1) + Csym * W1 ^ 2 * Lg)
          ≤ 4 * 2 ^ n * (W1 ^ 2 * Lg) +
              2 * (10 * (2 ^ n) ^ 2 * (W * (W1 ^ 2 * Lg)) + Csym * W1 ^ 2 * Lg) :=
            Nat.add_le_add
              (by rw [show 2 * 2 ^ n + 2 * 2 ^ n = 4 * 2 ^ n by ring]
                  exact Nat.mul_le_mul_left _ hW_le)
              (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmx) _))
        _ = (4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) * W1 ^ 2 * Lg := by ring
    calc (C2.p p).numHid
        ≤ (2 * 2 ^ n + 2 * 2 ^ n) * maxWidth b +
            2 * (10 * (2 ^ n) ^ 2 * max (maxWidth b) (W * W1) + Csym * W1 ^ 2 * Lg) +
            1 * (2 * (1 + 2 * 2 ^ n) * 2 ^ n * W1 ^ 2 * Lg + H0) := hsub
      _ ≤ (4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) * W1 ^ 2 * Lg +
            1 * (2 * (1 + 2 * 2 ^ n) * 2 ^ n * W1 ^ 2 * Lg + H0) :=
          Nat.add_le_add_right h4 _
      _ = (2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) *
            W1 ^ 2 * Lg + H0 := by ring
  have hn2 : ∀ p, (C2.p p).numIn ≤ 2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := fun p => by
    dsimp only [C2, canonRestPtwC2, canonRestPtwSt2]
    rw [CanonSymFactors.numIn]
    change S2.nBits p ≤ _
    have hn := S2.nBits_le_of hd2.1 hd2.2 hb_2 p
    calc S2.nBits p ≤ 2 * (1 + 10 * 2 ^ n) * (W * W1) := hn
      _ ≤ 2 * (1 + 10 * 2 ^ n) * (W * (W1 ^ 2 * Lg)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW1_sq)
      _ = 2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := by ring
  have hh3 : ∀ p, (C3.p p).numHid ≤
      (2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym +
        3 * (1 + 10 * 2 ^ n) * W) * W1 ^ 2 * Lg + H0 := fun p => by
    have hsub : (C3.p p).numHid ≤ 1 * (1 + 10 * 2 ^ n) * (W * W1) +
        1 * (2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg +
          ((2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) *
            W1 ^ 2 * Lg + H0)) := by
      dsimp only [C3, canonRestPtwC3, W1, W]
      exact B3.numHid_le heqLib hLibOK C2 (fun v => Nat.add_le_add (hn2 v) (hh2 v)) p
    have h10 : 1 * (1 + 10 * 2 ^ n) * (W * W1) ≤ (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := by
      calc 1 * (1 + 10 * 2 ^ n) * (W * W1) = (1 + 10 * 2 ^ n) * W * W1 := by ring
        _ ≤ (1 + 10 * 2 ^ n) * W * (W1 ^ 2 * Lg) := Nat.mul_le_mul_left _ hW1_sq
        _ = (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := by ring
    calc (C3.p p).numHid
        ≤ 1 * (1 + 10 * 2 ^ n) * (W * W1) +
            1 * (2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg +
              ((2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) *
                W1 ^ 2 * Lg + H0)) := hsub
      _ ≤ (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg +
            1 * (2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg +
              ((2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym) *
                W1 ^ 2 * Lg + H0)) := Nat.add_le_add_right h10 _
      _ = (2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym +
            3 * (1 + 10 * 2 ^ n) * W) * W1 ^ 2 * Lg + H0 := by ring
  have hn3 : ∀ p, (C3.p p).numIn ≤ 2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := fun p => by
    dsimp only [C3, canonRestPtwC3, canonRestPtwSt3]
    rw [CanonSymFactors.numIn]
    change S3.nBits p ≤ _
    have hn := S3.nBits_le_of hd3.1 hd3.2 hb_3 p
    calc S3.nBits p ≤ 2 * (1 + 10 * 2 ^ n) * (W * W1) := hn
      _ ≤ 2 * (1 + 10 * 2 ^ n) * (W * (W1 ^ 2 * Lg)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW1_sq)
      _ = 2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg := by ring
  have hh4 : ∀ p, (C4.p p).numHid ≤
      (2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym +
        5 * (1 + 10 * 2 ^ n) * W) * W1 ^ 2 * Lg + H0 := fun p => by
    have hsub : (C4.p p).numHid ≤ 0 + 1 * (2 * (1 + 10 * 2 ^ n) * W * W1 ^ 2 * Lg +
        ((2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym +
          3 * (1 + 10 * 2 ^ n) * W) * W1 ^ 2 * Lg + H0)) := by
      dsimp only [C4, canonRestPtwC4]
      exact B4.numHid_le heqLib hLibOK C3 (fun v => Nat.add_le_add (hn3 v) (hh3 v)) p
    exact hsub.trans_eq (by ring)
  have hn4 : ∀ p, (C4.p p).numIn ≤ 2 * (1 + 73 * 2 ^ n) * W * W1 ^ 2 * Lg := fun p => by
    dsimp only [C4, canonRestPtwC4, canonRestPtwSt4]
    rw [CanonSymFactors.numIn]
    change S4.nBits p ≤ _
    have hn := S4.nBits_le_of hd4.1 hd4.2 hb_4 p
    calc S4.nBits p ≤ 2 * (1 + 73 * 2 ^ n) * (W * W1) := hn
      _ ≤ 2 * (1 + 73 * 2 ^ n) * (W * (W1 ^ 2 * Lg)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW1_sq)
      _ = 2 * (1 + 73 * 2 ^ n) * W * W1 ^ 2 * Lg := by ring
  have hh5 : (C5.p w).numHid ≤ 0 + 1 * (2 * (1 + 73 * 2 ^ n) * W * W1 ^ 2 * Lg +
      ((2 * (1 + 2 * 2 ^ n) * 2 ^ n + 4 * 2 ^ n + 20 * (2 ^ n) ^ 2 * W + 2 * Csym +
        5 * (1 + 10 * 2 ^ n) * W) * W1 ^ 2 * Lg + H0)) := by
    dsimp only [C5, canonRestPtwC5]
    exact B5.numHid_le heqLib hLibOK C4 (fun v => Nat.add_le_add (hn4 v) (hh4 v)) w
  dsimp only [canonRestCompilePtw]
  refine congrFactors_p_numHid_le (hh5.trans_eq ?_)
  dsimp only [canonRestHc, W, W1, Lg]
  ring

lemma canonRestCompilePtw_maxCount_le (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (w : (canonNewGraph cf n L' hn Dg hd hL).Pos) :
    ((canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).maxCount ≤
      max (canonRestMc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
        (Finset.univ.sup fun v : cf.G.Pos => (C.p v).maxCount) := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let C1 := canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C
  let C2 := canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C3 := canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C4 := canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C5 := canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  have B1 := canonRestPtw_B1 R b lib libEq libOffB hLibOK hLibB
  have B2 := canonRestPtw_B2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD
  have B3 := canonRestPtw_B3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B4 := canonRestPtw_B4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B5 := canonRestPtw_B5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  let W := restWidthConst n H' C₀
  have h2n_le_W : 2 ^ n ≤ W := by dsimp only [W, restWidthConst]; exact Nat.le_add_right _ _
  have hW_pos : 1 ≤ W := le_trans Nat.one_le_two_pow h2n_le_W
  let W1 := maxWidth b + 1
  let Lg := Nat.clog 2 (maxWidth b + 2) + 2
  let MC := canonRestMc n H' C₀ Csym * W1 ^ 2 * Lg
  let M0 := Finset.univ.sup fun v : cf.G.Pos => (C.p v).maxCount
  have hW1 : 1 ≤ W1 := by omega
  have hLg : 2 ≤ Lg := by omega
  have hW_le : W * (maxWidth b + 1) ≤ MC := by
    calc W * (maxWidth b + 1) ≤ canonRestMc n H' C₀ Csym * W1 :=
          Nat.mul_le_mul_right _ (by dsimp only [canonRestMc, W]; omega)
      _ ≤ canonRestMc n H' C₀ Csym * (W1 * (W1 * Lg)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
      _ = MC := by ring
  have hmw_le : maxWidth b ≤ MC := le_trans (by
    calc maxWidth b ≤ maxWidth b + 1 := by omega
      _ ≤ W * (maxWidth b + 1) := Nat.le_mul_of_pos_left _ hW_pos) hW_le
  have h2mw_le : 2 ^ n * maxWidth b ≤ MC :=
    (Nat.mul_le_mul h2n_le_W (Nat.le_succ _)).trans hW_le
  have hCsym_le : Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) ≤ MC := by
    dsimp only [MC, canonRestMc, W1, Lg]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hm1 : ∀ p, (C1.p p).maxCount ≤ max MC M0 := fun p => by
    dsimp only [C1, canonRestPtwC1, R]
    exact B1.maxCount_le heqLib hLibOK C (hmw_le.trans (le_max_left _ _))
      (fun v => (Finset.le_sup (f := fun v : cf.G.Pos => (C.p v).maxCount)
        (Finset.mem_univ v)).trans (le_max_right _ _)) p
  have hm2 : ∀ p, (C2.p p).maxCount ≤ max MC M0 := fun p => by
    dsimp only [C2, canonRestPtwC2, W]
    exact B2.maxCount_le heqLib hLibOK C1
      (max_le (max_le (max_le hmw_le hW_le) h2mw_le) hCsym_le |>.trans (le_max_left _ _))
      hm1 p
  have hm3 : ∀ p, (C3.p p).maxCount ≤ max MC M0 := fun p => by
    dsimp only [C3, canonRestPtwC3, W]
    exact B3.maxCount_le heqLib hLibOK C2 (hW_le.trans (le_max_left _ _)) hm2 p
  have hm4 : ∀ p, (C4.p p).maxCount ≤ max MC M0 := fun p => by
    dsimp only [C4, canonRestPtwC4, W]
    exact B4.maxCount_le heqLib hLibOK C3 (hW_le.trans (le_max_left _ _)) hm3 p
  dsimp only [canonRestCompilePtw, C5, canonRestPtwC5, W]
  exact congrFactors_p_maxCount_le
    (B5.maxCount_le heqLib hLibOK C4 (hW_le.trans (le_max_left _ _)) hm4 w)

lemma canonRestCompilePtw_argsLen_le (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {A : ℕ} (h2 : 2 ≤ A) (hCsym : Csym ≤ A) (hA : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ A)
    (w : (canonNewGraph cf n L' hn Dg hd hL).Pos)
    (op : SymOp) (hop : op ∈ ((canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops) :
    op.argsLen ≤ A := by
  let R := restData n L' hn Dg cf.G ⟨hd, hL⟩
  let C1 := canonRestPtwC1 cf n L' hn Dg hd hL b lib libEq libOffB heqLib hLibOK hLibB C
  let C2 := canonRestPtwC2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C3 := canonRestPtwC3 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C4 := canonRestPtwC4 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  let C5 := canonRestPtwC5 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  have B1 := canonRestPtw_B1 R b lib libEq libOffB hLibOK hLibB
  have B2 := canonRestPtw_B2 cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
    lib libEq libOffD heqLib hLibOK hLibD
  have B3 := canonRestPtw_B3 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B4 := canonRestPtw_B4 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  have B5 := canonRestPtw_B5 cf n L' hn Dg hd hL b hH' hC₀ Rz ι lib libEq hLibOK
  dsimp only [canonRestCompilePtw] at hop
  have hop' := congrFactors_p_argsLen hop
  have ha1 : ∀ p op1, op1 ∈ (C1.p p).ops → op1.argsLen ≤ A := fun p op1 hop1 => by
    dsimp only [C1, canonRestPtwC1, R] at hop1
    exact B1.argsLen_le heqLib hLibOK C h2 h2 (fun v op0 hop0 => hA v op0 hop0) p op1 hop1
  have ha2 : ∀ p op2, op2 ∈ (C2.p p).ops → op2.argsLen ≤ A := fun p op2 hop2 => by
    dsimp only [C2, canonRestPtwC2] at hop2
    exact B2.argsLen_le heqLib hLibOK C1 h2 (max_le h2 hCsym) ha1 p op2 hop2
  have ha3 : ∀ p op3, op3 ∈ (C3.p p).ops → op3.argsLen ≤ A := fun p op3 hop3 => by
    dsimp only [C3, canonRestPtwC3] at hop3
    exact B3.argsLen_le heqLib hLibOK C2 h2 h2 ha2 p op3 hop3
  have ha4 : ∀ p op4, op4 ∈ (C4.p p).ops → op4.argsLen ≤ A := fun p op4 hop4 => by
    dsimp only [C4, canonRestPtwC4] at hop4
    exact B4.argsLen_le heqLib hLibOK C3 h2 h2 ha3 p op4 hop4
  dsimp only [C5, canonRestPtwC5] at hop'
  exact B5.argsLen_le heqLib hLibOK C4 h2 h2 ha4 w op hop'

lemma canonRestCompilePtw_bounds (cf : CanonCfg) (n L' : ℕ) (hn : 2 ≤ n)
    (Dg : Deg4Graph (2 ^ n)) (hd : cf.G.d = 2 ^ n) (hL : cf.G.L = n + L')
    (b : cf.G.Arc → ℕ) {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀)
    {Csym : ℕ} {libD : List TermCircuit}
    (Rzs' : (a : (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos).I → ℕ) →
      SymOuterWireRealization
        (deg4_matrix_net (restData n L' hn Dg cf.G ⟨hd, hL⟩).Dg
          (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos)
        a H' C₀ Csym libD [])
    (hRzT : ∀ a v₀ ι₀, ((Rzs' a).Kprog ι₀ v₀).trie = [])
    (Rz : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      OuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀)
    (hEq : (fun a => (Rzs' a).toOuterWireRealization) =
      transportRz hd.symm Dg (two_pow_pos_nat n)
        (restData n L' hn Dg cf.G ⟨hd, hL⟩).d_pos Rz)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ Rz).Idx cf ⟨hd, hL⟩ b)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :
    let Cfin := canonRestCompilePtw cf n L' hn Dg hd hL b hH' hC₀
      Rzs' hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
    (∑ w, (Cfin.p w).ops.length ≤
      canonRestOpos n Csym * cf.G.numPos + ∑ v, (C.p v).ops.length) ∧
    (∀ {M0 : ℕ}, (∀ v, (C.p v).ops.length ≤ M0) →
      ∀ w, (Cfin.p w).ops.length ≤ canonRestOpos n Csym + M0) ∧
    (∀ w, (Cfin.p w).numHid ≤
      canonRestHc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) +
        Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid) ∧
    (∀ w, (Cfin.p w).maxCount ≤
      max (canonRestMc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
        (Finset.univ.sup fun v : cf.G.Pos => (C.p v).maxCount)) ∧
    (∀ {A : ℕ}, 2 ≤ A → Csym ≤ A → (∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ A) →
      ∀ w, ∀ op ∈ (Cfin.p w).ops, op.argsLen ≤ A) :=
  ⟨canonRestCompilePtw_sum_ops_le cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib libEq
      libOffB libOffD heqLib hLibOK hLibB hLibD C,
    fun hC w => canonRestCompilePtw_ops_ptw_le cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι
      lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C hC w,
    fun w => canonRestCompilePtw_numHid_le cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib
      libEq libOffB libOffD heqLib hLibOK hLibB hLibD C w,
    fun w => canonRestCompilePtw_maxCount_le cf n L' hn Dg hd hL b hH' hC₀ Rzs' hRzT Rz hEq ι lib
      libEq libOffB libOffD heqLib hLibOK hLibB hLibD C w,
    fun h2 hCsym hA w op hop => canonRestCompilePtw_argsLen_le cf n L' hn Dg hd hL b hH' hC₀ Rzs'
      hRzT Rz hEq ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C h2 hCsym hA w op hop⟩

lemma canonRestSymStepPtw_argsLen (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (A0 : ℕ) (hA : ∀ v, ∀ op ∈ (C.p v).ops, op.argsLen ≤ A0)
    (w : ((canonRestStep n L' hn Dg hH' hC₀
      fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos)
    (op : SymOp) :
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    op ∈ ((canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
      (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
      (fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops →
    op.argsLen ≤ max A0 (max 2 Csym) := by
  intro R Rzs' hop
  exact canonRestCompilePtw_argsLen_le cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
    (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
    (fun a => (Rzs a).toOuterWireRealization)
    (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
    ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
    (le_trans (le_max_left 2 Csym) (le_max_right _ _))
    (le_trans (le_max_right 2 Csym) (le_max_right _ _))
    (fun v op0 hop0 => (hA v op0 hop0).trans (le_max_left _ _)) w op hop

/-- `CanonSymStep` bundled with a pointwise `ops.length` bound `Optw + Fptw * M0`. -/
structure CanonSymStepPtw {P Q : CanonCfg → Prop} (τ : CanonWidthStep P Q)
    (lib : List TermCircuit) (Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ)
    extends CanonSymStep τ lib Fblk Opos Hc Mc Astep Wstep Dstep where
  ops_ptw_le : ∀ cf h b ι {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (_ : ∀ v, (C.p v).ops.length ≤ M0) (w : (τ.next cf h b ι).G.Pos),
    ((compile cf h b ι C).p w).ops.length ≤ Optw + Fptw * M0

noncomputable def CanonSymStepPtw.comp {P Q R : CanonCfg → Prop}
    {τ₁ : CanonWidthStep P Q} {τ₂ : CanonWidthStep Q R}
    {lib : List TermCircuit}
    {F1 O1 H1 M1 A1 W1 D1 Op1 Fp1 F2 O2 H2 M2 A2 W2 D2 Op2 Fp2 : ℕ}
    (hρ₂ : 0 ≤ τ₂.ρ) (hκ₁ : 1 ≤ τ₁.κ)
    (S₁ : CanonSymStepPtw τ₁ lib F1 O1 H1 M1 A1 W1 D1 Op1 Fp1)
    (S₂ : CanonSymStepPtw τ₂ lib F2 O2 H2 M2 A2 W2 D2 Op2 Fp2) :
    CanonSymStepPtw (τ₁.comp τ₂ hρ₂ hκ₁) lib
      (F2 * F1) (O1 + O2)
      (H2 * W1 ^ 2 * (Nat.clog 2 W1 + 2) + F2 * (H1 + 2 * D1 * W1))
      (max M1 (M2 * W1 ^ 2 * (Nat.clog 2 W1 + 2))) (max A1 A2) (W2 * W1) D2
      (Op2 + Fp2 * Op1) (Fp2 * Fp1) where
  toCanonSymStep := CanonSymStep.comp hρ₂ hκ₁ S₁.toCanonSymStep S₂.toCanonSymStep
  ops_ptw_le cf h b ι _ C _ hC w := by
    dsimp only [CanonSymStep.comp, CanonSymStep.compCompile]
    refine congrFactors_p_ops_le ?_
    have h1 := fun v => S₁.ops_ptw_le cf h b ι.1 C hC v
    have h2 := S₂.ops_ptw_le _ (τ₁.hnext cf h b ι.1) (τ₁.b' cf h b ι.1) ι.2 _ h1 w
    exact h2.trans_eq (by ring)

noncomputable def CanonSymStepPtw.weaken {P Q P' Q' : CanonCfg → Prop}
    {τ : CanonWidthStep P Q} {lib : List TermCircuit}
    {Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ}
    (S : CanonSymStepPtw τ lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw)
    (hP : ∀ cf, P' cf → P cf) (hQ : ∀ cf, Q cf → Q' cf) :
    CanonSymStepPtw (τ.weaken hP hQ) lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw where
  toCanonSymStep := S.toCanonSymStep.weaken hP hQ
  ops_ptw_le cf h b ι _ C _ hC w := S.ops_ptw_le cf (hP cf h) b ι C hC w

noncomputable def CanonSymStepPtw.mono {P Q : CanonCfg → Prop} {τ : CanonWidthStep P Q}
    {lib : List TermCircuit}
    {F1 O1 H1 M1 A1 W1 D1 Op1 Fp1 F2 O2 H2 M2 A2 W2 D2 Op2 Fp2 : ℕ}
    (S : CanonSymStepPtw τ lib F1 O1 H1 M1 A1 W1 D1 Op1 Fp1)
    (hF : F1 ≤ F2) (hO : O1 ≤ O2) (hH : H1 ≤ H2) (hM : M1 ≤ M2)
    (hA : A1 ≤ A2) (hW : W1 ≤ W2) (hD : D1 ≤ D2) (hOp : Op1 ≤ Op2) (hFp : Fp1 ≤ Fp2) :
    CanonSymStepPtw τ lib F2 O2 H2 M2 A2 W2 D2 Op2 Fp2 where
  toCanonSymStep := S.toCanonSymStep.mono hF hO hH hM hA hW hD
  ops_ptw_le cf h b ι _ C _ hC w :=
    (S.ops_ptw_le cf h b ι C hC w).trans (Nat.add_le_add hOp (Nat.mul_le_mul_right _ hFp))

noncomputable def CanonSymStepPtw.ofWidthEq {P Q : CanonCfg → Prop}
    {τ₁ τ₂ : CanonWidthStep P Q} (heq : τ₁ = τ₂)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ}
    (S : CanonSymStepPtw τ₁ lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw) :
    CanonSymStepPtw τ₂ lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw :=
  heq ▸ S

lemma canonRestSymStepPtw_ops_sum (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib) :
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    ∑ w : ((canonRestStep n L' hn Dg hH' hC₀
        fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos,
      ((canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
        (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
        (fun a => (Rzs a).toOuterWireRealization)
        (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
        ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops.length ≤
      canonRestOpos n Csym * cf.G.numPos + ∑ v, (C.p v).ops.length := by
  intro R Rzs'
  exact canonRestCompilePtw_sum_ops_le cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
    (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
    (fun a => (Rzs a).toOuterWireRealization)
    (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
    ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C

lemma canonRestSymStepPtw_hid (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (w : ((canonRestStep n L' hn Dg hH' hC₀
      fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos) :
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    ((canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
      (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
      (fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).numHid ≤
      canonRestHc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) +
      1 * (Finset.univ.sup fun v : cf.G.Pos => (C.p v).numIn + (C.p v).numHid) := by
  intro R Rzs'
  exact (canonRestCompilePtw_numHid_le cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
    (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
    (fun a => (Rzs a).toOuterWireRealization)
    (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
    ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C w).trans_eq
    (congrArg (canonRestHc n H' C₀ Csym * (maxWidth b + 1) ^ 2 *
      (Nat.clog 2 (maxWidth b + 2) + 2) + ·) (one_mul _).symm)

lemma canonRestSymStepPtw_maxCount (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (w : ((canonRestStep n L' hn Dg hH' hC₀
      fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos) :
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    ((canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
      (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
      (fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).maxCount ≤
      max (canonRestMc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
        (Finset.univ.sup fun v : cf.G.Pos => (C.p v).maxCount) := by
  intro R Rzs'
  exact canonRestCompilePtw_maxCount_le cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
    (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
    (fun a => (Rzs a).toOuterWireRealization)
    (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
    ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C w

lemma canonRestSymStepPtw_ops_ptw (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonRestStep n L' hn Dg hH' hC₀
      fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos) :
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    ((canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
      (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
      (fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C).p w).ops.length ≤
      canonRestOpos n Csym + 1 * M0 := by
  intro R Rzs'
  exact (canonRestCompilePtw_ops_ptw_le cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
    (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
    (fun a => (Rzs a).toOuterWireRealization)
    (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
    ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C hC w).trans_eq
    (congrArg (canonRestOpos n Csym + ·) (one_mul _).symm)

/-- Pointwise-bundled `CanonSymStepPtw` for `canonRestStep`. -/
noncomputable def canonRestSymStepPtwBundle (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (_htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :
    CanonSymStepPtw (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization)
      lib 1 (canonRestOpos n Csym) (canonRestHc n H' C₀ Csym) (canonRestMc n H' C₀ Csym)
      (max 2 Csym) (restWidthConst n H' C₀ + 1) 64 (canonRestOpos n Csym) 1 where
  compile cf h b ι _ C :=
    let R := restData n L' hn Dg cf.G h
    let Rzs' := transportSymRz h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    canonRestCompilePtw cf n L' hn Dg h.1 h.2 b hH' hC₀ Rzs'
      (fun a v₀ ι₀ => (Rzs' a).Kprog_trie ι₀ v₀)
      (fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter h.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD C
  d_next_le _ _ _ _ := le_rfl
  width_le cf h b ι := by
    have hmw : maxWidth (canonRestoredB cf n L' hn Dg h.1 h.2 b _ ι) ≤
        restWidthConst n H' C₀ * (maxWidth b + 1) :=
      Finset.sup_le fun f _ => canonRest_b_le cf n L' hn Dg h.1 h.2 b hH' hC₀ _ ι f
    change maxWidth (canonRestoredB cf n L' hn Dg h.1 h.2 b _ ι) + 1 ≤
      (restWidthConst n H' C₀ + 1) * (maxWidth b + 1)
    nlinarith
  ops_sum_le cf h b ι _ C :=
    canonRestSymStepPtw_ops_sum n L' hn Dg hH' hC₀ Rzs lib libEq libOffB libOffD heqLib hLibOK
      hLibB hLibD cf h b ι C
  hid_le cf h b ι _ C w :=
    canonRestSymStepPtw_hid n L' hn Dg hH' hC₀ Rzs lib libEq libOffB libOffD heqLib hLibOK
      hLibB hLibD cf h b ι C w
  maxCount_le cf h b ι _ C w :=
    canonRestSymStepPtw_maxCount n L' hn Dg hH' hC₀ Rzs lib libEq libOffB libOffD heqLib hLibOK
      hLibB hLibD cf h b ι C w
  argsLen_le cf h b ι _ C A0 hA w op hop :=
    canonRestSymStepPtw_argsLen n L' hn Dg hH' hC₀ Rzs lib libEq libOffB libOffD heqLib hLibOK
      hLibB hLibD cf h b ι C A0 hA w op hop
  ops_ptw_le cf h b ι _ C _ hC w :=
    canonRestSymStepPtw_ops_ptw n L' hn Dg hH' hC₀ Rzs lib libEq libOffB libOffD heqLib hLibOK
      hLibB hLibD cf h b ι C hC w

/-- Public pointwise-friendly `CanonSymStep` for `canonRestStep` matching `canonRestSymStep`. -/
noncomputable def canonRestSymStepPtw (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :
    CanonSymStep (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization)
      lib 1 (canonRestOpos n Csym) (canonRestHc n H' C₀ Csym) (canonRestMc n H' C₀ Csym)
      (max 2 Csym) (restWidthConst n H' C₀ + 1) 64 :=
  (canonRestSymStepPtwBundle n L' hn Dg hH' hC₀ Rzs htrieD
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).toCanonSymStep

lemma canonRestSymStepPtw_ops_ptw_le (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD [])
    (htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ n ∧ cf.G.L = n + L') (b : cf.G.Arc → ℕ)
    (ι : (canonRestStep n L' hn Dg hH' hC₀ fun a => (Rzs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonRestStep n L' hn Dg hH' hC₀
      fun a => (Rzs a).toOuterWireRealization).next cf h b ι).G.Pos) :
    (((canonRestSymStepPtw n L' hn Dg hH' hC₀ Rzs htrieD
      lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).compile cf h b ι C).p w).ops.length ≤
      canonRestOpos n Csym + M0 :=
  ((canonRestSymStepPtwBundle n L' hn Dg hH' hC₀ Rzs htrieD
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).ops_ptw_le cf h b ι C hC w).trans_eq
    (congrArg (canonRestOpos n Csym + ·) (one_mul _))

/-- Pointwise-bundled `CanonSymStepPtw` for `canonRaiseRestStep`. -/
noncomputable def canonRaiseRestSymStepPtwBundle (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀ Csym libD [])
    (htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (L'' : ℕ) (hkD : degExp s₀ ≤ kD)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :
    CanonSymStepPtw
      (canonRaiseRestStep s₀ kD Dg hH' hC₀
        (fun a => (Rzs a).toOuterWireRealization) hkD L'')
      lib (1 * 1)
      (4 * 2 ^ kD + canonRestOpos kD Csym)
      (canonRestHc kD H' C₀ Csym * 1 ^ 2 * (Nat.clog 2 1 + 2) +
        1 * (2 * 2 ^ kD + 2 * 2 ^ kD * 1))
      (max 1 (canonRestMc kD H' C₀ Csym * 1 ^ 2 * (Nat.clog 2 1 + 2)))
      (max 2 (max 2 Csym))
      ((restWidthConst kD H' C₀ + 1) * 1)
      64 (4 * 2 ^ kD + canonRestOpos kD Csym) 1 :=
  (CanonSymStepPtw.comp
    (by change 0 ≤ 64 * (1 + 2 * H' / 2 ^ kD); positivity) le_rfl
    ⟨canonRaiseSymStep (degExp s₀) kD (kD + L'') hkD lib libEq heqLib hLibOK,
      fun cf h b ι {_} C {_} hC w =>
        (canonRaiseSymStep_ops_ptw_le (degExp s₀) kD (kD + L'') hkD
          lib libEq heqLib hLibOK cf h b ι C hC w).trans_eq
          (congrArg (4 * 2 ^ kD + ·) (one_mul _).symm)⟩
    (canonRestSymStepPtwBundle kD L'' (le_trans (two_le_degExp s₀) hkD) Dg hH' hC₀ Rzs htrieD
      lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD)).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega) le_rfl

/-- Public pointwise-friendly `CanonSymStep` for `canonRaiseRestStep`. -/
noncomputable def canonRaiseRestSymStepPtw (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀ Csym libD [])
    (htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (L'' : ℕ) (hkD : degExp s₀ ≤ kD)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i]) :
    CanonSymStep
      (canonRaiseRestStep s₀ kD Dg hH' hC₀
        (fun a => (Rzs a).toOuterWireRealization) hkD L'')
      lib (1 * 1)
      (4 * 2 ^ kD + canonRestOpos kD Csym)
      (canonRestHc kD H' C₀ Csym * 1 ^ 2 * (Nat.clog 2 1 + 2) +
        1 * (2 * 2 ^ kD + 2 * 2 ^ kD * 1))
      (max 1 (canonRestMc kD H' C₀ Csym * 1 ^ 2 * (Nat.clog 2 1 + 2)))
      (max 2 (max 2 Csym))
      ((restWidthConst kD H' C₀ + 1) * 1)
      64 :=
  (canonRaiseRestSymStepPtwBundle s₀ kD Dg hH' hC₀ Rzs htrieD L'' hkD
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).toCanonSymStep

lemma canonRaiseRestSymStepPtw_ops_ptw_le (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀ Csym libD [])
    (htrieD : ∀ a v₀ ι₀, ((Rzs a).Kprog ι₀ v₀).trie = [])
    (L'' : ℕ) (hkD : degExp s₀ ≤ kD)
    (lib : List TermCircuit) (libEq libOffB libOffD : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib[libOffD + i]? = some libD[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ degExp s₀ ∧ cf.G.L = kD + L'') (b : cf.G.Arc → ℕ)
    (ι : (canonRaiseRestStep s₀ kD Dg hH' hC₀
      (fun a => (Rzs a).toOuterWireRealization) hkD L'').Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonRaiseRestStep s₀ kD Dg hH' hC₀
      (fun a => (Rzs a).toOuterWireRealization) hkD L'').next cf h b ι).G.Pos) :
    (((canonRaiseRestSymStepPtw s₀ kD Dg hH' hC₀ Rzs htrieD L'' hkD
      lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).compile cf h b ι C).p w).ops.length ≤
      (4 * 2 ^ kD + canonRestOpos kD Csym) + M0 :=
  ((canonRaiseRestSymStepPtwBundle s₀ kD Dg hH' hC₀ Rzs htrieD L'' hkD
    lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).ops_ptw_le cf h b ι C hC w).trans_eq
    (congrArg ((4 * 2 ^ kD + canonRestOpos kD Csym) + ·) (one_mul _))

def canonPtwDeg1 (m : ℕ) : ℕ := lanePackBigK (2 ^ m) * 2 ^ m
def canonPtwDeg2 (m : ℕ) : ℕ := 2 ^ m + canonPtwDeg1 m
def canonPtwDeg3 (m : ℕ) : ℕ := canonPtwDeg2 m * lanePackQ (2 ^ m)
def canonPtwDeg4 (m : ℕ) : ℕ := canonPtwDeg3 m + canonPtwDeg3 m
def canonPtwSitesBound (m : ℕ) : ℕ :=
  2 * (2 ^ m * lanePackQ (2 ^ m)) + 2 * 2 ^ m + canonPtwDeg4 m + 2
def canonPtwDeg5 (m : ℕ) : ℕ := canonPtwDeg4 m + 8 * canonPtwSitesBound m
def canonPtwDeg6 (m : ℕ) : ℕ := canonPackF6 m * canonPtwDeg5 m
def canonPtwDeg7 (m : ℕ) : ℕ := canonPtwDeg6 m + lanePackDPrime m
def canonPtwDeg8 (m : ℕ) : ℕ := canonPtwDeg7 m * lanePackDPrime m

def canonPtwPackMid (m Csym : ℕ) : ℕ :=
  lanePackBigK (2 ^ m) * (2 ^ m + 2 ^ m) +
    (canonPtwDeg1 m + canonPtwDeg1 m) +
    (canonPtwDeg2 m + canonPtwDeg2 m) * lanePackQ (2 ^ m) +
    (canonPtwDeg3 m + canonPtwDeg3 m) +
    (canonPtwSitesBound m * (20 + Csym) + (canonPtwDeg4 m + canonPtwDeg4 m))

def canonPtwPackOpos (m Csym : ℕ) : ℕ :=
  canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
    (canonPtwDeg6 m + canonPtwDeg6 m) +
    (canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m +
    (canonPtwDeg8 m + canonPtwDeg8 m)

lemma canonPtwSlots_flip_outDeg_le {sh : FGShape} (S : CanonSlots sh)
    (rev : sh.Arc → Prop) [DecidablePred rev] (p : sh.Pos) :
    (S.flip rev).outDeg p ≤ S.outDeg p + S.inDeg p := by
  have h1 : (S.flip rev).outDeg p =
      Fintype.card {e : (sh.flipShape rev).Arc // (sh.flipShape rev).src e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr ((S.flip rev).outSlots p)
  have h2 : S.outDeg p = Fintype.card {e : sh.Arc // sh.src e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr (S.outSlots p)
  have h3 : S.inDeg p = Fintype.card {e : sh.Arc // sh.dst e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr (S.inSlots p)
  rw [h1, h2, h3, ← Fintype.card_sum]
  refine Fintype.card_le_of_injective
    (fun ⟨e, he⟩ => if h : rev e then
      Sum.inr ⟨e, by simpa [FGShape.flipShape, h] using he⟩
    else Sum.inl ⟨e, by simpa [FGShape.flipShape, h] using he⟩) ?_
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  dsimp only at h
  by_cases h1 : rev e₁ <;> by_cases h2 : rev e₂
  · rw [dif_pos h1, dif_pos h2] at h
    exact Subtype.ext (congrArg (fun x : {e : sh.Arc // sh.dst e = p} => x.1) (Sum.inr.inj h))
  · rw [dif_pos h1, dif_neg h2] at h; cases h
  · rw [dif_neg h1, dif_pos h2] at h; cases h
  · rw [dif_neg h1, dif_neg h2] at h
    exact Subtype.ext (congrArg (fun x : {e : sh.Arc // sh.src e = p} => x.1) (Sum.inl.inj h))

lemma canonPtwSlots_flip_inDeg_le {sh : FGShape} (S : CanonSlots sh)
    (rev : sh.Arc → Prop) [DecidablePred rev] (p : sh.Pos) :
    (S.flip rev).inDeg p ≤ S.inDeg p + S.outDeg p := by
  have h1 : (S.flip rev).inDeg p =
      Fintype.card {e : (sh.flipShape rev).Arc // (sh.flipShape rev).dst e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr ((S.flip rev).inSlots p)
  have h2 : S.inDeg p = Fintype.card {e : sh.Arc // sh.dst e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr (S.inSlots p)
  have h3 : S.outDeg p = Fintype.card {e : sh.Arc // sh.src e = p} := by
    simpa [Fintype.card_fin] using Fintype.card_congr (S.outSlots p)
  rw [h1, h2, h3, ← Fintype.card_sum]
  refine Fintype.card_le_of_injective
    (fun ⟨e, he⟩ => if h : rev e then
      Sum.inr ⟨e, by simpa [FGShape.flipShape, h] using he⟩
    else Sum.inl ⟨e, by simpa [FGShape.flipShape, h] using he⟩) ?_
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  dsimp only at h
  by_cases h1 : rev e₁ <;> by_cases h2 : rev e₂
  · rw [dif_pos h1, dif_pos h2] at h
    exact Subtype.ext (congrArg (fun x : {e : sh.Arc // sh.src e = p} => x.1) (Sum.inr.inj h))
  · rw [dif_pos h1, dif_neg h2] at h; cases h
  · rw [dif_neg h1, dif_pos h2] at h; cases h
  · rw [dif_neg h1, dif_neg h2] at h
    exact Subtype.ext (congrArg (fun x : {e : sh.Arc // sh.dst e = p} => x.1) (Sum.inl.inj h))

lemma canonPtwSixSiteInc_le (v : six_site_net.V) :
    (incDemSrc six_site_net v).length + (incDemDst six_site_net v).length +
      (incSupSrc six_site_net v).length + (incSupDst six_site_net v).length ≤ 20 := by
  have h1 : (incDemSrc six_site_net v).length ≤ 2 := by
    rw [incDemSrc, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have h2 : (incDemDst six_site_net v).length ≤ 2 := by
    rw [incDemDst, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have h3 : (incSupSrc six_site_net v).length ≤ 8 := by
    rw [incSupSrc, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  have h4 : (incSupDst six_site_net v).length ≤ 8 := by
    rw [incSupDst, Finset.length_toList]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
  omega

lemma canonPtwFilterMap_len_le {α β : Type*} (l : List α) (f : α → Option β) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hfx : f x with
    | none => simp only [List.filterMap_cons, hfx, List.length_cons]; omega
    | some _ => simp only [List.filterMap_cons, hfx, List.length_cons]; omega

lemma canonPtwFilterMap_nodup {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → Option β) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, has⟩
    cases hf : f a with
    | none => simpa [List.filterMap_cons, hf] using ih has
    | some b =>
      simp only [List.filterMap_cons, hf, List.nodup_cons, List.mem_filterMap]
      refine ⟨?_, ih has⟩
      rintro ⟨x, hx, hfx⟩
      exact ha (hinj a x b hf hfx ▸ hx)

lemma canonPtwFlatMap_len_le {α β : Type*} (l : List α) (g : α → List β)
    {k : ℕ} (hg : ∀ a ∈ l, (g a).length ≤ k) :
    (l.flatMap g).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    calc (g a).length + (as.flatMap g).length
        ≤ k + k * as.length :=
          Nat.add_le_add (hg a (by simp)) (ih fun x hx => hg x (by simp [hx]))
      _ = k * (as.length + 1) := by ring

lemma canonPtwInc_nodup {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) {n : ℕ} (f : Fin n → Fin 6) :
    ((canonPackSites P S S4 p).flatMap fun v =>
      (List.finRange n).filterMap fun x =>
        if h : f x = v.1.2 then
          some (⟨⟨v.1.1, x⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩ :
            {z : Σ _ : P.Piece, Fin n // canonPackSite P S z.1 (f z.2) = p})
        else none).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
  · refine canonPtwFilterMap_nodup (List.nodup_finRange n) _ fun x1 x2 y h1 h2 => ?_
    by_cases hf1 : f x1 = v.1.2
    · rw [dif_pos hf1] at h1
      by_cases hf2 : f x2 = v.1.2
      · rw [dif_pos hf2] at h2
        exact congrArg (fun z : {z : Σ _ : P.Piece, Fin n //
            canonPackSite P S z.1 (f z.2) = p} => z.1.2)
          ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      · rw [dif_neg hf2] at h2; cases h2
    · rw [dif_neg hf1] at h1; cases h1
  · exact (canonPackSites_nodup P S S4 p).imp fun {v1 v2} hv y hy1 hy2 => by
      rw [List.mem_filterMap] at hy1 hy2
      obtain ⟨x1, _, hx1⟩ := hy1; obtain ⟨x2, _, hx2⟩ := hy2
      by_cases hf1 : f x1 = v1.1.2
      · rw [dif_pos hf1] at hx1
        by_cases hf2 : f x2 = v2.1.2
        · rw [dif_pos hf2] at hx2
          have hy := (Option.some.inj hx1).trans (Option.some.inj hx2).symm
          have hγ : v1.1.1 = v2.1.1 := congrArg (fun z => z.1.1) hy
          have hx : x1 = x2 := congrArg (fun z => z.1.2) hy
          have hs : v1.1.2 = v2.1.2 := hf1.symm.trans (hx ▸ hf2)
          exact hv (Subtype.ext (Sigma.ext hγ (heq_of_eq hs)))
        · rw [dif_neg hf2] at hx2; cases hx2
      · rw [dif_neg hf1] at hx1; cases hx1

lemma canonPtwInc_mem {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (S4 : CanonSlots (P.phase3b S).shape) (p : P.Phase1Pos) {n : ℕ} (f : Fin n → Fin 6)
    (x : {x : Σ _ : P.Piece, Fin n // canonPackSite P S x.1 (f x.2) = p}) :
    x ∈ (canonPackSites P S S4 p).flatMap fun v =>
      (List.finRange n).filterMap fun i =>
        if h : f i = v.1.2 then
          some ⟨⟨v.1.1, i⟩, (congrArg (canonPackSite P S v.1.1) h).trans v.2⟩
        else none := by
  rcases x with ⟨⟨γ, i⟩, hi⟩
  refine List.mem_flatMap.mpr ⟨⟨⟨γ, f i⟩, hi⟩, canonPackSites_mem P S S4 p ⟨⟨γ, f i⟩, hi⟩,
    List.mem_filterMap.mpr ⟨i, List.mem_finRange _, ?_⟩⟩
  dsimp only
  rw [dif_pos rfl]

private lemma canonPtwPack_ops_4 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    (lib : List TermCircuit) (libEq : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let S4 := canonPackS4 P S
    let C4 := canonPackC4 P b lib libEq heqLib hLibOK C
    (∀ p, S4.outDeg p ≤ canonPtwDeg4 m) ∧
    (∀ p, S4.inDeg p ≤ canonPtwDeg4 m) ∧
    (∀ v, (C4.p v).ops.length ≤
      (canonPtwDeg3 m + canonPtwDeg3 m) +
        ((canonPtwDeg2 m + canonPtwDeg2 m) * lanePackQ (2 ^ m) +
          ((canonPtwDeg1 m + canonPtwDeg1 m) +
            (lanePackBigK (2 ^ m) * (2 ^ m + 2 ^ m) + lanePackBigK (2 ^ m) * M0)))) := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b
  let S0 := laneCanonSlots cf.G b
  let S1 := canonPackS1 P b
  let S2 := canonPackS2 P S
  let S3 := canonPackS3 P S
  let S4 := canonPackS4 P S
  have hm : P.m = m := rfl
  have hd0_out : ∀ v, S0.outDeg v ≤ 2 ^ m := fun _ => by
    dsimp only [S0, laneCanonSlots]; exact le_of_eq hd
  have hd0_in : ∀ v, S0.inDeg v ≤ 2 ^ m := fun _ => by
    dsimp only [S0, laneCanonSlots]; exact le_of_eq hd
  have hch1 : ∀ p, (canonPack1Children P p).length ≤ lanePackBigK (2 ^ m) := fun p =>
    (canonPack1Children_length_le P p).trans (by rw [hm])
  have hd1_out : ∀ p, S1.outDeg p ≤ canonPtwDeg1 m := fun p => by
    have hm1 := S0.merge_outDeg_le P.phase1Map (canonPack1Children P)
      (canonPack1Children_nodup P) (canonPack1Children_mem P) p
    have hsum : (∑ i : Fin (canonPack1Children P p).length,
        S0.outDeg ((canonPack1Children P p)[i.val]'i.isLt).1) ≤
        (canonPack1Children P p).length * 2 ^ m := by
      calc _ ≤ ∑ _ : Fin (canonPack1Children P p).length, 2 ^ m :=
            Finset.sum_le_sum fun i _ => hd0_out _
        _ = (canonPack1Children P p).length * 2 ^ m := by simp
    exact hm1.trans (hsum.trans (Nat.mul_le_mul_right _ (hch1 p)))
  have hd1_in : ∀ p, S1.inDeg p ≤ canonPtwDeg1 m := fun p => by
    have hm1 := S0.merge_inDeg_le P.phase1Map (canonPack1Children P)
      (canonPack1Children_nodup P) (canonPack1Children_mem P) p
    have hsum : (∑ i : Fin (canonPack1Children P p).length,
        S0.inDeg ((canonPack1Children P p)[i.val]'i.isLt).1) ≤
        (canonPack1Children P p).length * 2 ^ m := by
      calc _ ≤ ∑ _ : Fin (canonPack1Children P p).length, 2 ^ m :=
            Finset.sum_le_sum fun i _ => hd0_in _
        _ = (canonPack1Children P p).length * 2 ^ m := by simp
    exact hm1.trans (hsum.trans (Nat.mul_le_mul_right _ (hch1 p)))
  have hd2_out : ∀ u, S2.outDeg u ≤ canonPtwDeg2 m := fun u =>
    S1.coarsen_outDeg_le (P.phase2Src S) (P.phase2Dst S) (P.phase2 S).b
      (canonPhase2OutList P S S1) (canonPhase2OutList_nodup P S S1)
      (canonPhase2OutList_mem P S S1) (canonPhase2InList P S S1)
      (canonPhase2InList_nodup P S S1) (canonPhase2InList_mem P S S1)
      (fun u' => (canonPhase2OutList_length_le P S S1 u').trans
        (by rw [hd]; exact Nat.add_le_add_left (hd1_out u') _)) u
  have hd2_in : ∀ u, S2.inDeg u ≤ canonPtwDeg2 m := fun u =>
    S1.coarsen_inDeg_le (P.phase2Src S) (P.phase2Dst S) (P.phase2 S).b
      (canonPhase2OutList P S S1) (canonPhase2OutList_nodup P S S1)
      (canonPhase2OutList_mem P S S1) (canonPhase2InList P S S1)
      (canonPhase2InList_nodup P S S1) (canonPhase2InList_mem P S S1)
      (fun u' => (canonPhase2InList_length_le P S S1 u').trans
        (by rw [hd]; exact Nat.add_le_add_left (hd1_in u') _)) u
  have hk3 : ∀ c, (canonPhase3Fine P S c).length ≤ lanePackQ (2 ^ m) := fun c =>
    (canonPhase3Fine_length_le P S c).trans (by rw [hm])
  have hd3_out : ∀ u, S3.outDeg u ≤ canonPtwDeg3 m := fun u =>
    S2.refine_outDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_out hk3 u
  have hd3_in : ∀ u, S3.inDeg u ≤ canonPtwDeg3 m := fun u =>
    S2.refine_inDeg_le (P.pieceGroup S) (P.pieceWidth S) (canonPhase3Fine P S)
      (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S) hd2_in hk3 u
  have hd4_out : ∀ u, S4.outDeg u ≤ canonPtwDeg4 m := fun u =>
    (@canonPtwSlots_flip_outDeg_le _ S3 (P.cdRev S) (P.decCdRev S) u).trans
      (Nat.add_le_add (hd3_out u) (hd3_in u))
  have hd4_in : ∀ u, S4.inDeg u ≤ canonPtwDeg4 m := fun u =>
    (@canonPtwSlots_flip_inDeg_le _ S3 (P.cdRev S) (P.decCdRev S) u).trans
      (Nat.add_le_add (hd3_in u) (hd3_out u))
  have hW : ∀ f, S.b f ≤ maxWidth b := (maxWidth_le_iff b _).1 le_rfl
  have hpw : ∀ a, P.pieceWidth S a ≤ 2 * maxWidth b + 1 := by
    rintro (⟨β, q⟩ | e')
    · exact P.pieceDem_zero_le S hW (β, q)
    · rw [LanePackSetup.pieceWidth, P.phase2_b_inr]
      exact (hW _).trans (by omega)
  have B1 : FlatStepBound (canonPackSt1 P b lib libEq hLibOK) (lanePackBigK (2 ^ m)) 0
      (2 ^ m + 2 ^ m) (lanePackBigK (2 ^ m) * 2 ^ m * maxWidth b) (maxWidth b) 2 :=
    flatStepBound_merge S0 P.phase1Map (canonPack1Children P)
      (canonPack1Children_nodup P) (canonPack1Children_mem P) lib libEq hLibOK hch1 hd0_out hd0_in
      (fun e => hW e)
  have B2 : FlatStepBound (canonPackSt2 P (packDummy b) lib libEq hLibOK) 1 0
      (canonPtwDeg1 m + canonPtwDeg1 m) 0 (maxWidth b) 2 :=
    flatStepBound_coarsen S1 (P.bundleGroup S) (P.phase2Src S) (P.phase2Dst S)
      (P.phase2_src_compat S) (P.phase2_dst_compat S) (P.phase2 S).b
      (canonPhase2OutList P S S1) (canonPhase2OutList_nodup P S S1) (canonPhase2OutList_mem P S S1)
      (canonPhase2InList P S S1) (canonPhase2InList_nodup P S S1) (canonPhase2InList_mem P S S1)
      (canonPhase2Fine P S) (canonPhase2Fine_nodup P S) (canonPhase2Fine_mem P S)
      (canonPhase2_hsum P S) lib libEq hLibOK hd1_out hd1_in
      (fun e => hW e.1)
  have B3 : FlatStepBound (canonPackSt3 P (packDummy b) lib libEq hLibOK) 1 0
      ((canonPtwDeg2 m + canonPtwDeg2 m) * lanePackQ (2 ^ m)) 0 (2 * maxWidth b + 1) 2 :=
    flatStepBound_refine S2 (P.pieceGroup S) (P.pieceWidth S)
      (canonPhase3Fine P S) (canonPhase3Fine_nodup P S) (canonPhase3Fine_mem P S)
      (canonPhase3_hsum P S) lib libEq hLibOK hd2_out hd2_in hk3 hpw
  have B4 : FlatStepBound (canonPackSt4 P (packDummy b) lib libEq hLibOK) 1 0
      (canonPtwDeg3 m + canonPtwDeg3 m) 0 (2 * maxWidth b + 1) 2 :=
    @flatStepBound_flip _ S3 (P.cdRev S) (P.decCdRev S) lib libEq hLibOK
      _ _ _ hd3_out hd3_in (fun e => hpw e)
  have o1 : ∀ v, ((canonPackC1 P b lib libEq heqLib hLibOK C).p v).ops.length ≤
      lanePackBigK (2 ^ m) * (2 ^ m + 2 ^ m) + lanePackBigK (2 ^ m) * M0 := fun v => by
    dsimp only [canonPackC1]
    exact congrFactors_p_ops_le (by
      simpa only [zero_add] using flatStepBound_ops_ptw_le B1 heqLib hLibOK C hC v)
  have o2 : ∀ v, ((canonPackC2 P b lib libEq heqLib hLibOK C).p v).ops.length ≤
      (canonPtwDeg1 m + canonPtwDeg1 m) +
        (lanePackBigK (2 ^ m) * (2 ^ m + 2 ^ m) + lanePackBigK (2 ^ m) * M0) := fun v => by
    dsimp only [canonPackC2]
    exact congrFactors_p_ops_le (by
      simpa only [zero_add, one_mul] using flatStepBound_ops_ptw_le B2 heqLib hLibOK _ o1 v)
  have o3 : ∀ v, ((canonPackC3 P b lib libEq heqLib hLibOK C).p v).ops.length ≤
      (canonPtwDeg2 m + canonPtwDeg2 m) * lanePackQ (2 ^ m) +
        ((canonPtwDeg1 m + canonPtwDeg1 m) +
          (lanePackBigK (2 ^ m) * (2 ^ m + 2 ^ m) + lanePackBigK (2 ^ m) * M0)) := fun v => by
    dsimp only [canonPackC3]
    exact congrFactors_p_ops_le (by
      simpa only [zero_add, one_mul] using flatStepBound_ops_ptw_le B3 heqLib hLibOK _ o2 v)
  refine ⟨hd4_out, hd4_in, fun v => ?_⟩
  dsimp only [canonPackC4]
  exact congrFactors_p_ops_le (by
    simpa only [zero_add, one_mul] using flatStepBound_ops_ptw_le B4 heqLib hLibOK _ o3 v)

private lemma canonPtwPack_ops_5 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let S5 := canonPackS5 P Rs S ι
    let C5 := canonPackC5 P b Rs ι lib libEq libOff₆ heqLib hLibOK hLib₆ C
    (∀ p, S5.outDeg p ≤ canonPtwDeg5 m) ∧
    (∀ p, S5.inDeg p ≤ canonPtwDeg5 m) ∧
    (∀ v, (C5.p v).ops.length ≤ canonPtwPackMid m Csym + lanePackBigK (2 ^ m) * M0) := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b
  let S4 := canonPackS4 P S
  let Rz := fun a => (Rs a).toOuterWireRealization
  let Rs' : ∀ γ : P.Piece, SymOuterWireRealization six_site_net (canonPieceDem P S γ)
      (63 / 32) C₀ Csym lib₆ [] := fun γ => Rs (canonPieceDem P S γ)
  let Pl' := (canonPackPlacement P Rz S).toDummy
  have hm : P.m = m := rfl
  have h4 := canonPtwPack_ops_4 cf m L'' hd hL b lib libEq heqLib hLibOK C hC
  have hd4_out := h4.1
  have hd4_in := h4.2.1
  have o4 := h4.2.2
  have hSit : ∀ p, (canonPackSites P S S4 p).length ≤ canonPtwSitesBound m := fun p => by
    have hs := canonPackSites_length_le P S S4 hd4_in p
    simpa [canonPtwSitesBound, hd, hm, canonPtwDeg4] using hs
  have hSupOutLen : ∀ p, (canonPackSupOut P S S4 p).length ≤ 8 * canonPtwSitesBound m :=
    fun p => by
      unfold canonPackSupOut
      refine (canonPtwFlatMap_len_le _ _ (k := 8) fun v _ =>
        (canonPtwFilterMap_len_le _ _).trans (by dsimp [six_site_net]; simp)).trans ?_
      exact Nat.mul_le_mul_left 8 (hSit p)
  have hSupInLen : ∀ p, (canonPackSupIn P S S4 p).length ≤ 8 * canonPtwSitesBound m :=
    fun p => by
      unfold canonPackSupIn
      refine (canonPtwFlatMap_len_le _ _ (k := 8) fun v _ =>
        (canonPtwFilterMap_len_le _ _).trans (by dsimp [six_site_net]; simp)).trans ?_
      exact Nat.mul_le_mul_left 8 (hSit p)
  have hDemULen : ∀ p, (canonPackDemU P S S4 p).length ≤ 2 * canonPtwSitesBound m :=
    fun p => by
      unfold canonPackDemU
      refine (canonPtwFlatMap_len_le _ _ (k := 2) fun v _ =>
        (canonPtwFilterMap_len_le _ _).trans (by dsimp [six_site_net]; simp)).trans ?_
      exact Nat.mul_le_mul_left 2 (hSit p)
  have hDemWLen : ∀ p, (canonPackDemW P S S4 p).length ≤ 2 * canonPtwSitesBound m :=
    fun p => by
      unfold canonPackDemW
      refine (canonPtwFlatMap_len_le _ _ (k := 2) fun v _ =>
        (canonPtwFilterMap_len_le _ _).trans (by dsimp [six_site_net]; simp)).trans ?_
      exact Nat.mul_le_mul_left 2 (hSit p)
  have hd5_out : ∀ p, (canonPackS5 P Rs S ι).outDeg p ≤ canonPtwDeg5 m := fun p =>
    (S4.subst_outDeg_le Pl' ι (canonPackSupOut P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
      (canonPackSupIn P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supDst) p).trans
      (Nat.add_le_add (hd4_out p) (hSupOutLen p))
  have hd5_in : ∀ p, (canonPackS5 P Rs S ι).inDeg p ≤ canonPtwDeg5 m := fun p =>
    (S4.subst_inDeg_le Pl' ι (canonPackSupOut P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
      (canonPackSupIn P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supDst) p).trans
      (Nat.add_le_add (hd4_in p) (hSupInLen p))
  have hSl : ∀ p (v : {v : (familyLocal fun γ : P.Piece =>
      (Rs' γ).toOuterWireRealization).V // Pl'.site v = p}),
      (incDemSrc six_site_net v.1.2).length + (incDemDst six_site_net v.1.2).length +
      (incSupSrc six_site_net v.1.2).length + (incSupDst six_site_net v.1.2).length ≤ 20 :=
    fun _ v => canonPtwSixSiteInc_le v.1.2
  have B5 : FlatStepBound
      (canonPackSt5 P Rs (packDummy b) ι lib libEq libOff₆ heqLib hLibOK hLib₆)
      1 (canonPtwSitesBound m * (20 + Csym)) (canonPtwDeg4 m + canonPtwDeg4 m)
      ((2 * canonPtwSitesBound m + 2 * canonPtwSitesBound m) *
          (Finset.univ.sup fun γ : P.Piece => maxDem six_site_net (canonPieceDem P S γ)) +
        canonPtwSitesBound m * (20 * max
          (Finset.univ.sup fun γ : P.Piece => maxDem six_site_net (canonPieceDem P S γ))
          (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2) +
          Csym * ((Finset.univ.sup fun γ : P.Piece =>
            maxDem six_site_net (canonPieceDem P S γ)) + 1) ^ 2 *
            (Nat.clog 2 ((Finset.univ.sup fun γ : P.Piece =>
              maxDem six_site_net (canonPieceDem P S γ)) + 2) + 2)))
      (max (max (max
        (Finset.univ.sup fun γ : P.Piece => maxDem six_site_net (canonPieceDem P S γ))
        (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2))
        (Finset.univ.sup fun e => (P.phase3b S).shape.b e))
        (Csym * ((Finset.univ.sup fun γ : P.Piece =>
          maxDem six_site_net (canonPieceDem P S γ)) + 1) ^ 2 *
          (Nat.clog 2 ((Finset.univ.sup fun γ : P.Piece =>
            maxDem six_site_net (canonPieceDem P S γ)) + 2) + 2)))
      (max 2 Csym) :=
    flatStepBound_subst S4 Rs' (fun _ v₀ ιγ => (Rs _).Kprog_trie ιγ v₀)
      Pl' ι (canonPackSupOut P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supSrc)
      (canonPackSupIn P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.supDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.supDst)
      (canonPackDemU P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.demSrc)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demSrc)
      (canonPackDemW P S S4)
      (fun p => canonPackInc_nodup P S S4 p six_site_net.demDst)
      (fun p => canonPackInc_mem P S S4 p six_site_net.demDst)
      (canonPackSites P S S4) (canonPackSites_nodup P S S4) (canonPackSites_mem P S S4)
      lib libEq libOff₆ heqLib hLibOK hLib₆
      (S_cnt := canonPtwSitesBound m) (D_u := 2 * canonPtwSitesBound m)
      (D_w := 2 * canonPtwSitesBound m) (D_out := canonPtwDeg4 m) (D_in := canonPtwDeg4 m)
      (L_sl := 20)
      (M_dem := Finset.univ.sup fun γ : P.Piece => maxDem six_site_net (canonPieceDem P S γ))
      (W_sup := Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
      (W_old := Finset.univ.sup fun e => (P.phase3b S).shape.b e)
      hSit hDemULen hDemWLen hd4_out hd4_in hSl
      (fun γ => Finset.le_sup (f := fun γ' => maxDem six_site_net (canonPieceDem P S γ'))
        (Finset.mem_univ γ))
      (fun γ e => Finset.le_sup
        (f := fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
        (Finset.mem_univ (γ, e)))
      (fun e => Finset.le_sup (f := fun e' => (P.phase3b S).shape.b e') (Finset.mem_univ e))
  refine ⟨hd5_out, hd5_in, fun v => ?_⟩
  dsimp only [canonPackC5]
  refine congrFactors_p_ops_le ?_
  dsimp only [P] at B5
  have hb := flatStepBound_ops_ptw_le B5 heqLib hLibOK _ o4 v
  dsimp only [canonPtwPackMid] at hb ⊢
  omega

private lemma canonPtwPack_deg_6 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool)
    (hd5_out : ∀ p, (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι).outDeg p ≤
      canonPtwDeg5 m)
    (hd5_in : ∀ p, (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι).inDeg p ≤
      canonPtwDeg5 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S6 := canonPackS6 P Rs (packDummy b) ι ℓ
    (∀ p, S6.outDeg p ≤ canonPtwDeg6 m) ∧ (∀ p, S6.inDeg p ≤ canonPtwDeg6 m) := by
  intro P S6
  let S := packDummy b
  let S5 := canonPackS5 P Rs S ι
  have hm : P.m = m := rfl
  have hch6 : ∀ p, (canonPack6Children P S ℓ p).length ≤ canonPackF6 m := fun p =>
    (canonPack6Children_length_le P P.roleCounts S ℓ p).trans
      (by dsimp only [canonPackF6]; rw [hm])
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have hm6 := S5.merge_outDeg_le (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ)
      (canonPack6Children_nodup P S ℓ) (canonPack6Children_mem P S ℓ) p
    have hsum : (∑ i : Fin (canonPack6Children P S ℓ p).length,
        S5.outDeg ((canonPack6Children P S ℓ p)[i.val]'i.isLt).1) ≤
        (canonPack6Children P S ℓ p).length * canonPtwDeg5 m := by
      calc _ ≤ ∑ _ : Fin (canonPack6Children P S ℓ p).length, canonPtwDeg5 m :=
            Finset.sum_le_sum fun i _ => hd5_out _
        _ = (canonPack6Children P S ℓ p).length * canonPtwDeg5 m := by simp
    exact hm6.trans (hsum.trans (Nat.mul_le_mul_right _ (hch6 p)))
  · have hm6 := S5.merge_inDeg_le (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ)
      (canonPack6Children_nodup P S ℓ) (canonPack6Children_mem P S ℓ) p
    have hsum : (∑ i : Fin (canonPack6Children P S ℓ p).length,
        S5.inDeg ((canonPack6Children P S ℓ p)[i.val]'i.isLt).1) ≤
        (canonPack6Children P S ℓ p).length * canonPtwDeg5 m := by
      calc _ ≤ ∑ _ : Fin (canonPack6Children P S ℓ p).length, canonPtwDeg5 m :=
            Finset.sum_le_sum fun i _ => hd5_in _
        _ = (canonPack6Children P S ℓ p).length * canonPtwDeg5 m := by simp
    exact hm6.trans (hsum.trans (Nat.mul_le_mul_right _ (hch6 p)))

private lemma canonPtwPack_B6 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    (hd5_out : ∀ p, (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι).outDeg p ≤
      canonPtwDeg5 m)
    (hd5_in : ∀ p, (canonPackS5 (canonPackSetup cf.G hd hL cf.eX) Rs (packDummy b) ι).inDeg p ≤
      canonPtwDeg5 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let W5 := max (Finset.univ.sup fun e => (P.phase3b S).shape.b e)
      (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
    FlatStepBound (canonPackSt6 P Rs S ι ℓ lib libEq hLibOK)
      (canonPackF6 m) 0 (canonPtwDeg5 m + canonPtwDeg5 m)
      (canonPackF6 m * canonPtwDeg5 m * W5) W5 2 := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b
  let Rz := fun a => (Rs a).toOuterWireRealization
  let S5 := canonPackS5 P Rs S ι
  let Pl' := (canonPackPlacement P Rz S).toDummy
  have hm : P.m = m := rfl
  have hch6 : ∀ p, (canonPack6Children P S ℓ p).length ≤ canonPackF6 m := fun p =>
    (canonPack6Children_length_le P P.roleCounts S ℓ p).trans
      (by dsimp only [canonPackF6]; rw [hm])
  let S5Shape := (P.phase3b S).shape.substShape Pl' ι
  let W5 := max (Finset.univ.sup fun e => (P.phase3b S).shape.b e)
    (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
  have hb5 : ∀ e : S5Shape.Arc, S5Shape.b e ≤ W5 := by
    rintro (⟨e, _⟩ | ⟨γ, e⟩)
    · exact le_trans (Finset.le_sup (f := fun e' => (P.phase3b S).shape.b e')
        (Finset.mem_univ e)) (le_max_left _ _)
    · exact le_trans (Finset.le_sup
        (f := fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
        (Finset.mem_univ (γ, e))) (le_max_right _ _)
  exact flatStepBound_merge S5 (canonLayoutHost P S ℓ) (canonPack6Children P S ℓ)
    (canonPack6Children_nodup P S ℓ) (canonPack6Children_mem P S ℓ) lib libEq hLibOK
    hch6 hd5_out hd5_in (W_old := W5) hb5

private lemma canonPtwPack_deg_7 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool)
    (hd6_out : ∀ p, (canonPackS6 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).outDeg p ≤ canonPtwDeg6 m)
    (hd6_in : ∀ p, (canonPackS6 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).inDeg p ≤ canonPtwDeg6 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S7 := canonPackS7 P Rs (packDummy b) ι ℓ
    (∀ p, S7.outDeg p ≤ canonPtwDeg7 m) ∧ (∀ p, S7.inDeg p ≤ canonPtwDeg7 m) := by
  intro P S7
  let S6 := canonPackS6 P Rs (packDummy b) ι ℓ
  have hm : P.m = m := rfl
  refine ⟨fun p => ?_, fun p => ?_⟩
  · change S6.outDeg p + (canonPackPadOutList P ℓ p).length ≤ _
    exact Nat.add_le_add (hd6_out p) ((canonPackPadOutList_length_le P ℓ p).trans (by rw [hm]))
  · change S6.inDeg p + (canonPackPadInList P ℓ p).length ≤ _
    exact Nat.add_le_add (hd6_in p) ((canonPackPadInList_length_le P ℓ p).trans (by rw [hm]))

private lemma canonPtwPack_B7 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    (hd6_out : ∀ p, (canonPackS6 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).outDeg p ≤ canonPtwDeg6 m)
    (hd6_in : ∀ p, (canonPackS6 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).inDeg p ≤ canonPtwDeg6 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S := packDummy b
    let W5 := max (Finset.univ.sup fun e => (P.phase3b S).shape.b e)
      (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
    FlatStepBound (canonPackSt7 P Rs S ι ℓ lib libEq hLibOK)
      1 0 (canonPtwDeg6 m + canonPtwDeg6 m) 0 W5 2 := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let S := packDummy b
  let Rz := fun a => (Rs a).toOuterWireRealization
  let S6 := canonPackS6 P Rs S ι ℓ
  let Pl' := (canonPackPlacement P Rz S).toDummy
  let S5Shape := (P.phase3b S).shape.substShape Pl' ι
  let W5 := max (Finset.univ.sup fun e => (P.phase3b S).shape.b e)
    (Finset.univ.sup fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
  have hb5 : ∀ e : S5Shape.Arc, S5Shape.b e ≤ W5 := by
    rintro (⟨e, _⟩ | ⟨γ, e⟩)
    · exact le_trans (Finset.le_sup (f := fun e' => (P.phase3b S).shape.b e')
        (Finset.mem_univ e)) (le_max_left _ _)
    · exact le_trans (Finset.le_sup
        (f := fun p : P.Piece × six_site_net.E => (ι p.1).1.1 + (ι p.1).1.2 p.2)
        (Finset.mem_univ (γ, e))) (le_max_right _ _)
  exact flatStepBound_padZero S6 (P.PadZ ℓ) (fun z => (z.1.1, z.2))
    (fun z => (canonTagShift P z.1.1, z.2))
    (canonPackPadOutList P ℓ) (canonPackPadOutList_nodup P ℓ) (canonPackPadOutList_mem P ℓ)
    (canonPackPadInList P ℓ) (canonPackPadInList_nodup P ℓ) (canonPackPadInList_mem P ℓ)
    lib libEq hLibOK hd6_out hd6_in (W_old := W5) (fun ⟨e, _⟩ => hb5 e)

private lemma canonPtwPack_deg_8 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool)
    (hd7_out : ∀ p, (canonPackS7 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).outDeg p ≤ canonPtwDeg7 m)
    (hd7_in : ∀ p, (canonPackS7 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).inDeg p ≤ canonPtwDeg7 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S8 := canonPackS8 P hφ hc Rs (packDummy b) ι ℓ
    (∀ p, S8.outDeg p ≤ canonPtwDeg8 m) ∧ (∀ p, S8.inDeg p ≤ canonPtwDeg8 m) := by
  intro P hφ hc S8
  let Rz := fun a => (Rs a).toOuterWireRealization
  let S := packDummy b
  let S7 := canonPackS7 P Rs S ι ℓ
  have hm : P.m = m := rfl
  have hk8 : ∀ c, (canonPhase5Fine P Rz hφ hc S ι ℓ c).length ≤ lanePackDPrime m := fun c =>
    (canonPhase5Fine_length_le P Rz hφ hc S ι ℓ c).trans (by rw [hm])
  exact ⟨fun p => S7.refine_outDeg_le (canonPackArc P Rz hφ hc S ι ℓ)
      (canonPackWidth P Rz hφ hc S ι ℓ)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_mem P Rz hφ hc S ι ℓ) hd7_out hk8 p,
    fun p => S7.refine_inDeg_le (canonPackArc P Rz hφ hc S ι ℓ)
      (canonPackWidth P Rz hφ hc S ι ℓ)
      (canonPhase5Fine P Rz hφ hc S ι ℓ) (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ)
      (canonPhase5Fine_mem P Rz hφ hc S ι ℓ) hd7_in hk8 p⟩

private lemma canonPtwPack_B8 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    (hd7_out : ∀ p, (canonPackS7 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).outDeg p ≤ canonPtwDeg7 m)
    (hd7_in : ∀ p, (canonPackS7 (canonPackSetup cf.G hd hL cf.eX) Rs
      (packDummy b) ι ℓ).inDeg p ≤ canonPtwDeg7 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S := packDummy b
    let Rz := fun a => (Rs a).toOuterWireRealization
    FlatStepBound (canonPackSt8 P hφ hc Rs S ι ℓ lib libEq hLibOK)
      1 0 ((canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m) 0
      (Finset.univ.sup fun a => canonPackWidth P Rz hφ hc S ι ℓ a) 2 := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
  let hc := P.roleCounts
  let S := packDummy b
  let Rz := fun a => (Rs a).toOuterWireRealization
  let S7 := canonPackS7 P Rs S ι ℓ
  have hm : P.m = m := rfl
  have hk8 : ∀ c, (canonPhase5Fine P Rz hφ hc S ι ℓ c).length ≤ lanePackDPrime m := fun c =>
    (canonPhase5Fine_length_le P Rz hφ hc S ι ℓ c).trans (by rw [hm])
  exact flatStepBound_refine S7 (canonPackArc P Rz hφ hc S ι ℓ)
    (canonPackWidth P Rz hφ hc S ι ℓ) (canonPhase5Fine P Rz hφ hc S ι ℓ)
    (canonPhase5Fine_nodup P Rz hφ hc S ι ℓ) (canonPhase5Fine_mem P Rz hφ hc S ι ℓ)
    (canonPhase5_hsum P Rz hφ hc S ι ℓ) lib libEq hLibOK hd7_out hd7_in hk8
    (fun a => Finset.le_sup (f := fun a' => canonPackWidth P Rz hφ hc S ι ℓ a')
      (Finset.mem_univ a))

private lemma canonPtwPack_B9 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq : ℕ) (hLibOK : LibTrieOK lib [])
    (hd8_out : ∀ p, (canonPackS8 (canonPackSetup cf.G hd hL cf.eX)
      (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts Rs (packDummy b) ι ℓ).outDeg p ≤
      canonPtwDeg8 m)
    (hd8_in : ∀ p, (canonPackS8 (canonPackSetup cf.G hd hL cf.eX)
      (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts Rs (packDummy b) ι ℓ).inDeg p ≤
      canonPtwDeg8 m) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S := packDummy b
    let Rz := fun a => (Rs a).toOuterWireRealization
    FlatStepBound (canonPackSt9 P hφ hc Rs S ι ℓ lib libEq hLibOK)
      1 0 (canonPtwDeg8 m + canonPtwDeg8 m) 0
      (Finset.univ.sup fun a => canonPackWidth P Rz hφ hc S ι ℓ a) 2 := by
  let P := canonPackSetup cf.G hd hL cf.eX
  let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
  let hc := P.roleCounts
  let S := packDummy b
  let Rz := fun a => (Rs a).toOuterWireRealization
  exact flatStepBound_toLane (canonPackS8 P hφ hc Rs S ι ℓ) (canonPackedGraph P hφ hc ℓ)
    (Equiv.refl _) (Equiv.refl _)
    (canonPhase5_src P Rz hφ hc S ι ℓ) (canonPhase5_dst P Rz hφ hc S ι ℓ)
    lib libEq hLibOK hd8_out hd8_in
    (W_old := Finset.univ.sup fun a => canonPackWidth P Rz hφ hc S ι ℓ a)
    (fun e => Finset.le_sup (f := fun a' => canonPackWidth P Rz hφ hc S ι ℓ a')
      (Finset.mem_univ e))

private lemma ptw_arith_6 (m Csym M0 : ℕ) :
    0 + canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m) +
      canonPackF6 m * (canonPtwPackMid m Csym + lanePackBigK (2 ^ m) * M0) =
    canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
      canonPackFblk m * M0 := by unfold canonPackFblk; ring

private lemma ptw_arith_7 (m Csym M0 : ℕ) :
    0 + 1 * (canonPtwDeg6 m + canonPtwDeg6 m) +
      1 * (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
        canonPackFblk m * M0) =
    (canonPtwDeg6 m + canonPtwDeg6 m) +
      (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
        canonPackFblk m * M0) := by ring

private lemma ptw_arith_8 (m Csym M0 : ℕ) :
    0 + 1 * ((canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m) +
      1 * ((canonPtwDeg6 m + canonPtwDeg6 m) +
        (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
          canonPackFblk m * M0)) =
    (canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m +
      ((canonPtwDeg6 m + canonPtwDeg6 m) +
        (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
          canonPackFblk m * M0)) := by ring

private lemma ptw_arith_9 (m Csym M0 : ℕ) :
    0 + 1 * (canonPtwDeg8 m + canonPtwDeg8 m) +
      1 * ((canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m +
        ((canonPtwDeg6 m + canonPtwDeg6 m) +
          (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
            canonPackFblk m * M0))) =
    canonPtwPackOpos m Csym + canonPackFblk m * M0 := by dsimp only [canonPtwPackOpos]; ring

private lemma canonPtwPack_ops_6 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S6 := canonPackS6 P Rs (packDummy b) ι ℓ
    (∀ p, S6.outDeg p ≤ canonPtwDeg6 m) ∧ (∀ p, S6.inDeg p ≤ canonPtwDeg6 m) ∧
    ∀ v, ((canonPackC6 P b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C).p v).ops.length ≤
      canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
        canonPackFblk m * M0 := by
  intro P S6
  let C5 := canonPackC5 P b Rs ι lib libEq libOff₆ heqLib hLibOK hLib₆ C
  have h5 := canonPtwPack_ops_5 cf m L'' hd hL b Rs ι lib libEq libOff₆ heqLib hLibOK hLib₆ C hC
  have d6 := canonPtwPack_deg_6 cf m L'' hd hL b Rs ι ℓ h5.1 h5.2.1
  have B6 := canonPtwPack_B6 cf m L'' hd hL b Rs ι ℓ lib libEq hLibOK h5.1 h5.2.1
  refine ⟨d6.1, d6.2, fun v => ?_⟩
  dsimp only [canonPackC6]
  exact (flatStepBound_ops_ptw_le B6 heqLib hLibOK C5 h5.2.2 v).trans_eq (ptw_arith_6 m Csym M0)

private lemma canonPtwPack_ops_7 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let S7 := canonPackS7 P Rs (packDummy b) ι ℓ
    (∀ p, S7.outDeg p ≤ canonPtwDeg7 m) ∧ (∀ p, S7.inDeg p ≤ canonPtwDeg7 m) ∧
    ∀ v, ((canonPackC7 P b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C).p v).ops.length ≤
      (canonPtwDeg6 m + canonPtwDeg6 m) +
        (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
          canonPackFblk m * M0) := by
  intro P S7
  let C6 := canonPackC6 P b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C
  have h6 := canonPtwPack_ops_6 cf m L'' hd hL b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C hC
  have d7 := canonPtwPack_deg_7 cf m L'' hd hL b Rs ι ℓ h6.1 h6.2.1
  have B7 := canonPtwPack_B7 cf m L'' hd hL b Rs ι ℓ lib libEq hLibOK h6.1 h6.2.1
  refine ⟨d7.1, d7.2, fun v => ?_⟩
  dsimp only [canonPackC7]
  exact (flatStepBound_ops_ptw_le B7 heqLib hLibOK C6 h6.2.2 v).trans_eq (ptw_arith_7 m Csym M0)

private lemma canonPtwPack_ops_8 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool) (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let hφ := canonPackSetup_phiGood cf.G hd hL cf.eX
    let hc := P.roleCounts
    let S8 := canonPackS8 P hφ hc Rs (packDummy b) ι ℓ
    (∀ p, S8.outDeg p ≤ canonPtwDeg8 m) ∧ (∀ p, S8.inDeg p ≤ canonPtwDeg8 m) ∧
    ∀ v, ((canonPackC8 P hφ hc b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C).p v).ops.length ≤
      (canonPtwDeg7 m + canonPtwDeg7 m) * lanePackDPrime m +
        ((canonPtwDeg6 m + canonPtwDeg6 m) +
          (canonPackF6 m * (canonPtwDeg5 m + canonPtwDeg5 m + canonPtwPackMid m Csym) +
            canonPackFblk m * M0)) := by
  intro P hφ hc S8
  let C7 := canonPackC7 P b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C
  have h7 := canonPtwPack_ops_7 cf m L'' hd hL b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C hC
  have d8 := canonPtwPack_deg_8 cf m L'' hd hL b Rs ι ℓ h7.1 h7.2.1
  have B8 := canonPtwPack_B8 cf m L'' hd hL b Rs ι ℓ lib libEq hLibOK h7.1 h7.2.1
  refine ⟨d8.1, d8.2, fun v => ?_⟩
  dsimp only [canonPackC8]
  exact (flatStepBound_ops_ptw_le B8 heqLib hLibOK C7 h7.2.2 v).trans_eq (ptw_arith_8 m Csym M0)

private lemma canonPtwPack_compileAux_p (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (P : LanePackSetup cf.G) (hP : P = canonPackSetup cf.G hd hL cf.eX)
    (hφ : P.PhiGood) (hhφ : hφ ≍ canonPackSetup_phiGood cf.G hd hL cf.eX)
    (hc : P.RoleCounts) (hhc : hc ≍ (canonPackSetup cf.G hd hL cf.eX).roleCounts)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ι' : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (hι : ι ≍ ι') (ℓ : Bool)
    (hℓ : ℓ = canonChooseLayout P (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι')
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (w₀ : (canonPackedGraph (canonPackSetup cf.G hd hL cf.eX)
      (canonPackSetup_phiGood cf.G hd hL cf.eX)
      (canonPackSetup cf.G hd hL cf.eX).roleCounts
      (canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι)).Pos)
    (w : (canonPackedGraph P hφ hc ℓ).Pos) (hw : w₀ ≍ w) :
    (canonPackCompileAux cf m L'' hd hL b Rs (fun a => (Rs a).toOuterWireRealization) rfl ι
      lib libEq libOff₆ heqLib hLibOK hLib₆ C).p w₀ =
    (canonPackC9 P hφ hc b Rs ι' ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C).p w := by
  subst hP
  subst hℓ
  obtain rfl := eq_of_heq hhφ
  obtain rfl := eq_of_heq hhc
  obtain rfl := eq_of_heq hι
  obtain rfl := eq_of_heq hw
  have h0 : ∃ hF, canonPackCompileAux cf m L'' hd hL b Rs
      (fun a => (Rs a).toOuterWireRealization) rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C =
      (canonPackC9 (canonPackSetup cf.G hd hL cf.eX)
        (canonPackSetup_phiGood cf.G hd hL cf.eX)
        (canonPackSetup cf.G hd hL cf.eX).roleCounts b Rs ι
        (canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
          (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι)
        lib libEq libOff₆ heqLib hLibOK hLib₆ C).congrFactors hF := by
    dsimp only [canonPackCompileAux, canonPackCompileAuxOf]
    exact ⟨_, rfl⟩
  obtain ⟨hF, h0'⟩ := h0
  exact (congrArg (fun q => q.p w₀) h0').trans (CanonSymFactors.congrFactors_p hF _ w₀)

private lemma canonPtwPack_ops_9 (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (P : LanePackSetup cf.G) (hP : P = canonPackSetup cf.G hd hL cf.eX)
    (hφ : P.PhiGood) (hhφ : hφ ≍ canonPackSetup_phiGood cf.G hd hL cf.eX)
    (hc : P.RoleCounts) (hhc : hc ≍ (canonPackSetup cf.G hd hL cf.eX).roleCounts)
    (ι : CanonPackIdx P (fun a => (Rs a).toOuterWireRealization) (packDummy b))
    (ℓ : Bool)
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : (canonPackedGraph P hφ hc ℓ).Pos) :
    ((canonPackC9 P hφ hc b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C).p w).ops.length ≤
      canonPtwPackOpos m Csym + canonPackFblk m * M0 := by
  subst hP
  obtain rfl := eq_of_heq hhφ
  obtain rfl := eq_of_heq hhc
  let C8 := canonPackC8 (canonPackSetup cf.G hd hL cf.eX)
    (canonPackSetup_phiGood cf.G hd hL cf.eX) (canonPackSetup cf.G hd hL cf.eX).roleCounts
    b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C
  have h8 := canonPtwPack_ops_8 cf m L'' hd hL b Rs ι ℓ lib libEq libOff₆ heqLib hLibOK hLib₆ C hC
  have B9 := canonPtwPack_B9 cf m L'' hd hL b Rs ι ℓ lib libEq hLibOK h8.1 h8.2.1
  dsimp only [canonPackC9]
  exact (flatStepBound_ops_ptw_le B9 heqLib hLibOK C8 h8.2.2 w).trans_eq (ptw_arith_9 m Csym M0)

lemma canonPackCompileAux_ops_ptw_le (cf : CanonCfg) (m L'' : ℕ)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    {C₀ : ℝ} {Csym : ℕ} {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (hR : R_fn = fun a => (Rs a).toOuterWireRealization)
    (ι : CanonPackIdx (canonPackSetup cf.G hd hL cf.eX) R_fn (packDummy b))
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    : let C' := canonPackCompileAux cf m L'' hd hL b Rs R_fn hR ι lib libEq libOff₆
        heqLib hLibOK hLib₆ C
      ∀ w, (C'.p w).ops.length ≤ canonPtwPackOpos m Csym + canonPackFblk m * M0 := by
  intro C' w
  subst hR
  dsimp only [C']
  exact (congrArg (fun q => q.ops.length) (canonPtwPack_compileAux_p cf m L'' hd hL b Rs
    (canonPackSetup cf.G hd hL cf.eX) rfl (canonPackSetup_phiGood cf.G hd hL cf.eX) HEq.rfl
    (canonPackSetup cf.G hd hL cf.eX).roleCounts HEq.rfl ι ι HEq.rfl
    (canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
      (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι)
    rfl lib libEq libOff₆ heqLib hLibOK hLib₆ C w w HEq.rfl)).trans_le
    (canonPtwPack_ops_9 cf m L'' hd hL b Rs
      (canonPackSetup cf.G hd hL cf.eX) rfl (canonPackSetup_phiGood cf.G hd hL cf.eX) HEq.rfl
      (canonPackSetup cf.G hd hL cf.eX).roleCounts HEq.rfl ι
      (canonChooseLayout (canonPackSetup cf.G hd hL cf.eX)
        (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι)
      lib libEq libOff₆ heqLib hLibOK hLib₆ C hC w)

/-- Pointwise-bundled `CanonSymStepPtw` for `canonPackStep` (same `compile` as
`canonPackSymStep`). -/
noncomputable def canonPackSymStepPtwBundle (m L'' : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i]) :
    CanonSymStepPtw (canonPackStep m L'' hC₀ fun a => (Rs a).toOuterWireRealization)
      lib (canonPackFblk m) (canonPackOpos m Csym) (canonPackHc m Csym C₀)
      (canonPackMc m Csym C₀) (max 2 Csym) (packWidthConst C₀ + 1) (lanePackDPrime m)
      (canonPtwPackOpos m Csym) (canonPackFblk m) where
  compile cf h b ι _ C :=
    canonPackCompileAux cf m L'' h.1 h.2 b Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C
  d_next_le _ _ _ _ := le_rfl
  width_le cf h b ι := by
    let P := canonPackSetup cf.G h.1 h.2 cf.eX
    let hφ := canonPackSetup_phiGood cf.G h.1 h.2 cf.eX
    let hc := P.roleCounts
    have hmw : maxWidth (canonPackedLane P _ hφ hc (packDummy b) ι).b ≤
        packWidthConst C₀ * (maxWidth b + 1) :=
      Finset.sup_le fun f _ =>
        canonPackedLaneAt_width_le P _ hC₀ hφ hc (packDummy b)
          ((maxWidth_le_iff b _).1 le_rfl) ι _ f
    calc maxWidth (canonPackedLane P (fun a => (Rs a).toOuterWireRealization)
            hφ hc (packDummy b) ι).b + 1
        ≤ packWidthConst C₀ * (maxWidth b + 1) + (maxWidth b + 1) :=
          Nat.add_le_add hmw (Nat.succ_le_succ (Nat.zero_le _))
      _ = (packWidthConst C₀ + 1) * (maxWidth b + 1) := by ring
  ops_sum_le cf h b ι _ C :=
    (canonPackCompileAux_bounds cf m L'' h.1 h.2 b hC₀ Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C).1
  hid_le cf h b ι _ C w :=
    (canonPackCompileAux_bounds cf m L'' h.1 h.2 b hC₀ Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C).2.1 w
  maxCount_le cf h b ι _ C w :=
    (canonPackCompileAux_bounds cf m L'' h.1 h.2 b hC₀ Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C).2.2.1 w
  argsLen_le cf h b ι _ C _ hA w op hop :=
    (canonPackCompileAux_bounds cf m L'' h.1 h.2 b hC₀ Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C).2.2.2 hA w op hop
  ops_ptw_le cf h b ι _ C _ hC w :=
    canonPackCompileAux_ops_ptw_le cf m L'' h.1 h.2 b Rs _ rfl ι lib libEq libOff₆
      heqLib hLibOK hLib₆ C hC w

noncomputable def canonPackSymStepPtw (m L'' : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i]) :
    CanonSymStep (canonPackStep m L'' hC₀ fun a => (Rs a).toOuterWireRealization)
      lib (canonPackFblk m) (canonPackOpos m Csym) (canonPackHc m Csym C₀)
      (canonPackMc m Csym C₀) (max 2 Csym) (packWidthConst C₀ + 1) (lanePackDPrime m) :=
  (canonPackSymStepPtwBundle m L'' hC₀ Rs lib libEq libOff₆ heqLib hLibOK hLib₆).toCanonSymStep

lemma canonPackSymStepPtw_ops_ptw_le (m L'' : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib₆ : List TermCircuit}
    (Rs : (a : Fin 2 → ℕ) →
      SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib₆ [])
    (lib : List TermCircuit) (libEq libOff₆ : ℕ)
    (heqLib : lib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (hLibOK : LibTrieOK lib [])
    (hLib₆ : ∀ i (hi : i < lib₆.length), lib[libOff₆ + i]? = some lib₆[i])
    (cf : CanonCfg) (h : cf.G.d = 2 ^ m ∧ cf.G.L = lanePackBits m + L'') (b : cf.G.Arc → ℕ)
    (ι : (canonPackStep m L'' hC₀ fun a => (Rs a).toOuterWireRealization).Idx cf h b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonPackStep m L'' hC₀ fun a => (Rs a).toOuterWireRealization).next cf h b ι).G.Pos) :
    (((canonPackSymStepPtw m L'' hC₀ Rs lib libEq libOff₆ heqLib hLibOK hLib₆).compile
      cf h b ι C).p w).ops.length ≤ canonPtwPackOpos m Csym + canonPackFblk m * M0 :=
  (canonPackSymStepPtwBundle m L'' hC₀ Rs lib libEq libOff₆
    heqLib hLibOK hLib₆).ops_ptw_le cf h b ι C hC w

def canonStepOptw (B : LaneSymBlockParams) : ℕ :=
  max ((Finset.range B.s₀).sup fun j => canonPtwPackOpos (degExp j) B.Csym₆)
    (4 * 2 ^ B.kD + canonRestOpos B.kD B.CsymD)

lemma combLib_heqLib (B : LaneSymBlockParams) (initLib : List TermCircuit)
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1))) :
    (B.combLibOf initLib)[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)) := by
  have hlt : libEq < initLib.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at heqInit
    cases heqInit
  have h := (combLib_get_init initLib B.lib₆ B.libD hlt).trans
    ((List.getElem?_eq_getElem hlt).symm.trans heqInit)
  simpa [LaneSymBlockParams.combLibOf, Nat.zero_add] using h

noncomputable def canonWSymTauPtwPackBundle (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : k % (B.s₀ + 1) < B.s₀) :
    CanonSymStepPtw (canonWTau B htrie6 htrieD t Lfin k h) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) (canonStepOptw B) (canonStepF B) :=
  let L'' := Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)
  let m := degExp (k % (B.s₀ + 1))
  let S₁ := canonPackSymStepPtwBundle m L'' B.hC₀ (fun a => htrie6 ▸ B.Rs a)
    (B.combLibOf initLib) libEq (initLib.length + (compileLib basicLib).length)
    (combLib_heqLib B initLib libEq heqInit) (B.combLibOf_libTrieOK hlt0)
    (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi)
  let S₂ := S₁.weaken
    (fun cf hG => ⟨hG.1, by
      have hc : chainCons B.s₀ B.kD k = lanePackBits (degExp (k % (B.s₀ + 1))) := if_pos hk
      rw [hG.2, laneRem_succ _ h, hc]; dsimp only [m, L'']; omega⟩)
    (fun cf hG => ⟨by
      rw [hG.1, lanePackDPrime_eq_pow, ← degExp_succ, mod_succ_of_lt (by omega)], hG.2⟩)
  let hmem : k % (B.s₀ + 1) ∈ Finset.range B.s₀ := Finset.mem_range.2 hk
  let S₃ := S₂.mono
    (le_trans (Finset.le_sup (f := fun j => canonPackFblk (degExp j)) hmem) (le_max_left _ _))
    (le_trans (Finset.le_sup (f := fun j => canonPackOpos (degExp j) B.Csym₆) hmem)
      (le_max_left _ _))
    (le_trans (Finset.le_sup (f := fun j => canonPackHc (degExp j) B.Csym₆ B.C₀) hmem)
      (le_max_left _ _))
    (le_trans (Finset.le_sup (f := fun j => canonPackMc (degExp j) B.Csym₆ B.C₀) hmem)
      (le_max_left _ _))
    (by unfold canonStepA; omega)
    (le_max_left _ _)
    (le_trans (Finset.le_sup (f := fun j => lanePackDPrime (degExp j)) hmem) (le_max_left _ _))
    (le_trans (Finset.le_sup (f := fun j => canonPtwPackOpos (degExp j) B.Csym₆) hmem)
      (le_max_left _ _))
    (le_trans (Finset.le_sup (f := fun j => canonPackFblk (degExp j)) hmem) (le_max_left _ _))
  S₃.ofWidthEq (by unfold canonWTau; rw [dif_pos hk])

noncomputable def canonWSymTauPtwPack (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : k % (B.s₀ + 1) < B.s₀) :
    CanonSymStep (canonWTau B htrie6 htrieD t Lfin k h) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) :=
  (canonWSymTauPtwPackBundle B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h
    hk).toCanonSymStep

noncomputable def canonWSymTauPtwRestBundle (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : ¬ k % (B.s₀ + 1) < B.s₀) :
    CanonSymStepPtw (canonWTau B htrie6 htrieD t Lfin k h) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) (canonStepOptw B) (canonStepF B) :=
  let L'' := Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)
  let S₁ := canonRaiseRestSymStepPtwBundle B.s₀ B.kD B.Dg B.hH' B.hC₀'
    (fun a => htrieD ▸ B.Rzs a)
    (fun a v₀ ι₀ => SymOuterWireRealization.Kprog_trie (htrieD ▸ B.Rzs a) ι₀ v₀)
    L'' B.hkD (B.combLibOf initLib) libEq initLib.length
    (initLib.length + (compileLib basicLib).length + B.lib₆.length)
    (combLib_heqLib B initLib libEq heqInit) (B.combLibOf_libTrieOK hlt0)
    (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
    (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi)
  let S₂ := S₁.weaken
    (fun cf hG => by
      have hm : k % (B.s₀ + 1) = B.s₀ := by
        have := Nat.mod_lt k (show 0 < B.s₀ + 1 by omega); omega
      have hc : chainCons B.s₀ B.kD k = B.kD := if_neg hk
      refine ⟨by rw [hG.1, hm], ?_⟩
      rw [hG.2, laneRem_succ _ h, hc]; dsimp only [L'']; omega)
    (fun cf hG => by
      have hm : k % (B.s₀ + 1) + 1 = B.s₀ + 1 := by
        have := Nat.mod_lt k (show 0 < B.s₀ + 1 by omega); omega
      refine ⟨?_, hG.2⟩
      rw [hG.1, mod_succ_of_eq hm, degExp_zero]; norm_num)
  let S₃ := S₂.mono
    (le_trans (by decide) (one_le_canonStepF B))
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (by unfold canonStepA; omega)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _) (le_max_right _ _) (one_le_canonStepF B)
  S₃.ofWidthEq (by unfold canonWTau; rw [dif_neg hk])

noncomputable def canonWSymTauPtwRest (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : ¬ k % (B.s₀ + 1) < B.s₀) :
    CanonSymStep (canonWTau B htrie6 htrieD t Lfin k h) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) :=
  (canonWSymTauPtwRestBundle B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h
    hk).toCanonSymStep

/-- Pointwise-bounded symbolic `CanonSymStep` realization of `canonWTau` over
`B.combLibOf initLib`. -/
noncomputable def canonWSymTauPtw (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) :
    CanonSymStep (canonWTau B htrie6 htrieD t Lfin k h) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) :=
  if hk : k % (B.s₀ + 1) < B.s₀ then
    canonWSymTauPtwPack B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk
  else
    canonWSymTauPtwRest B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk

/-- Pointwise-bounded full `CanonSymStep` chain for `canonWChain`. -/
noncomputable def canonWSymChainPtw (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) :
    CanonSymStep (canonWChain B htrie6 htrieD t Lfin k) (B.combLibOf initLib)
      (canonStepF B) (canonStepO B) (canonStepH B) (canonStepM B) (canonStepA B)
      (canonStepW B) (canonStepD B) :=
  if h : k < t * (B.s₀ + 1) then
    ((canonWSymTauPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h).weaken
      (fun cf hcf => by unfold truncCanonShape at hcf; rwa [min_eq_left h.le] at hcf)
      (fun cf hcf => by
        unfold truncCanonShape; rwa [min_eq_left (show k + 1 ≤ t * (B.s₀ + 1) by omega)])).ofWidthEq
      (by unfold canonWChain truncCanonWidth; rw [dif_pos h])
  else
    let Sid : CanonSymStep (CanonWidthStep.idStep
          (canonChainShp B.s₀ B.kD t Lfin (t * (B.s₀ + 1))))
        (B.combLibOf initLib) (canonStepF B) (canonStepO B) (canonStepH B)
        (canonStepM B) (canonStepA B) (canonStepW B) (canonStepD B) :=
      CanonSymStep.idStep _ _ (fun cf hcf => by
        have hd : cf.G.d = 64 := by
          refine hcf.1.trans ?_
          rw [Nat.mul_mod_left, degExp_zero]
          norm_num
        rw [hd]
        exact le_max_right _ _) (one_le_canonStepF B) (one_le_canonStepW B)
    (Sid.weaken
      (fun cf hcf => by
        unfold truncCanonShape at hcf
        rwa [min_eq_right (show t * (B.s₀ + 1) ≤ k by omega)] at hcf)
      (fun cf hcf => by
        unfold truncCanonShape
        rw [min_eq_right (show t * (B.s₀ + 1) ≤ k + 1 by omega)]
        exact hcf)).ofWidthEq
      (by unfold canonWChain truncCanonWidth; rw [dif_neg h])

lemma canonSymStep_ofWidthEq_ops_ptw_le {P Q : CanonCfg → Prop}
    {τ₁ τ₂ : CanonWidthStep P Q} (heq : τ₁ = τ₂)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (S : CanonSymStep τ₁ lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {Optw Fptw : ℕ}
    (hS : ∀ cf h b ι {F : LaneFactors cf.G b}
      (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
      {M0 : ℕ} (_ : ∀ v, (C.p v).ops.length ≤ M0) (w : (τ₁.next cf h b ι).G.Pos),
      ((S.compile cf h b ι C).p w).ops.length ≤ Optw + Fptw * M0)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) (ι : τ₂.Idx cf h b)
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0) (w : (τ₂.next cf h b ι).G.Pos) :
    (((S.ofWidthEq heq).compile cf h b ι C).p w).ops.length ≤ Optw + Fptw * M0 := by
  cases heq
  exact hS cf h b ι C hC w

private lemma canonWSymTauPtwPack_ops_ptw_le (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : k % (B.s₀ + 1) < B.s₀)
    (cf : CanonCfg) (hcf : canonChainShp B.s₀ B.kD t Lfin k cf) (b : cf.G.Arc → ℕ)
    (ι : (canonWTau B htrie6 htrieD t Lfin k h).Idx cf hcf b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonWTau B htrie6 htrieD t Lfin k h).next cf hcf b ι).G.Pos) :
    (((canonWSymTauPtwPack B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk).compile
      cf hcf b ι C).p w).ops.length ≤ canonStepOptw B + canonStepF B * M0 :=
  (canonWSymTauPtwPackBundle B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h
    hk).ops_ptw_le cf hcf b ι C hC w

private lemma canonWSymTauPtwRest_ops_ptw_le (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : ¬ k % (B.s₀ + 1) < B.s₀)
    (cf : CanonCfg) (hcf : canonChainShp B.s₀ B.kD t Lfin k cf) (b : cf.G.Arc → ℕ)
    (ι : (canonWTau B htrie6 htrieD t Lfin k h).Idx cf hcf b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonWTau B htrie6 htrieD t Lfin k h).next cf hcf b ι).G.Pos) :
    (((canonWSymTauPtwRest B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk).compile
      cf hcf b ι C).p w).ops.length ≤ canonStepOptw B + canonStepF B * M0 :=
  (canonWSymTauPtwRestBundle B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h
    hk).ops_ptw_le cf hcf b ι C hC w

lemma canonWSymTauPtw_ops_ptw_le (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1))
    (cf : CanonCfg) (hcf : canonChainShp B.s₀ B.kD t Lfin k cf) (b : cf.G.Arc → ℕ)
    (ι : (canonWTau B htrie6 htrieD t Lfin k h).Idx cf hcf b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonWTau B htrie6 htrieD t Lfin k h).next cf hcf b ι).G.Pos) :
    (((canonWSymTauPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h).compile
      cf hcf b ι C).p w).ops.length ≤ canonStepOptw B + canonStepF B * M0 := by
  by_cases hk : k % (B.s₀ + 1) < B.s₀
  · rw [show canonWSymTauPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h =
      canonWSymTauPtwPack B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk from by
      unfold canonWSymTauPtw; exact dif_pos hk]
    exact canonWSymTauPtwPack_ops_ptw_le B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk
      cf hcf b ι C hC w
  · rw [show canonWSymTauPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h =
      canonWSymTauPtwRest B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk from by
      unfold canonWSymTauPtw; exact dif_neg hk]
    exact canonWSymTauPtwRest_ops_ptw_le B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h hk
      cf hcf b ι C hC w

lemma canonWSymChainPtw_ops_ptw_le (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin k : ℕ)
    (cf : CanonCfg) (hcf : truncCanonShape (canonChainShp B.s₀ B.kD t Lfin) (t * (B.s₀ + 1)) k cf)
    (b : cf.G.Arc → ℕ) (ι : (canonWChain B htrie6 htrieD t Lfin k).Idx cf hcf b)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    {M0 : ℕ} (hC : ∀ v, (C.p v).ops.length ≤ M0)
    (w : ((canonWChain B htrie6 htrieD t Lfin k).next cf hcf b ι).G.Pos) :
    (((canonWSymChainPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k).compile
      cf hcf b ι C).p w).ops.length ≤ canonStepOptw B + canonStepF B * M0 := by
  dsimp only [canonWSymChainPtw]
  split_ifs with h
  · refine canonSymStep_ofWidthEq_ops_ptw_le _ _ (fun cf' hcf' b' ι' {F'} C' {M0'} hC' w' => ?_)
      cf hcf b ι C hC w
    exact canonWSymTauPtw_ops_ptw_le B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k h
      cf' _ b' ι' C' hC' w'
  · refine canonSymStep_ofWidthEq_ops_ptw_le _ _ (fun cf' _ b' _ {F'} C' {M0'} hC' w' => ?_)
      cf hcf b ι C hC w
    simp only [CanonSymStep.idStep]
    exact (hC' w').trans ((Nat.le_mul_of_pos_left M0' (one_le_canonStepF B)).trans
      (Nat.le_add_left _ _))

lemma CanonHistory.symFactors_ptw_ops_le {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    (hF : 1 ≤ Fptw)
    (hσ : ∀ k cf hcf b ι {F : LaneFactors cf.G b}
      (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
      {M0 : ℕ} (_ : ∀ v, (C.p v).ops.length ≤ M0) (w : ((τ k).next cf hcf b ι).G.Pos),
      (((σ k).compile cf hcf b ι C).p w).ops.length ≤ Optw + Fptw * M0) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b}
      (h : CanonHistory τ n k cf hcf b)
      (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
      {M0 : ℕ} (_ : ∀ v, (C.p v).ops.length ≤ M0)
      (w : (h.terminal τ).1.G.Pos),
      ((h.symFactors τ σ C).p w).ops.length ≤ Fptw ^ n * (M0 + n * Optw)
  | 0, _, _, _, _, _, _, C, M0, hC, w => by
    dsimp only [CanonHistory.symFactors, CanonSymFactors.congrFactors]
    simpa using hC w
  | n + 1, k, cf, hcf, b, F, h, C, M0, hC, w => by
    let ι := h.1
    let h2 := h.2
    let C₁ := (σ k).compile cf hcf b ι C
    have hcongr : (h.symFactors τ σ C).p w = (h2.symFactors τ σ C₁).p w := rfl
    rw [hcongr]
    have hstep : ∀ u, (C₁.p u).ops.length ≤ Optw + Fptw * M0 :=
      fun u => hσ k cf hcf b ι C hC u
    have hih := CanonHistory.symFactors_ptw_ops_le τ σ hF hσ h2 C₁ hstep w
    have hpow : Fptw ^ n ≤ Fptw ^ (n + 1) := Nat.pow_le_pow_right hF (Nat.le_succ n)
    calc ((h2.symFactors τ σ C₁).p w).ops.length
        ≤ Fptw ^ n * ((Optw + Fptw * M0) + n * Optw) := hih
      _ = Fptw ^ (n + 1) * M0 + Fptw ^ n * ((n + 1) * Optw) := by ring
      _ ≤ Fptw ^ (n + 1) * M0 + Fptw ^ (n + 1) * ((n + 1) * Optw) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hpow) _
      _ = Fptw ^ (n + 1) * (M0 + (n + 1) * Optw) := by ring

lemma canonWChain_ops_ptw_le (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    (t Lfin : ℕ) (cf : CanonCfg)
    (hG : cf.G.d = 64 ∧ cf.G.L = Lfin + t * B.toLaneBlockParams.b₀) (b : cf.G.Arc → ℕ)
    (F : LaneFactors cf.G b)
    (Cinit : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    {M0 : ℕ} (hM0 : ∀ v, (Cinit.p v).ops.length ≤ M0)
    (h : CanonHistory (canonWChain B htrie6 htrieD t Lfin) (t * (B.s₀ + 1)) 0 cf
      (canonChain_shape0 B.s₀ B.kD t Lfin cf hG) b)
    (w : (h.terminal (canonWChain B htrie6 htrieD t Lfin)).1.G.Pos) :
    ((h.symFactors (canonWChain B htrie6 htrieD t Lfin)
      (canonWSymChainPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin) Cinit).p w).ops.length ≤
      canonStepF B ^ (t * (B.s₀ + 1)) * (M0 + t * (B.s₀ + 1) * canonStepOptw B) :=
  CanonHistory.symFactors_ptw_ops_le (canonWChain B htrie6 htrieD t Lfin)
    (canonWSymChainPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin) (one_le_canonStepF B)
    (fun k cf' hcf' b' ι' {_} C' {_} hC' w' =>
      canonWSymChainPtw_ops_ptw_le B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin k
        cf' hcf' b' ι' C' hC' w')
    h Cinit hM0 w

/-- Pointwise-and-sum compression theorem for `canonWChain` using `canonWSymChainPtw`. -/
theorem canonWChainPtw_compression (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (initLib : List TermCircuit) (hlt0 : LibTrieOK initLib [])
    (libEq : ℕ) (heqInit : initLib[libEq]? = some (ofFun 2 (fun b => b 0 == b 1)))
    {initLibWires : ℕ} (hinitLibW : ∀ c ∈ initLib, c.numIn + c.gates.length ≤ initLibWires)
    (t Lfin : ℕ) (cf : CanonCfg)
    (hG : cf.G.d = 64 ∧ cf.G.L = Lfin + t * B.toLaneBlockParams.b₀) (b : cf.G.Arc → ℕ)
    {W₀ initSumOps initMaxOps initArgs initHid initCount : ℕ} (hW : ∀ f, b f ≤ W₀)
    (F : LaneFactors cf.G b)
    (Cinit : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
    (hSumOps : ∑ v : cf.G.Pos, (Cinit.p v).ops.length ≤ initSumOps)
    (hMaxOps : ∀ v, (Cinit.p v).ops.length ≤ initMaxOps)
    (hArgs : ∀ v, ∀ op ∈ (Cinit.p v).ops, op.argsLen ≤ initArgs)
    (hHid : ∀ v, (Cinit.p v).numIn + (Cinit.p v).numHid ≤ initHid)
    (hCnt : ∀ v, (Cinit.p v).maxCount ≤ initCount) :
    LibTrieOK (B.combLibOf initLib) [] ∧
    (B.combLibOf initLib).length ≤ initLib.length + B.libLenAdded ∧
    ((B.combLibOf initLib).map fun c => c.gates.length).sum ≤
      (initLib.map fun c => c.gates.length).sum + B.libGatesAdded ∧
    (∀ c ∈ B.combLibOf initLib,
      c.numIn + c.gates.length ≤ max initLibWires B.libWiresConst) ∧
    (⟨b, F⟩ : LaneState cf.G).closedValue =
      ∑ h : CanonHistory (canonWChain B htrie6 htrieD t Lfin) (t * (B.s₀ + 1)) 0 cf
          (canonChain_shape0 B.s₀ B.kD t Lfin cf hG) b,
        (⟨(h.terminal (canonWChain B htrie6 htrieD t Lfin)).2,
          laneOfFG ((h.local (canonWChain B htrie6 htrieD t Lfin)).apply
            (laneToFG F))⟩ :
          LaneState (h.terminal (canonWChain B htrie6 htrieD t Lfin)).1.G).closedValue ∧
    (∀ h : CanonHistory (canonWChain B htrie6 htrieD t Lfin) (t * (B.s₀ + 1)) 0 cf
        (canonChain_shape0 B.s₀ B.kD t Lfin cf hG) b,
      let τ := canonWChain B htrie6 htrieD t Lfin
      let σ := canonWSymChainPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin
      let Cterm := h.symFactors τ σ Cinit
      (h.terminal τ).1.G.d = 64 ∧
      (h.terminal τ).1.G.L = Lfin ∧
      (h.terminal τ).1.G.numPos * B.toLaneBlockParams.κblk ^ t = cf.G.numPos ∧
      ((∑ f, (h.terminal τ).2 f : ℕ) : ℝ) ≤
        (2 : ℝ)⁻¹ ^ t * cf.G.numPos * (64 * W₀ + Real.sqrt (4 * B.toLaneBlockParams.Eblk /
          (1 - 4 / (B.toLaneBlockParams.κblk : ℝ) ^ 2))) ∧
      maxWidth (h.terminal τ).2 + 1 ≤
        canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1) ∧
      (∑ w : (h.terminal τ).1.G.Pos, (Cterm.p w).ops.length) ≤
        (t * (B.s₀ + 1)) * canonStepO B * cf.G.numPos + initSumOps ∧
      (∀ w, (Cterm.p w).ops.length ≤
        canonStepF B ^ (t * (B.s₀ + 1)) * (initMaxOps + t * (B.s₀ + 1) * canonStepOptw B)) ∧
      (∀ w, ∀ op ∈ (Cterm.p w).ops, op.argsLen ≤ max initArgs (canonStepA B)) ∧
      (∀ w, (Cterm.p w).numIn ≤ 128 * (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1))) ∧
      (∀ w, (Cterm.p w).numHid ≤
        (max (canonStepF B) 1) ^ (t * (B.s₀ + 1)) *
          (initHid + ((t * (B.s₀ + 1)) + 1) *
            (canonStepH B + 2 * canonStepD B * canonStepW B) *
            (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1)) ^ 2 *
            (Nat.clog 2 (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1) + 1) + 2))) ∧
      (∀ w, (Cterm.p w).maxCount ≤
        max (canonStepM B * (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1)) ^ 2 *
          (Nat.clog 2 (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1) + 1) + 2)) initCount)) := by
  have hlt' := B.combLibOf_libTrieOK hlt0
  refine ⟨hlt',
    combLib_length_le initLib B.lib₆ B.libD B.lib₆_len_le B.libD_len_le,
    combLib_gates_le initLib B.lib₆ B.libD B.lib₆_gates_le B.libD_gates_le,
    combLib_wires_le initLib B.lib₆ B.libD hinitLibW B.lib₆_wires_le B.libD_wires_le,
    CanonHistory.closedValue_eq_sum _ _, fun h => ?_⟩
  let τ := canonWChain B htrie6 htrieD t Lfin
  let σ := canonWSymChainPtw B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin
  let Cterm := h.symFactors τ σ Cinit
  obtain ⟨hd, hL, hpos⟩ := canonWChain_terminal_spec B htrie6 htrieD t Lfin cf hG b h
  have hW' := canonWChain_totalWidth_le B htrie6 htrieD t Lfin cf hG b hW h
  have hMW := CanonHistory.maxWidth_terminal_le σ (one_le_canonStepW B) h hW
  have hOps :=
    (CanonHistory.symFactors_sum_ops_le σ h Cinit).trans (Nat.add_le_add_left hSumOps _)
  have hOpsPtw := fun w =>
    canonWChain_ops_ptw_le B htrie6 htrieD initLib hlt0 libEq heqInit t Lfin cf hG b F Cinit
      hMaxOps h w
  have hArgsT : ∀ w, ∀ op ∈ (Cterm.p w).ops, op.argsLen ≤ max initArgs (canonStepA B) :=
    fun w op hop => CanonHistory.symFactors_argsLen_le σ h Cinit hArgs w op hop
  have hIn : ∀ w, (Cterm.p w).numIn ≤
      128 * (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1)) := fun w => by
    rw [Cterm.numIn w]
    have hnb := laneCanonSlots_nBits_le (h.terminal τ).1.G (h.terminal τ).2 w
    rw [hd] at hnb
    have hmw' : maxWidth (h.terminal τ).2 ≤ canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1) := by
      dsimp only [τ] at *; omega
    calc (laneCanonSlots (h.terminal τ).1.G (h.terminal τ).2).nBits w
        ≤ 2 * 64 * maxWidth (h.terminal τ).2 := hnb
      _ ≤ 128 * (canonStepW B ^ (t * (B.s₀ + 1)) * (W₀ + 1)) := Nat.mul_le_mul_left 128 hmw'
  have hHidT := fun w =>
    CanonHistory.symFactors_numHid_le σ (one_le_canonStepW B) h Cinit hW hHid w
  have hCntT := fun w =>
    CanonHistory.symFactors_maxCount_le σ (one_le_canonStepW B) h Cinit hW hCnt w
  exact ⟨hd, hL, hpos, hW', hMW, hOps, hOpsPtw, hArgsT, hIn, hHidT, hCntT⟩

lemma qLang_canonTerm_eq (k : ℕ) {G : LaneBaseGraph} {b : G.Arc → ℕ} {F : LaneFactors G b}
    {lib : List TermCircuit} (C : CanonSymFactors (laneCanonSlots G b) (laneToFG F) lib)
    (w : G.Pos) (s : (f : G.Arc) → Fin (b f) → ZMod 2)
    (opsArg0 : Fin (C.p w).ops.length → ℕ)
    (hlen : symTotalLen (C.p w) k ≤ k)
    (hwork : symWorkCells (C.p w) k ≤ k)
    (hcount : (C.p w).maxCount ≤ k) :
    let x : (laneShape G b).OutLab w := fun e => s e.1
    let y : (laneShape G b).InLab w := fun e => s e.1
    let xIn : Fin (C.p w).numIn → Bool :=
      (laneCanonSlots G b).enc w (x, y) ∘ Fin.cast (C.numIn w)
    let p := C.p w
    let data := memSymData (Nat.clog 2 (k + 2)) p.numHid p.numIn xIn p.trie.length
      (symNodesOf p) p.lib.length (symLibNG p) (symLibGates p) p.ops.length
      (symOpsOf p opsArg0) (symOpArgsOf p opsArg0)
    let jb := memSymProgBitsTight (Nat.clog 2 (k + 2)) vSymTM p.numHid (symTableBits k) data
    jb.length ≤ k ∧
      qLang k (padJobToK k jb) =
        decide (F w (fun h => s (G.outArc w h)) (fun h => s (G.inArc w h)) = 1) := by
  intro x y xIn p data jb
  refine ⟨?_, ?_⟩
  · have hdata : data = encodeSymData k p xIn :=
      memSymData_eq_encodeSymData k p xIn opsArg0
    dsimp only [jb]
    rw [memSymProgBitsTight_length, hdata, encodeSymData_length, symTableBits_length]
    unfold symTotalLen symHdrLen at hlen
    exact hlen
  · have hq := qLang_padJobToK_memSymProgBitsTight k p xIn opsArg0 (C.wf w) hlen hwork hcount
    have hp : p.parity xIn = F w (fun h => s (G.outArc w h)) (fun h => s (G.inArc w h)) :=
      C.parity w x y
    rw [hq, hp]

lemma diagScheduleBounds_pow_relations (p : CompressionBlockParams) (M K_sym d_sym : ℕ)
    (hs : DiagScheduleBounds p M K_sym d_sym) :
    let eBeta := diagSchedEBeta M
    let eHigh := p.b₀ * diagSchedT p M
    let eu := diagSchedEU p M
    diagSchedB0 M = 2 ^ eBeta ∧
    diagSchedR p M = 2 ^ (eBeta + eHigh) ∧
    diagSchedU p M = 2 ^ eu ∧
    diagSchedR p M * diagSchedU p M = 2 ^ diagSchedL p M ∧
    2 ^ (eBeta + eHigh) * 2 ^ eu = 2 ^ diagSchedL p M ∧
    diagSchedL p M = Nat.clog 2 (2 ^ (eBeta + eHigh)) + Nat.clog 2 (2 ^ eu) ∧
    diagSchedK M ≤ M / 2 ∧
    (1 : ℝ) ≤ (2 : ℝ)⁻¹ ^ diagSchedT p M * ((diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ)) ∧
    ((diagSchedT p M : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) + 2) := by
  intro eBeta eHigh eu
  have hR_eq : diagSchedR p M = 2 ^ (eBeta + eHigh) := by
    dsimp only [diagSchedR, diagSchedB0, eBeta, eHigh]
    rw [pow_add]
  have hRu_pow : diagSchedR p M * diagSchedU p M = 2 ^ diagSchedL p M := by
    have hR2 := (isPow2Bool_iff.mp hs.hR_pow).2
    have hu2 := (isPow2Bool_iff.mp hs.hu_pow).2
    dsimp only [diagSchedL]
    rw [pow_add, hR2, hu2]
  have hn_pos : 0 < M / 2 := lt_of_lt_of_le (by decide) hs.hn64
  have hn_ge1 : (1 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hn_pos
  have hlog_nn : 0 ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
  have hK_le_n : diagSchedK M ≤ M / 2 := by
    unfold diagSchedK natRoot200
    have hlt_pow : M < (M / 2 + 1) ^ 200 := by
      have hsq : M ≤ (M / 2 + 1) ^ 2 := by
        have : M ≤ 2 * (M / 2) + 1 := by omega
        nlinarith [hs.hn64]
      have hpow : (M / 2 + 1) ^ 2 < (M / 2 + 1) ^ 200 :=
        Nat.pow_lt_pow_right (by have := hs.hn64; omega) (by decide)
      omega
    have hmem : M / 2 ∈ List.range (M + 1) := List.mem_range.mpr (by omega)
    have hsome : ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).isSome =
        true := List.find?_isSome.mpr ⟨M / 2, hmem, decide_eq_true hlt_pow⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_, l₁, l₂, hl, hnone⟩ := List.find?_eq_some_iff_append.mp hk
    have hget : ((List.range (M + 1)).find? (fun k => decide (M < (k + 1) ^ 200))).getD M = k := by
      rw [hk]; rfl
    rw [hget]
    have hlen_lt : l₁.length < M + 1 := by
      have := congrArg List.length hl
      simp only [List.length_range, List.length_append, List.length_cons] at this
      omega
    have hkl : k = l₁.length := by
      have hidx := congrArg (·[l₁.length]?) hl
      rw [List.getElem?_range hlen_lt, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at hidx
      exact (Option.some.inj hidx).symm
    rw [hkl]
    by_contra hlt
    have hy : M / 2 < l₁.length := Nat.lt_of_not_le hlt
    have hmem1 : M / 2 ∈ l₁ := by
      have hidx := congrArg (·[M / 2]?) hl
      rw [List.getElem?_range (by omega), List.getElem?_append_left hy] at hidx
      exact List.mem_of_getElem? hidx.symm
    have hpf := hnone (M / 2) hmem1
    rw [decide_eq_true hlt_pow] at hpf
    cases hpf
  refine ⟨rfl, hR_eq, rfl, hRu_pow, by rw [← hR_eq]; exact hRu_pow, by
    dsimp only [diagSchedL]; rw [hR_eq]; rfl, hK_le_n, ?_, ?_⟩
  · have hB0_posR : (0 : ℝ) < (diagSchedB0 M : ℝ) := by exact_mod_cast hs.hB0_pos
    have hR_div : (diagSchedR p M : ℝ) / (diagSchedB0 M : ℝ) =
        (2 : ℝ) ^ (p.b₀ * diagSchedT p M) := by
      rw [diagSchedR, Nat.cast_mul, mul_div_cancel_left₀ _ hB0_posR.ne']
      norm_cast
    rw [hR_div, inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right (by decide)
      (le_trans (le_of_eq (one_mul _).symm) (Nat.mul_le_mul_right _ p.hb₀))
  · unfold diagSchedT
    set alpha : ℝ := (1 / 200 : ℝ) / 32 / (1024 * p.D0)
    have hD0_ge : 1 ≤ p.D0 := p.one_le_D0
    have halpha_nn : 0 ≤ alpha := by positivity
    have halpha_le : alpha ≤ 1 := by
      have hden : (1 : ℝ) ≤ 1024 * p.D0 := by linarith
      have h1 : (1 / 200 : ℝ) / 32 ≤ 1 := by norm_num
      exact div_le_one_of_le₀ (le_trans h1 hden) (by positivity)
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) ?_
    have hceil : (Nat.ceil (alpha * Real.logb 2 ((M / 2 : ℕ) : ℝ)) : ℝ) <
        alpha * Real.logb 2 ((M / 2 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg halpha_nn hlog_nn)
    have hmul : alpha * Real.logb 2 ((M / 2 : ℕ) : ℝ) ≤ Real.logb 2 ((M / 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_left hlog_nn halpha_le
    linarith

/-! ### §4B.1: Structured `HExpr` / `MemStmt` Compiler, Rejection Combinators & `emitRegs` -/

/-- Canonical `SymEmitRegs` allocated at fixed slots `100..149`. -/
def emitRegs : SymEmitRegs where
  c1 := 100
  c2 := 101
  c3 := 102
  c6 := 103
  c7 := 104
  cw := 105
  cu16 := 106
  cr := 107
  cvSymTM := 108
  ck := 109
  clen := 110
  chdrLen := 111
  ctblDc := 112
  ctblLen := 113
  cjbStart := 114
  sProc := 115
  sPos := 116
  sOutAddr := 117
  sNumHid := 118
  sxInStart := 119
  snumIn := 120
  strieStart := 121
  strieCount := 122
  slibStart := 123
  slibCount := 124
  sopsStart := 125
  sopsCount := 126
  sPtr := 127
  sDataStart := 128
  sDLen := 129
  sTotLen := 130
  sPadLen := 131
  sIdx := 132
  sGIdx := 133
  sRec := 134
  sTag := 135
  sF1 := 136
  sF2 := 137
  sF3 := 138
  sF4 := 139
  sNumA := 140
  sAStart := 141
  sAIdx := 142
  sARec := 143
  sOff := 144
  sStr := 145
  sInnerIdx := 146
  sTmp1 := 147
  sTmp2 := 148
  sTmp3 := 149

lemma emitRegs_nodup : emitRegs.allSlots.Nodup := by
  decide

lemma emitRegs_bounds : ∀ x ∈ emitRegs.allSlots, 100 ≤ x ∧ x < 150 := by
  decide

lemma hAllSlotsLt_mSeqList {bd : ℕ} (ss : List MemStmt)
    (h : ∀ s ∈ ss, s.AllSlotsLt bd) : (mSeqList ss).AllSlotsLt bd := by
  induction ss with
  | nil => simp [mSeqList, MemStmt.AllSlotsLt]
  | cons s ss ih =>
    cases ss with
    | nil => exact h s (by simp)
    | cons t ts =>
      exact ⟨h s (by simp), ih fun x hx => h x (by simp [hx])⟩

lemma hMemStmt_seq_eq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {s₁ s₂ : MemStmt} {wm om wm1 om1 wm2 om2 : ℕ → ℕ} {rem rem1 rem2 : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s₁ wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc s₂ wm1 om1 rem1 = some (wm2, om2, rem2)) :
    evalMemStmt w R A u Dc (.seq s₁ s₂) wm om rem = some (wm2, om2, rem2) := by
  rw [evalMemStmt, h1]
  dsimp only
  have hle : rem1 ≤ rem := (evalMemStmt_props w R A u Dc hw rem s₁ wm om wm1 om1 rem1 h1 hwm).1
  rwa [dif_pos hle]

lemma hMemStmt_mSeqList_cons {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (s : MemStmt) (ss : List MemStmt) (wm om wm1 om1 wm2 om2 : ℕ → ℕ)
    (rem rem1 rem2 : ℕ) (hwm : ∀ a, wm a < 2 ^ w)
    (h1 : evalMemStmt w R A u Dc s wm om rem = some (wm1, om1, rem1))
    (h2 : evalMemStmt w R A u Dc (mSeqList ss) wm1 om1 rem1 = some (wm2, om2, rem2)) :
    evalMemStmt w R A u Dc (mSeqList (s :: ss)) wm om rem = some (wm2, om2, rem2) := by
  cases ss with
  | nil =>
    simp only [mSeqList, evalMemStmt, Option.some.injEq, Prod.mk.injEq] at h2 ⊢
    rcases h2 with ⟨rfl, rfl, rfl⟩
    exact h1
  | cons t ts =>
    exact hMemStmt_seq_eq hw hwm h1 h2

lemma hEvalRStmt_rReadWorkConst (w R A u : ℕ) (Dc : ℕ → ℕ)
    (dst rAddr : Fin 16) (addr : ℕ)
    (_hdst : dst ≠ rZeroReg ∧ dst ≠ rTmpReg) (_hrA : rAddr ≠ rZeroReg ∧ rAddr ≠ rTmpReg)
    (_hne : dst ≠ rAddr) (haddr : addr < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none)
    (hwm : m.workMem addr < 2 ^ w) (hrem : 12 ≤ rem) (hpc : m.pc + 10 < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (rReadWorkConst dst addr rAddr) m r rem =
      some (.exited
        { regs := Function.update (Function.update m.regs rAddr addr) dst (m.workMem addr),
          pc := m.pc + 10, padded := false, halted := none,
          workMem := m.workMem, outMem := m.outMem }
        (r + 12) (rem - 12)) := by
  dsimp only [rReadWorkConst, rSeqList, rImm, rLoadWork]
  rw [evalRStmt_seq, evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    rAddr 0 0 addr m r rem hp hh (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, hp, hh, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte,
    ramWordMask, Nat.mod_eq_of_lt haddr, show m.pc + 5 < 2 ^ w by omega]
  rw [evalRStmt_nonctrl w R A u Dc _ ⟨by decide, by decide, by decide, by decide⟩
    dst rAddr 0 0 _ (r + 6) (rem - 6) rfl rfl (by omega) (fun _ _ => rfl)]
  simp only [execSingleOp, Bool.false_eq_true, Option.isSome_none, or_self, ↓reduceIte,
    Function.update_apply, ramWordMask, Nat.mod_eq_of_lt haddr, Nat.mod_eq_of_lt hwm,
    show m.pc + 5 + 5 < 2 ^ w by omega, show m.pc + 5 + 5 = m.pc + 10 by omega,
    show r + 6 + 6 = r + 12 by omega, show rem - 6 - 6 = rem - 12 by omega]

lemma hEvalRStmt_compileMemStmt_seq_left (w R A u : ℕ) (Dc : ℕ → ℕ)
    (p q : MemStmt) (m : SeqMachine) (r rem : ℕ)
    (hp : evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w p) m r rem = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq p q)) m r rem = none := by
  dsimp only [compileMemStmt]
  rw [evalRStmt_seq, hp]

lemma hEvalRStmt_compileMemStmt_assertNZ_zero (w R A u : ℕ) (Dc : ℕ → ℕ)
    (condSlot : ℕ) (hcond : condSlot < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : m.workMem condSlot = 0) (hrem : 24 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (.assertNZ condSlot)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.assertNZ condSlot)) m r rem =
      none := by
  dsimp only [compileMemStmt, rSeqList]
  have hpc_r : m.pc + 10 < 2 ^ w := by
    simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rAssertNonZero, rReject,
      RStmt.instrCount] at hpc
    omega
  rw [evalRStmt_seq, hEvalRStmt_rReadWorkConst w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hcond m r rem hp hh (by rw [hwm]; exact Nat.two_pow_pos w)
    (by omega) hpc_r]
  dsimp only
  have hz1 : Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot)
      rZeroReg = 0 := by
    simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
  have hpc_a : m.pc + 10 + 5 * (rAssertNonZero 0).instrCount < 2 ^ w := by
    simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, rAssertNonZero, rReject,
      RStmt.instrCount] at hpc ⊢
    omega
  rw [evalRStmt_rAssertNonZero w R A u Dc (fun _ => false) 0
    { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
      pc := m.pc + 10, padded := false, halted := none,
      workMem := m.workMem, outMem := m.outMem }
    (r + 12) (rem - 12) rfl rfl hz1 (by omega) hpc_a (fun _ _ => rfl)]
  simp [hwm]

lemma hEvalRStmt_compileMemStmt_ifZero_reject (w R A u : ℕ) (Dc : ℕ → ℕ)
    (condSlot : ℕ) (sThen sElse : MemStmt) (hcond : condSlot < 2 ^ w)
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : m.workMem condSlot < 2 ^ w) (hrem : 18 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (.ifZero condSlot sThen sElse)).instrCount < 2 ^ w)
    (hSub : if m.workMem condSlot = 0 then
        ∀ m1 r1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
          m1.pc = m.pc + 10 + 5 + 5 * (compileMemStmt w sElse).instrCount + 5 →
          m1.workMem = m.workMem → m1.outMem = m.outMem →
          evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sThen) m1 r1 (rem - 18) = none
      else
        ∀ m1 r1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
          m1.pc = m.pc + 10 + 5 → m1.workMem = m.workMem → m1.outMem = m.outMem →
          evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sElse) m1 r1 (rem - 18) =
            none) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (.ifZero condSlot sThen sElse)) m r rem = none := by
  dsimp only [compileMemStmt, rSeqList]
  have hpc_r : m.pc + 10 < 2 ^ w := by
    simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpc
    omega
  rw [evalRStmt_seq, hEvalRStmt_rReadWorkConst w R A u Dc 0 8 condSlot ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hcond m r rem hp hh hwm (by omega) hpc_r]
  dsimp only
  let m1 : SeqMachine :=
    { regs := Function.update (Function.update m.regs 8 condSlot) 0 (m.workMem condSlot),
      pc := m.pc + 10, padded := false, halted := none,
      workMem := m.workMem, outMem := m.outMem }
  have hm1_0 : m1.regs 0 = m.workMem condSlot := by simp [m1]
  have hm1_z : m1.regs rZeroReg = 0 := by
    simp [m1, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz]
  have hpc_if : m1.pc + 5 * (RStmt.ifZero 0 (compileMemStmt w sThen)
      (compileMemStmt w sElse)).instrCount < 2 ^ w := by
    dsimp only [m1]
    simp [compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpc ⊢
    omega
  by_cases hc : m.workMem condSlot = 0
  · rw [if_pos hc] at hSub
    rw [evalRStmt_ifZero_true_allFalse w R A u Dc 0 (compileMemStmt w sThen)
      (compileMemStmt w sElse) m1 (r + 12) (rem - 12) rfl rfl (by omega) hpc_if
      (by rw [hm1_0, hc])]
    rw [show rem - 12 - 6 = rem - 18 by omega]
    exact hSub { m1 with pc := m1.pc + 5 + 5 * (compileMemStmt w sElse).instrCount + 5 }
      (r + 12 + 6) rfl rfl hm1_z rfl rfl rfl
  · rw [if_neg hc] at hSub
    have he := hSub { m1 with pc := m1.pc + 5 } (r + 12 + 6) rfl rfl hm1_z rfl rfl rfl
    have hpc_e : m.pc + 10 + 5 + 5 * (compileMemStmt w sElse).instrCount + 5 +
        5 * (compileMemStmt w sThen).instrCount < 2 ^ w := by
      dsimp only [m1] at hpc_if
      dsimp only [RStmt.instrCount] at hpc_if ⊢
      omega
    unfold evalRStmt
    simp only [show ¬ rem - 12 < 6 by omega, Bool.false_eq_true, Option.isSome_none,
      hpc_e, or_self, not_true_eq_false, ↓reduceIte, Function.update_self, hc, and_self]
    dsimp only [m1] at he
    rw [show rem - 12 - 6 = rem - 18 by omega, he]

lemma hEvalRStmt_whileLt_inner_reject_now (w R A u : ℕ) (Dc : ℕ → ℕ)
    (idxSlot boundSlot : ℕ) (sBody : MemStmt)
    (mL : SeqMachine) (rL remL : ℕ)
    (hpL : mL.padded = false) (hhL : mL.halted = none)
    (hr0 : mL.regs 0 = mL.workMem idxSlot) (hr1 : mL.regs 1 = mL.workMem boundSlot)
    (hlt : mL.workMem idxSlot < mL.workMem boundSlot)
    (hremL : 12 ≤ remL)
    (hpcL : mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount < 2 ^ w)
    (hBody : ∀ m1 r1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      m1.pc = mL.pc + 10 → m1.workMem = mL.workMem → m1.outMem = mL.outMem →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sBody) m1 r1 (remL - 12) =
        none)
    (hzL : mL.regs rZeroReg = 0) :
    evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])) mL rL remL = none := by
  rw [evalRStmt.eq_def]
  have hnot12 : ¬ remL < 12 := by omega
  have hlt_reg : mL.regs 0 < mL.regs 1 := by rw [hr0, hr1]; exact hlt
  have hpc_e : mL.pc + 10 + 5 * (rSeqList [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
      rReadWorkConst 1 boundSlot 8]).instrCount + 5 < 2 ^ w := by
    simpa [RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpcL
  simp only [hnot12, hpL, hhL, Option.isSome_none, Bool.false_eq_true, or_self, hpc_e,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte, hlt_reg, and_self]
  have hzm1 : Function.update mL.regs rTmpReg 1 rZeroReg = 0 := by
    simp [show rZeroReg ≠ rTmpReg by decide, hzL]
  let mB1 : SeqMachine := { mL with regs := Function.update mL.regs rTmpReg 1, pc := mL.pc + 10 }
  have hseq : evalRStmt w R A u Dc (fun _ => false) (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8]) mB1
      (rL + 12) (remL - 12) = none := by
    dsimp only [rSeqList]
    rw [evalRStmt_seq, hBody mB1 (rL + 12) hpL hhL hzm1 rfl rfl rfl]
  dsimp only [mB1] at hseq
  rw [hseq]

lemma hEvalRStmt_whileLt_inner_reject_step (w R A u : ℕ) (Dc : ℕ → ℕ)
    (hw : 2 ≤ w) (idxSlot boundSlot : ℕ) (sBody : MemStmt)
    (hidx : idxSlot < 2 ^ w) (hbound : boundSlot < 2 ^ w) (hsB : sBody.AllSlotsLt (2 ^ w))
    (mL : SeqMachine) (rL remL : ℕ)
    (hwmL : ∀ a, mL.workMem a < 2 ^ w)
    (hpL : mL.padded = false) (hhL : mL.halted = none) (hzL : mL.regs rZeroReg = 0)
    (hr0 : mL.regs 0 = mL.workMem idxSlot) (hr1 : mL.regs 1 = mL.workMem boundSlot)
    (hlt : mL.workMem idxSlot < mL.workMem boundSlot)
    (hremL : 36 ≤ remL)
    (hpcL : mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])).instrCount < 2 ^ w)
    {wm' om' : ℕ → ℕ} {remB' : ℕ}
    (hevB : evalMemStmt w R A u Dc sBody mL.workMem mL.outMem (remL - 12) =
      some (wm', om', remB'))
    (hremB' : 30 ≤ remB')
    (hNext : ∀ m2 r2 rem2, m2.padded = false → m2.halted = none → m2.regs rZeroReg = 0 →
      m2.pc = mL.pc → m2.workMem = wm' → m2.outMem = om' →
      m2.regs 0 = wm' idxSlot → m2.regs 1 = wm' boundSlot →
      remB' - 30 ≤ rem2 → rem2 ≤ remL →
      evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
        rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])) m2 r2 rem2 = none) :
    evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8])) mL rL remL = none := by
  let mL1 : SeqMachine :=
    { mL with regs := Function.update mL.regs rTmpReg 1, pc := mL.pc + 10 }
  have hzmL1 : mL1.regs rZeroReg = 0 := by
    simp [mL1, show rZeroReg ≠ rTmpReg by decide, hzL]
  have hpc_B : mL1.pc + 5 * (compileMemStmt w sBody).instrCount < 2 ^ w := by
    dsimp only [mL1]
    simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpcL
    omega
  obtain ⟨m1, r1, rem1, hev1, hp1, hh1, hz1, hpc1, hwm1, hom1, hremB1, hle1, _⟩ :=
    evalRStmt_compileMemStmt w R A u Dc hw (remL - 12) sBody mL1 (rL + 12) wm' om' remB'
      hsB hwmL hpL hhL hzmL1 hpc_B hevB
  have hwm1_lt : ∀ a, m1.workMem a < 2 ^ w := by
    rw [hwm1]
    exact (evalMemStmt_props w R A u Dc (by omega) _ _ _ _ _ _ _ hevB hwmL).2
  have hpc_r0 : m1.pc + 10 < 2 ^ w := by
    rw [hpc1]
    dsimp only [mL1]
    simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpcL
    omega
  have hev_r0 := hEvalRStmt_rReadWorkConst w R A u Dc 0 8 idxSlot ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hidx m1 r1 rem1 hp1 hh1 (hwm1_lt idxSlot)
    (by omega) hpc_r0
  have hz_r0 : Function.update (Function.update m1.regs 8 idxSlot) 0 (m1.workMem idxSlot)
      rZeroReg = 0 := by
    simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz1]
  have hpc_r1 : m1.pc + 10 + 10 < 2 ^ w := by
    rw [hpc1]
    dsimp only [mL1]
    simp [rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount] at hpcL
    omega
  have hev_r1 := hEvalRStmt_rReadWorkConst w R A u Dc 1 8 boundSlot ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hbound
    { regs := Function.update (Function.update m1.regs 8 idxSlot) 0 (m1.workMem idxSlot),
      pc := m1.pc + 10, padded := false, halted := none,
      workMem := m1.workMem, outMem := m1.outMem }
    (r1 + 12) (rem1 - 12) rfl rfl (hwm1_lt boundSlot) (by omega) hpc_r1
  let m2 : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update
        m1.regs 8 idxSlot) 0 (m1.workMem idxSlot)) 8 boundSlot) 1 (m1.workMem boundSlot),
      pc := m1.pc + 10 + 10, padded := false, halted := none,
      workMem := m1.workMem, outMem := m1.outMem }
  have hm2_z : m2.regs rZeroReg = 0 := by
    simp [m2, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide,
      show rZeroReg ≠ 0 by decide, hz1]
  have hm2_0 : m2.regs 0 = wm' idxSlot := by simp [m2, hwm1]
  have hm2_1 : m2.regs 1 = wm' boundSlot := by simp [m2, hwm1]
  have hev_body : evalRStmt w R A u Dc (fun _ => false) (rSeqList [compileMemStmt w sBody,
      rReadWorkConst 0 idxSlot 8, rReadWorkConst 1 boundSlot 8]) mL1 (rL + 12) (remL - 12) =
      some (.exited m2 (r1 + 24) (rem1 - 24)) := by
    dsimp only [rSeqList]
    rw [evalRStmt_seq, hev1]; dsimp only
    rw [evalRStmt_seq, hev_r0]; dsimp only
    rw [hev_r1]
    simp [m2, show r1 + 12 + 12 = r1 + 24 by omega, show rem1 - 12 - 12 = rem1 - 24 by omega]
  rw [evalRStmt.eq_def]
  have hnot12 : ¬ remL < 12 := by omega
  have hlt_reg : mL.regs 0 < mL.regs 1 := by rw [hr0, hr1]; exact hlt
  have hpc_e : mL.pc + 10 + 5 * (rSeqList [compileMemStmt w sBody, rReadWorkConst 0 idxSlot 8,
      rReadWorkConst 1 boundSlot 8]).instrCount + 5 < 2 ^ w := by
    simpa [RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpcL
  simp only [hnot12, hpL, hhL, Option.isSome_none, Bool.false_eq_true, or_self, hpc_e,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte, hlt_reg, and_self]
  rw [hev_body]
  have hm2_p : m2.padded = false := rfl
  have hm2_h : m2.halted = none := rfl
  have hnot_bad : ¬ (rem1 - 24 < 6 ∨ m2.padded = true ∨ m2.halted.isSome = true ∨
      m2.regs rZeroReg ≠ 0 ∨ remL < rem1 - 24 + 12) := by
    simp only [hm2_p, hm2_h, hm2_z, Bool.false_eq_true, Option.isSome_none, ne_eq,
      not_true_eq_false, false_or]
    omega
  split <;> rename_i hsub
  · cases hsub
  · cases hsub
  · cases hsub
    rw [if_neg hnot_bad]
    exact hNext { m2 with pc := mL.pc } (r1 + 24 + 6) (rem1 - 24 - 6) rfl rfl hm2_z rfl hwm1 hom1
      hm2_0 hm2_1 (by omega) (by omega)

/-- Pure expression AST over `[32, ...)` variables/heap with static temporary stack `[0, 32)`. -/
inductive HExpr : Type
  | const (v : ℕ)
  | var (slot : ℕ)
  | bin (op : MemBinOp) (e₁ e₂ : HExpr)
  | load (addr : HExpr)
  | descr (addr : HExpr)
  deriving Repr

abbrev eC := HExpr.const
abbrev eV := HExpr.var
abbrev eAdd := HExpr.bin .add
abbrev eSub := HExpr.bin .sub
abbrev eMul := HExpr.bin .mul
abbrev eDiv := HExpr.bin .div
abbrev eMod := HExpr.bin .mod
abbrev eUlt := HExpr.bin .ult
abbrev eXor := HExpr.bin .bxor
abbrev eAnd := HExpr.bin .band
abbrev eShl := HExpr.bin .shl
abbrev eShr := HExpr.bin .shr
abbrev eLoad := HExpr.load
abbrev eDescr := HExpr.descr

def HExpr.depth : HExpr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .bin _ e₁ e₂ => max e₁.depth (e₂.depth + 1)
  | .load e => e.depth
  | .descr e => e.depth

lemma HExpr.one_le_depth : ∀ e : HExpr, 1 ≤ e.depth
  | .const _ => le_rfl
  | .var _ => le_rfl
  | .bin _ e₁ _ => le_trans (one_le_depth e₁) (le_max_left _ _)
  | .load e => one_le_depth e
  | .descr e => one_le_depth e

def HExpr.VarsIn (lo hi : ℕ) : HExpr → Prop
  | .const _ => True
  | .var slot => lo ≤ slot ∧ slot < hi
  | .bin _ e₁ e₂ => e₁.VarsIn lo hi ∧ e₂.VarsIn lo hi
  | .load e => e.VarsIn lo hi
  | .descr e => e.VarsIn lo hi

def evalHExpr (w R A : ℕ) (Dc : ℕ → ℕ) (wm : ℕ → ℕ) : HExpr → Option ℕ
  | .const v => some (ramWordMask w v)
  | .var slot => some (wm slot)
  | .bin op e₁ e₂ =>
    match evalHExpr w R A Dc wm e₁, evalHExpr w R A Dc wm e₂ with
    | some v₁, some v₂ => evalMemBinOp w op v₁ v₂
    | _, _ => none
  | .load e =>
    match evalHExpr w R A Dc wm e with
    | some a => some (wm a)
    | none => none
  | .descr e =>
    match evalHExpr w R A Dc wm e with
    | some a => if a < R * A then some (ramWordMask w (Dc a)) else none
    | none => none

def HExpr.LoadsGe (lo w R A : ℕ) (Dc : ℕ → ℕ) (wm : ℕ → ℕ) : HExpr → Prop
  | .const _ => True
  | .var _ => True
  | .bin _ e₁ e₂ => e₁.LoadsGe lo w R A Dc wm ∧ e₂.LoadsGe lo w R A Dc wm
  | .load e => e.LoadsGe lo w R A Dc wm ∧ ∃ a, evalHExpr w R A Dc wm e = some a ∧ lo ≤ a
  | .descr e => e.LoadsGe lo w R A Dc wm

def hExprCost (w : ℕ) : HExpr → ℕ
  | .const _ => 18
  | .var _ => 24
  | .bin op e₁ e₂ =>
    let opCost := match op with
      | .mul => 66 * w + 72
      | .div | .mod => 96 * w + 78
      | _ => 42
    hExprCost w e₁ + hExprCost w e₂ + opCost
  | .load e => hExprCost w e + 30
  | .descr e => hExprCost w e + 30

def compileHExpr (sp : ℕ) : HExpr → MemStmt
  | .const v => .setConst sp v
  | .var slot => .copy sp slot
  | .bin op e₁ e₂ =>
    mSeqList [compileHExpr sp e₁, compileHExpr (sp + 1) e₂, .binOp op sp sp (sp + 1)]
  | .load e => mSeqList [compileHExpr sp e, .loadInd sp sp]
  | .descr e => mSeqList [compileHExpr sp e, .loadDescr sp sp]

lemma compileHExpr_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) :
    ∀ (sp : ℕ) (e : HExpr), sp + e.depth ≤ 32 → e.VarsIn 32 (2 ^ w) →
      (compileHExpr sp e).AllSlotsLt (2 ^ w)
  | sp, .const _, hsp, _ => by
    dsimp only [HExpr.depth] at hsp
    simp [compileHExpr, MemStmt.AllSlotsLt]; omega
  | sp, .var slot, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    dsimp only [HExpr.VarsIn] at hv
    simp only [compileHExpr, MemStmt.AllSlotsLt]; exact ⟨by omega, hv.2⟩
  | sp, .bin op e₁ e₂, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e₁.one_le_depth; have := e₂.one_le_depth
    refine hAllSlotsLt_mSeqList _ (fun s hs => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 sp e₁ (by omega) hv.1
    · exact compileHExpr_allSlotsLt w h32 (sp + 1) e₂ (by omega) hv.2
    · simp [MemStmt.AllSlotsLt]; omega
  | sp, .load e, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    refine hAllSlotsLt_mSeqList _ (fun s hs => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 sp e hsp hv
    · simp [MemStmt.AllSlotsLt]; omega
  | sp, .descr e, hsp, hv => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    refine hAllSlotsLt_mSeqList _ (fun s hs => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 sp e hsp hv
    · simp [MemStmt.AllSlotsLt]; omega

lemma evalHExpr_congr_ge {w R A lo : ℕ} {Dc : ℕ → ℕ} {wm₁ wm₂ : ℕ → ℕ}
    (hEq : ∀ a, lo ≤ a → wm₁ a = wm₂ a) :
    ∀ e : HExpr, e.VarsIn lo (2 ^ w) → e.LoadsGe lo w R A Dc wm₁ →
      evalHExpr w R A Dc wm₁ e = evalHExpr w R A Dc wm₂ e ∧
        (e.LoadsGe lo w R A Dc wm₂)
  | .const _, _, _ => ⟨rfl, trivial⟩
  | .var s, hs, _ => ⟨by simp [evalHExpr, hEq s hs.1], trivial⟩
  | .bin op e₁ e₂, hv, hl => by
    obtain ⟨he1, hl1⟩ := evalHExpr_congr_ge hEq e₁ hv.1 hl.1
    obtain ⟨he2, hl2⟩ := evalHExpr_congr_ge hEq e₂ hv.2 hl.2
    exact ⟨by simp [evalHExpr, he1, he2], ⟨hl1, hl2⟩⟩
  | .load e, hv, hl => by
    obtain ⟨he, hl'⟩ := evalHExpr_congr_ge hEq e hv hl.1
    obtain ⟨a, ha, hal⟩ := hl.2
    have ha2 : evalHExpr w R A Dc wm₂ e = some a := he ▸ ha
    exact ⟨by simp [evalHExpr, ha, ha2, hEq a hal], ⟨hl', a, ha2, hal⟩⟩
  | .descr e, hv, hl => by
    obtain ⟨he, hl'⟩ := evalHExpr_congr_ge hEq e hv hl
    exact ⟨by simp [evalHExpr, he], hl'⟩

private lemma hEvalMemStmt_binOp (w R A u : ℕ) (Dc : ℕ → ℕ)
    (op : MemBinOp) (dst a b : ℕ) (wm om : ℕ → ℕ) (rem : ℕ) :
    evalMemStmt w R A u Dc (.binOp op dst a b) wm om rem =
      if rem < (match op with | .mul => 66 * w + 72 | .div | .mod => 96 * w + 78 | _ => 42)
      then none
      else match evalMemBinOp w op (wm a) (wm b) with
        | none => none
        | some v => some (Function.update wm dst v, om,
            rem - (match op with
              | .mul => 66 * w + 72 | .div | .mod => 96 * w + 78 | _ => 42)) := by
  cases op <;> simp only [evalMemStmt] <;> rfl

lemma evalMemStmt_compileHExpr (w R A u : ℕ) (Dc : ℕ → ℕ) (hw : 1 ≤ w) :
    ∀ (e : HExpr) (sp : ℕ) (wm om : ℕ → ℕ) (rem val : ℕ),
      sp + e.depth ≤ 32 →
      e.VarsIn 32 (2 ^ w) →
      (∀ a, wm a < 2 ^ w) →
      e.LoadsGe 32 w R A Dc wm →
      evalHExpr w R A Dc wm e = some val →
      hExprCost w e ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (compileHExpr sp e) wm om rem = some (wm', om, rem') ∧
        rem - hExprCost w e ≤ rem' ∧
        wm' sp = val ∧
        (∀ a, a < sp ∨ sp + e.depth ≤ a → wm' a = wm a)
  | .const v, sp, wm, om, rem, val, _, _, _, _, hev, hrem => by
    simp only [evalHExpr, Option.some.injEq] at hev
    subst hev
    dsimp only [hExprCost] at hrem
    refine ⟨Function.update wm sp (ramWordMask w v), rem - 18, ?_, le_rfl,
      Function.update_self _ _ _, fun a ha => ?_⟩
    · simp [compileHExpr, evalMemStmt, show ¬ rem < 18 by omega]
    · exact Function.update_of_ne (by dsimp only [HExpr.depth] at ha; omega) _ _
  | .var slot, sp, wm, om, rem, val, _, _, _, _, hev, hrem => by
    simp only [evalHExpr, Option.some.injEq] at hev
    subst hev
    dsimp only [hExprCost] at hrem
    refine ⟨Function.update wm sp (wm slot), rem - 24, ?_, le_rfl,
      Function.update_self _ _ _, fun a ha => ?_⟩
    · simp [compileHExpr, evalMemStmt, show ¬ rem < 24 by omega]
    · exact Function.update_of_ne (by dsimp only [HExpr.depth] at ha; omega) _ _
  | .bin op e₁ e₂, sp, wm, om, rem, val, hsp, hv, hwm, hl, hev, hrem => by
    dsimp only [HExpr.depth] at hsp
    simp only [evalHExpr] at hev
    cases he1 : evalHExpr w R A Dc wm e₁ with
    | none => rw [he1] at hev; cases hev
    | some v₁ =>
      cases he2 : evalHExpr w R A Dc wm e₂ with
      | none => rw [he1, he2] at hev; cases hev
      | some v₂ =>
        rw [he1, he2] at hev
        dsimp only at hev
        let opCost := match op with
          | .mul => 66 * w + 72
          | .div | .mod => 96 * w + 78
          | _ => 42
        have hcost : hExprCost w (.bin op e₁ e₂) =
            hExprCost w e₁ + hExprCost w e₂ + opCost := rfl
        have := e₁.one_le_depth; have := e₂.one_le_depth
        have hrem1 : hExprCost w e₁ ≤ rem := by omega
        obtain ⟨wm1, rem1, hev1, hrem_1, hsp1, hframe1⟩ :=
          evalMemStmt_compileHExpr w R A u Dc hw e₁ sp wm om rem v₁
            (by omega) hv.1 hwm hl.1 he1 hrem1
        have hwm1_lt : ∀ a, wm1 a < 2 ^ w :=
          (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
        have hge32 : ∀ a, 32 ≤ a → wm a = wm1 a := fun a ha =>
          (hframe1 a (Or.inr (by omega))).symm
        obtain ⟨he2_1, hl2_1⟩ := evalHExpr_congr_ge hge32 e₂ hv.2 hl.2
        have he2' : evalHExpr w R A Dc wm1 e₂ = some v₂ := he2_1 ▸ he2
        have hrem2 : hExprCost w e₂ ≤ rem1 := by omega
        obtain ⟨wm2, rem2, hev2, hrem_2, hsp2, hframe2⟩ :=
          evalMemStmt_compileHExpr w R A u Dc hw e₂ (sp + 1) wm1 om rem1 v₂
            (by omega) hv.2 hwm1_lt hl2_1 he2' hrem2
        have hwm2_sp : wm2 sp = v₁ := (hframe2 sp (Or.inl (by omega))).trans hsp1
        have hbin : evalMemStmt w R A u Dc (.binOp op sp sp (sp + 1)) wm2 om rem2 =
            some (Function.update wm2 sp val, om, rem2 - opCost) := by
          rw [hEvalMemStmt_binOp]
          change (if rem2 < opCost then none else match evalMemBinOp w op (wm2 sp) (wm2 (sp + 1))
              with | none => none | some v => some (Function.update wm2 sp v, om, rem2 - opCost)) =
            _
          rw [if_neg (by omega), hwm2_sp, hsp2, hev]
        refine ⟨Function.update wm2 sp val, rem2 - opCost, ?_, by omega,
          Function.update_self _ _ _, fun a ha => ?_⟩
        · exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 (rem2 - opCost) hwm hev1
            (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 (rem2 - opCost) hwm1_lt hev2
              (by simpa [mSeqList] using hbin))
        · dsimp only [HExpr.depth] at ha
          rw [Function.update_of_ne (by omega)]
          exact (hframe2 a (by
            rcases ha with h | h
            · exact Or.inl (Nat.lt_succ_of_lt h)
            · exact Or.inr (by omega))).trans
            (hframe1 a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
  | .load e, sp, wm, om, rem, val, hsp, hv, hwm, hl, hev, hrem => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    simp only [evalHExpr] at hev
    cases he : evalHExpr w R A Dc wm e with
    | none => rw [he] at hev; cases hev
    | some addr =>
      rw [he] at hev
      simp only [Option.some.injEq] at hev
      subst hev
      dsimp only [hExprCost] at hrem ⊢
      obtain ⟨wm1, rem1, hev1, hrem_1, hsp1, hframe1⟩ :=
        evalMemStmt_compileHExpr w R A u Dc hw e sp wm om rem addr hsp hv hwm hl.1 he (by omega)
      have hwm1_lt : ∀ a, wm1 a < 2 ^ w :=
        (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
      obtain ⟨addr', ha', hge32⟩ := hl.2
      rw [he, Option.some.injEq] at ha'
      subst ha'
      have hwm1_addr : wm1 (wm1 sp) = wm addr := by
        rw [hsp1]
        exact hframe1 addr (Or.inr (by omega))
      have hld : evalMemStmt w R A u Dc (.loadInd sp sp) wm1 om rem1 =
          some (Function.update wm1 sp (wm addr), om, rem1 - 30) := by
        simp only [evalMemStmt, show ¬ rem1 < 30 by omega, ↓reduceIte, hwm1_addr]
      refine ⟨Function.update wm1 sp (wm addr), rem1 - 30, ?_, by omega,
        Function.update_self _ _ _, fun a ha => ?_⟩
      · exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 (rem1 - 30) hwm hev1
          (by simpa [mSeqList] using hld)
      · dsimp only [HExpr.depth] at ha
        rw [Function.update_of_ne (by omega)]
        exact hframe1 a ha
  | .descr e, sp, wm, om, rem, val, hsp, hv, hwm, hl, hev, hrem => by
    dsimp only [HExpr.depth] at hsp
    have := e.one_le_depth
    simp only [evalHExpr] at hev
    cases he : evalHExpr w R A Dc wm e with
    | none => rw [he] at hev; cases hev
    | some addr =>
      rw [he] at hev
      dsimp only at hev
      split_ifs at hev with hlt
      simp only [Option.some.injEq] at hev
      subst hev
      dsimp only [hExprCost] at hrem ⊢
      obtain ⟨wm1, rem1, hev1, hrem_1, hsp1, hframe1⟩ :=
        evalMemStmt_compileHExpr w R A u Dc hw e sp wm om rem addr hsp hv hwm hl he (by omega)
      have hwm1_lt : ∀ a, wm1 a < 2 ^ w :=
        (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
      have hld : evalMemStmt w R A u Dc (.loadDescr sp sp) wm1 om rem1 =
          some (Function.update wm1 sp (ramWordMask w (Dc addr)), om, rem1 - 30) := by
        simp only [evalMemStmt, hsp1, hlt, not_true_eq_false, or_false,
          show ¬ rem1 < 30 by omega, ↓reduceIte]
      refine ⟨Function.update wm1 sp (ramWordMask w (Dc addr)), rem1 - 30, ?_, by omega,
        Function.update_self _ _ _, fun a ha => ?_⟩
      · exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 (rem1 - 30) hwm hev1
          (by simpa [mSeqList] using hld)
      · dsimp only [HExpr.depth] at ha
        rw [Function.update_of_ne (by omega)]
        exact hframe1 a ha

/-- Structured `MemStmt` assignment `wm[dst] := e` using expression stack `0..31`. -/
def hAssign (dst : ℕ) (e : HExpr) : MemStmt :=
  .seq (compileHExpr 0 e) (.copy dst 0)

/-- Structured `MemStmt` indirect store `wm[addrE] := valE`. -/
def hStore (addrE valE : HExpr) : MemStmt :=
  mSeqList [compileHExpr 0 addrE, compileHExpr 1 valE, .storeInd 0 1]

/-- Structured `MemStmt` output store `om[addrE] := valE`. -/
def hStoreOut (addrE valE : HExpr) : MemStmt :=
  mSeqList [compileHExpr 0 addrE, compileHExpr 1 valE, .storeOut 0 1]

/-- Structured `MemStmt` zero-check rejection `assert (e = 0)`. -/
def hAssertZero (e : HExpr) : MemStmt :=
  mSeqList [compileHExpr 0 e, .ifZero 0 (.setConst 0 1) (.setConst 0 0), .assertNZ 0]

/-- Structured `MemStmt` equality assertion `assert (e₁ = e₂)`. -/
def hAssertEq (e₁ e₂ : HExpr) : MemStmt :=
  hAssertZero (.bin .bxor e₁ e₂)

/-- Structured `MemStmt` `≤` assertion `assert (e₁ ≤ e₂)`. -/
def hAssertLe (e₁ e₂ : HExpr) : MemStmt :=
  hAssertZero (.bin .ult e₂ e₁)

/-- Structured `MemStmt` non-zero assertion `assert (e ≠ 0)`. -/
def hAssertNZ (e : HExpr) : MemStmt :=
  .seq (compileHExpr 0 e) (.assertNZ 0)

/-- Structured `MemStmt` conditional `if (e = 0) then sThen else sElse`. -/
def hIfZero (e : HExpr) (sThen sElse : MemStmt) : MemStmt :=
  .seq (compileHExpr 0 e) (.ifZero 0 sThen sElse)

/-- Structured `MemStmt` for-loop `for idxVar in [loE, hiE) do sBody`. -/
def hForRange (idxVar boundVar : ℕ) (loE hiE : HExpr) (sBody : MemStmt) : MemStmt :=
  mSeqList
    [ hAssign idxVar loE,
      hAssign boundVar hiE,
      .whileLt idxVar boundVar
        (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))) ]

lemma hAssign_allSlotsLt (w dst : ℕ) (e : HExpr)
    (hdst : dst < 2 ^ w) (h32 : 32 ≤ 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) :
    (hAssign dst e).AllSlotsLt (2 ^ w) :=
  ⟨compileHExpr_allSlotsLt w h32 0 e (by omega) hv, ⟨hdst, by omega⟩⟩

lemma hStore_allSlotsLt (w : ℕ) (addrE valE : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w)) :
    (hStore addrE valE).AllSlotsLt (2 ^ w) :=
  hAllSlotsLt_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 0 addrE (by omega) hv1
    · exact compileHExpr_allSlotsLt w h32 1 valE h2 hv2
    · exact ⟨by omega, by omega⟩

lemma hStoreOut_allSlotsLt (w : ℕ) (addrE valE : HExpr)
    (h32 : 32 ≤ 2 ^ w) (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w)) :
    (hStoreOut addrE valE).AllSlotsLt (2 ^ w) :=
  hAllSlotsLt_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 0 addrE (by omega) hv1
    · exact compileHExpr_allSlotsLt w h32 1 valE h2 hv2
    · exact ⟨by omega, by omega⟩

lemma hAssertZero_allSlotsLt (w : ℕ) (e : HExpr)
    (h32 : 32 ≤ 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) :
    (hAssertZero e).AllSlotsLt (2 ^ w) :=
  hAllSlotsLt_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact compileHExpr_allSlotsLt w h32 0 e (by omega) hv
    · dsimp only [MemStmt.AllSlotsLt]; omega
    · dsimp only [MemStmt.AllSlotsLt]; omega

lemma hAssertEq_allSlotsLt (w : ℕ) (e₁ e₂ : HExpr)
    (h32 : 32 ≤ 2 ^ w) (hsp : max e₁.depth (e₂.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w)) :
    (hAssertEq e₁ e₂).AllSlotsLt (2 ^ w) :=
  hAssertZero_allSlotsLt w _ h32 hsp ⟨hv1, hv2⟩

lemma hAssertLe_allSlotsLt (w : ℕ) (e₁ e₂ : HExpr)
    (h32 : 32 ≤ 2 ^ w) (hsp : max e₂.depth (e₁.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w)) :
    (hAssertLe e₁ e₂).AllSlotsLt (2 ^ w) :=
  hAssertZero_allSlotsLt w _ h32 hsp ⟨hv2, hv1⟩

lemma hAssertNZ_allSlotsLt (w : ℕ) (e : HExpr)
    (h32 : 32 ≤ 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) :
    (hAssertNZ e).AllSlotsLt (2 ^ w) :=
  ⟨compileHExpr_allSlotsLt w h32 0 e (by omega) hv, by dsimp only [MemStmt.AllSlotsLt]; omega⟩

lemma hIfZero_allSlotsLt (w : ℕ) (e : HExpr) (sThen sElse : MemStmt)
    (h32 : 32 ≤ 2 ^ w) (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (ht : sThen.AllSlotsLt (2 ^ w)) (he : sElse.AllSlotsLt (2 ^ w)) :
    (hIfZero e sThen sElse).AllSlotsLt (2 ^ w) :=
  ⟨compileHExpr_allSlotsLt w h32 0 e (by omega) hv,
    by dsimp only [MemStmt.AllSlotsLt]; exact ⟨by omega, ht, he⟩⟩

lemma hForRange_allSlotsLt (w idxVar boundVar : ℕ) (loE hiE : HExpr) (sBody : MemStmt)
    (h32 : 32 ≤ 2 ^ w) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w) (hbnd : boundVar < 2 ^ w)
    (hlo : loE.depth ≤ 32) (hhi : hiE.depth ≤ 32)
    (hv1 : loE.VarsIn 32 (2 ^ w)) (hv2 : hiE.VarsIn 32 (2 ^ w))
    (hsB : sBody.AllSlotsLt (2 ^ w)) :
    (hForRange idxVar boundVar loE hiE sBody).AllSlotsLt (2 ^ w) :=
  hAllSlotsLt_mSeqList _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hAssign_allSlotsLt w idxVar loE hidx.2 h32 hlo hv1
    · exact hAssign_allSlotsLt w boundVar hiE hbnd h32 hhi hv2
    · exact ⟨hidx.2, hbnd, hsB, hAssign_allSlotsLt w idxVar _ hidx.2 h32
        (by simp [HExpr.depth]) ⟨hidx, trivial⟩⟩

lemma evalMemStmt_hAssign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {dst : ℕ} {e : HExpr} {wm om : ℕ → ℕ} {rem val : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 24) ≤ rem' ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem val (by omega) hv hwm hl hev (by omega)
  have hcopy : evalMemStmt w R A u Dc (.copy dst 0) wm1 om rem1 =
      some (Function.update wm1 dst val, om, rem1 - 24) := by
    simp only [evalMemStmt, show ¬ rem1 < 24 by omega, ↓reduceIte, hsp1]
  refine ⟨Function.update wm1 dst val, rem1 - 24,
    hMemStmt_seq_eq hw hwm hev1 hcopy, by omega, Function.update_self _ _ _, fun a ha hne => ?_⟩
  rw [Function.update_of_ne hne]
  exact hframe1 a (Or.inr (by omega))

lemma evalMemStmt_hStore {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {addrE valE : HExpr} {wm om : ℕ → ℕ} {rem addr val : ℕ}
    (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hl1 : addrE.LoadsGe 32 w R A Dc wm) (hl2 : valE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w addrE + hExprCost w valE + 30) ≤ rem' ∧
      wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw addrE 0 wm om rem addr (by omega) hv1 hwm hl1 he1
      (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hge32 : ∀ a, 32 ≤ a → wm a = wm1 a := fun a ha => (hframe1 a (Or.inr (by omega))).symm
  obtain ⟨he2_1, hl2_1⟩ := evalHExpr_congr_ge hge32 valE hv2 hl2
  obtain ⟨wm2, rem2, hev2, hrem2, hsp2, hframe2⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw valE 1 wm1 om rem1 val h2 hv2 hwm1_lt hl2_1
      (he2_1 ▸ he2) (by omega)
  have hwm2_0 : wm2 0 = addr := (hframe2 0 (Or.inl (by omega))).trans hsp1
  have hst : evalMemStmt w R A u Dc (.storeInd 0 1) wm2 om rem2 =
      some (Function.update wm2 addr val, om, rem2 - 30) := by
    simp only [evalMemStmt, show ¬ rem2 < 30 by omega, ↓reduceIte, hwm2_0, hsp2]
  refine ⟨Function.update wm2 addr val, rem2 - 30,
    hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 (rem2 - 30) hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 (rem2 - 30) hwm1_lt hev2
        (by simpa [mSeqList] using hst)),
    by omega, Function.update_self _ _ _, fun a ha hne => ?_⟩
  rw [Function.update_of_ne hne]
  exact (hframe2 a (Or.inr (by omega))).trans (hframe1 a (Or.inr (by omega)))

lemma evalMemStmt_hStoreOut {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {addrE valE : HExpr} {wm om : ℕ → ℕ} {rem addr val : ℕ}
    (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hl1 : addrE.LoadsGe 32 w R A Dc wm) (hl2 : valE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (haddr : addr < R * u / 16) (hval : val < 2)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreOut addrE valE) wm om rem =
        some (wm', Function.update om addr val, rem') ∧
      rem - (hExprCost w addrE + hExprCost w valE + 30) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw addrE 0 wm om rem addr (by omega) hv1 hwm hl1 he1
      (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hge32 : ∀ a, 32 ≤ a → wm a = wm1 a := fun a ha => (hframe1 a (Or.inr (by omega))).symm
  obtain ⟨he2_1, hl2_1⟩ := evalHExpr_congr_ge hge32 valE hv2 hl2
  obtain ⟨wm2, rem2, hev2, hrem2, hsp2, hframe2⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw valE 1 wm1 om rem1 val h2 hv2 hwm1_lt hl2_1
      (he2_1 ▸ he2) (by omega)
  have hwm2_0 : wm2 0 = addr := (hframe2 0 (Or.inl (by omega))).trans hsp1
  have hst : evalMemStmt w R A u Dc (.storeOut 0 1) wm2 om rem2 =
      some (wm2, Function.update om addr val, rem2 - 30) := by
    simp only [evalMemStmt, hwm2_0, hsp2, haddr, hval, not_true_eq_false, or_false,
      show ¬ rem2 < 30 by omega, ↓reduceIte]
  refine ⟨wm2, rem2 - 30,
    hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 (rem2 - 30) hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 _ _ _ rem1 rem2 (rem2 - 30) hwm1_lt hev2
        (by simpa [mSeqList] using hst)),
    by omega, fun a ha => (hframe2 a (Or.inr (by omega))).trans (hframe1 a (Or.inr (by omega)))⟩

lemma evalMemStmt_hAssertZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some 0)
    (hrem : hExprCost w e + 60 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertZero e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 60) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem 0 (by omega) hv hwm hl hev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hif : evalMemStmt w R A u Dc (.ifZero 0 (.setConst 0 1) (.setConst 0 0)) wm1 om rem1 =
      some (Function.update wm1 0 (ramWordMask w 1), om, rem1 - 18 - 18) := by
    rw [evalMemStmt]
    simp only [hsp1, show ¬ rem1 < 24 by omega, ↓reduceIte, evalMemStmt,
      show ¬ rem1 - 18 < 18 by omega]
  have has : evalMemStmt w R A u Dc (.assertNZ 0)
      (Function.update wm1 0 (ramWordMask w 1)) om (rem1 - 18 - 18) =
      some (Function.update wm1 0 (ramWordMask w 1), om, rem1 - 18 - 18 - 24) := by
    have h1n0 : ramWordMask w 1 ≠ 0 := by
      have hlt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [ramWordMask, Nat.mod_eq_of_lt hlt]
    simp [evalMemStmt, show ¬ rem1 - 18 - 18 < 24 by omega, h1n0]
  refine ⟨Function.update wm1 0 (ramWordMask w 1), rem1 - 18 - 18 - 24,
    hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 _ hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om _ om _ _ rem1 _ _ hwm1_lt hif
        (by simpa [mSeqList] using has)),
    by omega, fun a ha => ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hframe1 a (Or.inr (by omega))

lemma hEvalRStmt_compileMemStmt_hAssertZero_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w) {e : HExpr} {val : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc m.workMem)
    (hev : evalHExpr w R A Dc m.workMem e = some val) (hne : val ≠ 0)
    (hrem : hExprCost w e + 66 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertZero e)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertZero e)) m r rem = none := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, _⟩ :=
    evalMemStmt_compileHExpr w R A u Dc (by omega) e 0 m.workMem m.outMem rem val (by omega)
      hv hwm hl hev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1 m.outMem
    rem1 hev1 hwm).2
  let p := compileHExpr 0 e
  let q1 := MemStmt.ifZero 0 (.setConst 0 1) (.setConst 0 0)
  let q2 := MemStmt.assertNZ 0
  change evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq p (.seq q1 q2))) m r rem =
    none
  refine evalRStmt_compileMemStmt_seq_reject w R A u Dc hw p (.seq q1 q2)
    (compileHExpr_allSlotsLt w h32 0 e (by omega) hv) m r rem wm1 m.outMem rem1
    hwm hp hh hz hpc hev1 (fun m1 r1 rem1' hrem1' hp1 hh1 hz1 hpc1 hwm1 _ => ?_)
  have hwm1' : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwm1_lt
  have hif : evalMemStmt w R A u Dc q1 m1.workMem m1.outMem rem1' =
      some (Function.update m1.workMem 0 (ramWordMask w 0), m1.outMem, rem1' - 24 - 18) := by
    rw [hwm1, evalMemStmt]
    simp only [hsp1, hne, ↓reduceIte, show ¬ rem1' < 24 by omega, evalMemStmt,
      show ¬ rem1' - 24 < 18 by omega]
  have hq1_slots : q1.AllSlotsLt (2 ^ w) := by
    dsimp only [q1, MemStmt.AllSlotsLt]; omega
  have hpcq : m1.pc + 5 * (compileMemStmt w (.seq q1 q2)).instrCount < 2 ^ w := by
    rw [hpc1]
    dsimp only [p, q1, q2] at hpc ⊢
    dsimp only [hAssertZero, mSeqList] at hpc
    simp only [compileMemStmt, RStmt.instrCount] at hpc ⊢
    omega
  refine evalRStmt_compileMemStmt_seq_reject w R A u Dc hw q1 q2 hq1_slots m1 r1 rem1'
    (Function.update m1.workMem 0 (ramWordMask w 0)) m1.outMem (rem1' - 24 - 18)
    hwm1' hp1 hh1 hz1 hpcq hif
    (fun m2 r2 rem2' hrem2' hp2 hh2 hz2 hpc2 hwm2 _ => ?_)
  have hpcq2 : m2.pc + 5 * (compileMemStmt w q2).instrCount < 2 ^ w := by
    rw [hpc2]
    simp only [compileMemStmt, RStmt.instrCount] at hpcq ⊢
    omega
  refine hEvalRStmt_compileMemStmt_assertNZ_zero w R A u Dc 0 (by omega) m2 r2 rem2' hp2 hh2 hz2
    (by rw [hwm2, Function.update_self]; simp [ramWordMask]) (by omega) hpcq2

lemma evalMemStmt_hAssertEq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e₁ e₂ : HExpr} {wm om : ℕ → ℕ} {rem v₁ v₂ : ℕ}
    (hsp : max e₁.depth (e₂.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl1 : e₁.LoadsGe 32 w R A Dc wm) (hl2 : e₂.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm e₁ = some v₁) (he2 : evalHExpr w R A Dc wm e₂ = some v₂)
    (heq : v₁ = v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 102 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertEq e₁ e₂) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e₁ + hExprCost w e₂ + 102) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  subst heq
  have he : evalHExpr w R A Dc wm (.bin .bxor e₁ e₂) = some 0 := by
    simp [evalHExpr, he1, he2, evalMemBinOp]
  exact evalMemStmt_hAssertZero hw hsp ⟨hv1, hv2⟩ hwm ⟨hl1, hl2⟩ he (by
    simpa [hExprCost] using hrem)

private lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    have ht := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at ht
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma hEvalRStmt_compileMemStmt_hAssertEq_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w) {e₁ e₂ : HExpr} {v₁ v₂ : ℕ}
    (hsp : max e₁.depth (e₂.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hl1 : e₁.LoadsGe 32 w R A Dc m.workMem) (hl2 : e₂.LoadsGe 32 w R A Dc m.workMem)
    (he1 : evalHExpr w R A Dc m.workMem e₁ = some v₁)
    (he2 : evalHExpr w R A Dc m.workMem e₂ = some v₂)
    (hne : v₁ ≠ v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertEq e₁ e₂)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertEq e₁ e₂)) m r rem =
      none := by
  have he : evalHExpr w R A Dc m.workMem (.bin .bxor e₁ e₂) = some (v₁ ^^^ v₂) := by
    simp [evalHExpr, he1, he2, evalMemBinOp]
  exact hEvalRStmt_compileMemStmt_hAssertZero_reject hw h32 (e := .bin .bxor e₁ e₂) hsp
    ⟨hv1, hv2⟩ m r rem hp hh hz hwm ⟨hl1, hl2⟩ he (fun h => hne (nat_eq_of_xor_eq_zero h))
    (by dsimp only [hExprCost]; omega) hpc

lemma evalMemStmt_hAssertLe {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e₁ e₂ : HExpr} {wm om : ℕ → ℕ} {rem v₁ v₂ : ℕ}
    (hsp : max e₂.depth (e₁.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl1 : e₁.LoadsGe 32 w R A Dc wm) (hl2 : e₂.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm e₁ = some v₁) (he2 : evalHExpr w R A Dc wm e₂ = some v₂)
    (hle : v₁ ≤ v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 102 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertLe e₁ e₂) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e₁ + hExprCost w e₂ + 102) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  have he : evalHExpr w R A Dc wm (.bin .ult e₂ e₁) = some 0 := by
    simp [evalHExpr, he1, he2, evalMemBinOp, show ¬ v₂ < v₁ by omega]
  have hdef : hAssertLe e₁ e₂ = hAssertZero (.bin .ult e₂ e₁) := rfl
  have hcost : hExprCost w (.bin .ult e₂ e₁) + 60 = hExprCost w e₁ + hExprCost w e₂ + 102 := by
    dsimp only [hExprCost]; omega
  rw [hdef]
  obtain ⟨wm', rem', hev, hrem', hfr⟩ := evalMemStmt_hAssertZero hw
    (om := om) (rem := rem) (e := .bin .ult e₂ e₁) hsp ⟨hv2, hv1⟩ hwm ⟨hl2, hl1⟩ he
    (by omega)
  exact ⟨wm', rem', hev, by omega, hfr⟩

lemma hEvalRStmt_compileMemStmt_hAssertLe_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w) {e₁ e₂ : HExpr} {v₁ v₂ : ℕ}
    (hsp : max e₂.depth (e₁.depth + 1) ≤ 32)
    (hv1 : e₁.VarsIn 32 (2 ^ w)) (hv2 : e₂.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hl1 : e₁.LoadsGe 32 w R A Dc m.workMem) (hl2 : e₂.LoadsGe 32 w R A Dc m.workMem)
    (he1 : evalHExpr w R A Dc m.workMem e₁ = some v₁)
    (he2 : evalHExpr w R A Dc m.workMem e₂ = some v₂)
    (hgt : v₂ < v₁) (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertLe e₁ e₂)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertLe e₁ e₂)) m r rem =
      none := by
  have he : evalHExpr w R A Dc m.workMem (.bin .ult e₂ e₁) = some 1 := by
    simp [evalHExpr, he1, he2, evalMemBinOp, hgt]
  exact hEvalRStmt_compileMemStmt_hAssertZero_reject hw h32 (e := .bin .ult e₂ e₁) hsp
    ⟨hv2, hv1⟩ m r rem hp hh hz hwm ⟨hl2, hl1⟩ he (by decide)
    (by dsimp only [hExprCost]; omega) hpc

lemma evalMemStmt_hAssertNZ {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {wm om : ℕ → ℕ} {rem val : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hne : val ≠ 0) (hrem : hExprCost w e + 24 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertNZ e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 24) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem val (by omega) hv hwm hl hev (by omega)
  have has : evalMemStmt w R A u Dc (.assertNZ 0) wm1 om rem1 =
      some (wm1, om, rem1 - 24) := by
    simp [evalMemStmt, show ¬ rem1 < 24 by omega, hsp1, hne]
  exact ⟨wm1, rem1 - 24, hMemStmt_seq_eq hw hwm hev1 has, by omega,
    fun a ha => hframe1 a (Or.inr (by omega))⟩

lemma hEvalRStmt_compileMemStmt_hAssertNZ_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w) {e : HExpr}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc m.workMem) (hev : evalHExpr w R A Dc m.workMem e = some 0)
    (hrem : hExprCost w e + 24 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertNZ e)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertNZ e)) m r rem = none := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, _⟩ :=
    evalMemStmt_compileHExpr w R A u Dc (by omega) e 0 m.workMem m.outMem rem 0 (by omega) hv
      hwm hl hev (by omega)
  refine evalRStmt_compileMemStmt_seq_reject w R A u Dc hw (compileHExpr 0 e) (.assertNZ 0)
    (compileHExpr_allSlotsLt w h32 0 e (by omega) hv) m r rem wm1 m.outMem rem1
    hwm hp hh hz hpc hev1
    (fun m1 r1 rem1' _ hp1 hh1 hz1 hpc1 hwm1 _ =>
      hEvalRStmt_compileMemStmt_assertNZ_zero w R A u Dc 0 (by omega) m1 r1 rem1' hp1 hh1 hz1
        (by rw [hwm1, hsp1]) (by omega) (by
          rw [hpc1]
          dsimp only [hAssertNZ] at hpc
          simp only [compileMemStmt, RStmt.instrCount] at hpc ⊢
          omega))

lemma evalMemStmt_hIfZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {sThen sElse : MemStmt} {wm om wm' om' : ℕ → ℕ} {rem rem' val : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem_e : hExprCost w e + 24 ≤ rem)
    (hBranch : ∀ wm1 rem1, (∀ a, 32 ≤ a → wm1 a = wm a) → (∀ a, wm1 a < 2 ^ w) →
      rem - (hExprCost w e + 24) ≤ rem1 →
      if val = 0 then
        evalMemStmt w R A u Dc sThen wm1 om rem1 = some (wm', om', rem')
      else
        evalMemStmt w R A u Dc sElse wm1 om rem1 = some (wm', om', rem')) :
    evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem = some (wm', om', rem') := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hframe1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem val (by omega) hv hwm hl hev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hge32 : ∀ a, 32 ≤ a → wm1 a = wm a := fun a ha => hframe1 a (Or.inr (by omega))
  have hif : evalMemStmt w R A u Dc (.ifZero 0 sThen sElse) wm1 om rem1 =
      some (wm', om', rem') := by
    rw [evalMemStmt, if_neg (by omega), hsp1]
    by_cases hv0 : val = 0
    · rw [if_pos hv0]
      have hbr := hBranch wm1 (rem1 - 18) hge32 hwm1_lt (by omega)
      rwa [if_pos hv0] at hbr
    · rw [if_neg hv0]
      have hbr := hBranch wm1 (rem1 - 24) hge32 hwm1_lt (by omega)
      rw [if_neg hv0] at hbr
      rw [hbr]
  exact hMemStmt_seq_eq hw hwm hev1 hif

lemma evalMemStmt_whileLt_forRange {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (sBody : MemStmt) (stepCost : ℕ)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_lo : ∀ n wm, Inv n wm → wm boundVar < 2 ^ w ∧
      (n = 0 ↔ wm boundVar ≤ wm idxVar) ∧ (0 < n → wm idxVar + 1 + (n - 1) = wm boundVar))
    (hStep : ∀ n wm om rem, 0 < n → Inv n wm → (∀ a, wm a < 2 ^ w) → stepCost ≤ rem →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om1, rem1) ∧
        rem - stepCost ≤ rem1 ∧
        wm1 idxVar = wm idxVar ∧ wm1 boundVar = wm boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm idxVar + 1))) :
    ∀ (n : ℕ) (wm om : ℕ → ℕ) (rem : ℕ),
      Inv n wm → (∀ a, wm a < 2 ^ w) → n * (stepCost + 174) + 36 ≤ rem →
      ∃ wm' om' rem',
        evalMemStmt w R A u Dc (.whileLt idxVar boundVar
          (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))) wm om rem =
          some (wm', om', rem') ∧
        rem - (n * (stepCost + 174) + 36) ≤ rem' ∧
        Inv 0 wm' := by
  intro n
  induction n with
  | zero =>
    intro wm om rem hI _ hrem
    have hge := (hInv_lo 0 wm hI).2.1.mp rfl
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
    exact ⟨wm, om, rem - 36, rfl, by omega, hI⟩
  | succ n ih =>
    intro wm om rem hI hwm hrem
    have hmul : (n + 1) * (stepCost + 174) = n * (stepCost + 174) + (stepCost + 174) := by ring
    obtain ⟨hb_lt, _, heq⟩ := hInv_lo (n + 1) wm hI
    have hheq := heq (Nat.succ_pos n)
    have hlt : wm idxVar < wm boundVar := by omega
    have hidx1_lt : wm idxVar + 1 < 2 ^ w := by omega
    obtain ⟨wm1, om1, rem1, hev1, hrem1, hi1, _, hInext⟩ :=
      hStep (n + 1) wm om (rem - 36) (Nat.succ_pos n) hI hwm (by omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om1 rem1 hev1
      hwm).2
    have hrem1_le : rem1 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om1 rem1 hev1 hwm).1
    have heinc : evalHExpr w R A Dc wm1 (.bin .add (.var idxVar) (.const 1)) =
        some (wm idxVar + 1) := by
      have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [evalHExpr, hi1, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wm2, rem2, hev2, hrem2, hval2, hfr2⟩ :=
      evalMemStmt_hAssign hw (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (om := om1) (rem := rem1) (by simp [HExpr.depth])
        ⟨hidx, trivial⟩ hwm1_lt ⟨trivial, trivial⟩ heinc
        (show hExprCost w (.bin .add (.var idxVar) (.const 1)) + 24 ≤ rem1 by
          dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    have hI2 : Inv n wm2 := by
      refine hInv_frame n (Function.update wm1 idxVar (wm idxVar + 1)) wm2 (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hwm2_lt :=
      (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om1 wm2 om1 rem2 hev2 hwm1_lt).2
    have hseq := hMemStmt_seq_eq hw hwm hev1 hev2
    have hrem2_le : rem2 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) _ wm om wm2 om1 rem2 hseq hwm).1
    obtain ⟨wm', om', rem', hevRec, hremRec, hIF⟩ :=
      ih wm2 om1 (rem2 - 30) hI2 hwm2_lt (by omega)
    rw [evalMemStmt, dif_neg (by omega), if_pos hlt, hseq]
    dsimp only
    rw [dif_neg (by omega), hevRec]
    refine ⟨wm', om', rem', rfl, by omega, hIF⟩

lemma evalMemStmt_hForRange {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    {wm om : ℕ → ℕ} {rem lo hi : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (_hle : lo ≤ hi)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar < 2 ^ w ∧
      (n = 0 ↔ wm' boundVar ≤ wm' idxVar) ∧ (0 < n → wm' idxVar + 1 + (n - 1) = wm' boundVar))
    (hStep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((hi - lo) * (stepCost + 174) + 36) ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om', rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((hi - lo) * (stepCost + 174) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign hw (om := om) (rem := rem) hlo_d hlo_v hwm hlo_l hlo_ev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hhi_l1, hhi_ev1'⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign hw (om := om) (rem := rem1) hhi_d hhi_v hwm1_lt hhi_l1 hhi_ev1' (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hI0 : Inv (hi - lo) wm2 := by
    refine hInv_init wm2 (fun a ha => ?_)
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  obtain ⟨wm', om', rem', hevW, hremW, hIF⟩ :=
    evalMemStmt_whileLt_forRange hw idxVar boundVar hidx hne sBody stepCost Inv hInv_frame
      hInv_lo hStep (hi - lo) wm2 om rem2 hI0 hwm2_lt (by omega)
  refine ⟨wm', om', rem', ?_, by omega, hIF⟩
  exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 rem' hwm hev1
    (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 rem' hwm1_lt hev2
      (by simpa [mSeqList] using hevW))

lemma hEvalRStmt_whileLt_forRange_reject_at {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (sBody : MemStmt) (hsB : sBody.AllSlotsLt (2 ^ w)) (stepCost remNeed : ℕ)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_lo : ∀ n wm, Inv n wm → wm boundVar < 2 ^ w ∧
      (n = 0 ↔ wm boundVar ≤ wm idxVar) ∧ (0 < n → wm idxVar + 1 + (n - 1) = wm boundVar))
    (hStep : ∀ n wm om rem, 0 < n → Inv n wm → (∀ a, wm a < 2 ^ w) → stepCost ≤ rem →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om1, rem1) ∧
        rem - stepCost ≤ rem1 ∧
        wm1 idxVar = wm idxVar ∧ wm1 boundVar = wm boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm idxVar + 1))) :
    ∀ (k n : ℕ) (mL : SeqMachine) (rL remL : ℕ),
      k < n → Inv n mL.workMem → (∀ a, mL.workMem a < 2 ^ w) →
      mL.padded = false → mL.halted = none → mL.regs rZeroReg = 0 →
      mL.regs 0 = mL.workMem idxVar → mL.regs 1 = mL.workMem boundVar →
      k * (stepCost + 150) + (12 + remNeed) ≤ remL →
      mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList
        [compileMemStmt w (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))),
          rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8])).instrCount < 2 ^ w →
      (∀ wm1 m1 r1 rem1, Inv (n - k) wm1 → (∀ a, wm1 a < 2 ^ w) →
        m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
        m1.pc = mL.pc + 10 → m1.workMem = wm1 → remNeed ≤ rem1 →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sBody) m1 r1 rem1 = none) →
      evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList
        [compileMemStmt w (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))),
          rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8])) mL rL remL = none := by
  intro k
  induction k with
  | zero =>
    intro n mL rL remL hk hI hwm hp hh hz hr0 hr1 hrem hpc hRej
    obtain ⟨_, _, heq⟩ := hInv_lo n mL.workMem hI
    have hheq := heq hk
    have hlt : mL.workMem idxVar < mL.workMem boundVar := by omega
    refine hEvalRStmt_whileLt_inner_reject_now w R A u Dc idxVar boundVar
      (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))) mL rL remL hp hh hr0 hr1
      hlt (by omega) hpc (fun m1 r1 hp1 hh1 hz1 hpc1 hwm1 _ => ?_) hz
    refine hEvalRStmt_compileMemStmt_seq_left w R A u Dc sBody _ m1 r1 (remL - 12) ?_
    exact hRej mL.workMem m1 r1 (remL - 12) (by simpa using hI) hwm hp1 hh1 hz1 hpc1 hwm1
      (by omega)
  | succ k ih =>
    intro n mL rL remL hk hI hwm hp hh hz hr0 hr1 hrem hpc hRej
    have hmul : (k + 1) * (stepCost + 150) = k * (stepCost + 150) + (stepCost + 150) := by ring
    obtain ⟨hb_lt, _, heq⟩ := hInv_lo n mL.workMem hI
    have hheq := heq (by omega)
    have hlt : mL.workMem idxVar < mL.workMem boundVar := by omega
    have hidx1_lt : mL.workMem idxVar + 1 < 2 ^ w := by omega
    obtain ⟨wm1, om1, rem1, hev1, hrem1, hi1, _, hInext⟩ :=
      hStep n mL.workMem mL.outMem (remL - 12) (by omega) hI hwm (by omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) (remL - 12) sBody mL.workMem
      mL.outMem wm1 om1 rem1 hev1 hwm).2
    have hrem1_le : rem1 ≤ remL - 12 :=
      (evalMemStmt_props w R A u Dc (by omega) (remL - 12) sBody mL.workMem mL.outMem wm1 om1
        rem1 hev1 hwm).1
    have heinc : evalHExpr w R A Dc wm1 (.bin .add (.var idxVar) (.const 1)) =
        some (mL.workMem idxVar + 1) := by
      have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      simp [evalHExpr, hi1, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wm2, rem2, hev2, hrem2, hval2, hfr2⟩ :=
      evalMemStmt_hAssign (by omega) (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (om := om1) (rem := rem1) (by simp [HExpr.depth])
        ⟨hidx, trivial⟩ hwm1_lt ⟨trivial, trivial⟩ heinc
        (show hExprCost w (.bin .add (.var idxVar) (.const 1)) + 24 ≤ rem1 by
          dsimp only [hExprCost]; omega)
    dsimp only [hExprCost] at hrem2
    have hI2 : Inv (n - 1) wm2 := by
      refine hInv_frame (n - 1) (Function.update wm1 idxVar (mL.workMem idxVar + 1)) wm2
        (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hwm2_lt :=
      (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om1 wm2 om1 rem2 hev2 hwm1_lt).2
    have hrem2_le : rem2 ≤ rem1 :=
      (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om1 wm2 om1 rem2 hev2 hwm1_lt).1
    have hseq := hMemStmt_seq_eq (by omega) hwm hev1 hev2
    have hsStep_slots :
        (MemStmt.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))).AllSlotsLt
          (2 ^ w) :=
      ⟨hsB, hAssign_allSlotsLt w idxVar _ hidx.2 h32 (by simp [HExpr.depth]) ⟨hidx, trivial⟩⟩
    refine hEvalRStmt_whileLt_inner_reject_step w R A u Dc hw idxVar boundVar _ hidx.2 hbnd.2
      hsStep_slots mL rL remL hwm hp hh hz hr0 hr1 hlt (by omega) hpc hseq (by omega) ?_
    intro m2 r2 rem2 hp2 hh2 hz2 hpc2 hwm2 hom2 hm2_0 hm2_1 hrem2_lo hrem2_hi
    have hwm2' : ∀ a, m2.workMem a < 2 ^ w := by rw [hwm2]; exact hwm2_lt
    have hI2' : Inv (n - 1) m2.workMem := by rw [hwm2]; exact hI2
    refine ih (n - 1) m2 r2 rem2 (by omega) hI2' hwm2' hp2 hh2 hz2
      (by rw [hm2_0, hwm2]) (by rw [hm2_1, hwm2]) (by omega) (by rw [hpc2]; exact hpc) ?_
    intro wm1' m1 r1 rem1' hI' hwm1' hp1 hh1 hz1 hpc1 hw1' hrem1'
    have hsub : n - 1 - k = n - (k + 1) := by omega
    rw [hsub] at hI'
    exact hRej wm1' m1 r1 rem1' hI' hwm1' hp1 hh1 hz1 (by rw [hpc1, hpc2]) hw1' hrem1'

lemma hEvalRStmt_compileMemStmt_hForRange_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (hsB : sBody.AllSlotsLt (2 ^ w)) (stepCost remNeed : ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem lo hi k : ℕ)
    (hp : m.padded = false) (hh : m.halted = none) (hz : m.regs rZeroReg = 0)
    (hwm : ∀ a, m.workMem a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc m.workMem)
    (hlo_ev : evalHExpr w R A Dc m.workMem loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = m.workMem a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hk : k < hi - lo)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update m.workMem idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar < 2 ^ w ∧
      (n = 0 ↔ wm' boundVar ≤ wm' idxVar) ∧ (0 < n → wm' idxVar + 1 + (n - 1) = wm' boundVar))
    (hStep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hRej : ∀ wm1 m1 r1 rem1, Inv ((hi - lo) - k) wm1 → (∀ a, wm1 a < 2 ^ w) →
      m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      m1.pc = m.pc + 5 * (compileMemStmt w (hAssign idxVar loE)).instrCount +
        5 * (compileMemStmt w (hAssign boundVar hiE)).instrCount + 20 + 10 →
      m1.workMem = wm1 → remNeed ≤ rem1 →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sBody) m1 r1 rem1 = none)
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      (k * (stepCost + 150) + 36 + remNeed) ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hForRange idxVar boundVar loE hiE sBody)).instrCount <
      2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hForRange idxVar boundVar loE hiE sBody)) m r rem = none := by
  let s1 := hAssign idxVar loE
  let s2 := hAssign boundVar hiE
  let s3 := MemStmt.whileLt idxVar boundVar
    (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))
  change evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq s1 (.seq s2 s3))) m r rem =
    none
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (om := m.outMem) (rem := rem) hlo_d hlo_v hwm hlo_l hlo_ev
      (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem s1 m.workMem m.outMem wm1 m.outMem
    rem1 hev1 hwm).2
  refine evalRStmt_compileMemStmt_seq_reject w R A u Dc hw s1 (.seq s2 s3)
    (hAssign_allSlotsLt w idxVar loE hidx.2 h32 hlo_d hlo_v) m r rem wm1 m.outMem rem1
    hwm hp hh hz hpc hev1
    (fun m1 r1 rem1' hrem1' hp1 hh1 hz1 hpc1 hwm1 _ => ?_)
  have hwm1' : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwm1_lt
  obtain ⟨hhi_l1, hhi_ev1'⟩ := hhi_ev1 m1.workMem (by rw [hwm1]; exact hfr1)
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (om := m1.outMem) (rem := rem1') hhi_d hhi_v hwm1' hhi_l1
      hhi_ev1' (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1' s2 m1.workMem m1.outMem wm2
    m1.outMem rem2 hev2 hwm1').2
  have hpcq1 : m1.pc + 5 * (compileMemStmt w (.seq s2 s3)).instrCount < 2 ^ w := by
    rw [hpc1]
    dsimp only [s1, s2, s3] at hpc ⊢
    dsimp only [hForRange, mSeqList] at hpc
    simp only [compileMemStmt, RStmt.instrCount] at hpc ⊢
    omega
  refine evalRStmt_compileMemStmt_seq_reject w R A u Dc hw s2 s3
    (hAssign_allSlotsLt w boundVar hiE hbnd.2 h32 hhi_d hhi_v) m1 r1 rem1' wm2 m1.outMem rem2
    hwm1' hp1 hh1 hz1 hpcq1 hev2
    (fun m2 r2 rem2' hrem2' hp2 hh2 hz2 hpc2 hwm2 _ => ?_)
  have hpcq2 : m2.pc + 5 * (compileMemStmt w s3).instrCount < 2 ^ w := by
    rw [hpc2]
    simp only [compileMemStmt, RStmt.instrCount] at hpcq1 ⊢
    omega
  have hwm2' : ∀ a, m2.workMem a < 2 ^ w := by rw [hwm2]; exact hwm2_lt
  have hI0 : Inv (hi - lo) m2.workMem := by
    refine hInv_init m2.workMem (fun a ha => ?_)
    rw [hwm2]
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba, hwm1]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  have hpc_r0 : m2.pc + 10 < 2 ^ w := by
    simp [s3, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
      at hpcq2
    omega
  have hev_r0 := hEvalRStmt_rReadWorkConst w R A u Dc 0 8 idxVar ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hidx.2 m2 r2 rem2' hp2 hh2 (hwm2' idxVar) (by omega)
    hpc_r0
  have hz_r0 : Function.update (Function.update m2.regs 8 idxVar) 0 (m2.workMem idxVar)
      rZeroReg = 0 := by
    simp [show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 0 by decide, hz2]
  have hpc_r1 : m2.pc + 10 + 10 < 2 ^ w := by
    simp [s3, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
      at hpcq2
    omega
  have hev_r1 := hEvalRStmt_rReadWorkConst w R A u Dc 1 8 boundVar ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hbnd.2
    { regs := Function.update (Function.update m2.regs 8 idxVar) 0 (m2.workMem idxVar),
      pc := m2.pc + 10, padded := false, halted := none,
      workMem := m2.workMem, outMem := m2.outMem }
    (r2 + 12) (rem2' - 12) rfl rfl (hwm2' boundVar) (by omega) hpc_r1
  let mL : SeqMachine :=
    { regs := Function.update (Function.update (Function.update (Function.update
        m2.regs 8 idxVar) 0 (m2.workMem idxVar)) 8 boundVar) 1 (m2.workMem boundVar),
      pc := m2.pc + 10 + 10, padded := false, halted := none,
      workMem := m2.workMem, outMem := m2.outMem }
  have hmL_z : mL.regs rZeroReg = 0 := by
    simp [mL, show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide,
      show rZeroReg ≠ 0 by decide, hz2]
  have hmL_0 : mL.regs 0 = mL.workMem idxVar := by simp [mL]
  have hmL_1 : mL.regs 1 = mL.workMem boundVar := by simp [mL]
  have hpcL : mL.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w (.seq sBody
      (hAssign idxVar (.bin .add (.var idxVar) (.const 1)))),
      rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8])).instrCount < 2 ^ w := by
    dsimp only [mL]
    simp [s3, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork, RStmt.instrCount]
      at hpcq2 ⊢
    omega
  dsimp only [s3, compileMemStmt, rSeqList]
  rw [evalRStmt_seq, hev_r0]; dsimp only
  rw [evalRStmt_seq, hev_r1]; dsimp only
  refine hEvalRStmt_whileLt_forRange_reject_at hw h32 idxVar boundVar hidx hbnd hne sBody hsB
    stepCost remNeed Inv hInv_frame hInv_lo hStep k (hi - lo) mL (r2 + 24) (rem2' - 24) hk hI0
    hwm2' rfl rfl hmL_z hmL_0 hmL_1 (by omega) hpcL ?_
  intro wm1' m3 r3 rem3 hI3 hwm3 hp3 hh3 hz3 hpc3 hwm3_eq hrem3
  exact hRej wm1' m3 r3 rem3 hI3 hwm3 hp3 hh3 hz3
    (by dsimp only [mL] at hpc3; rw [hpc3, hpc2, hpc1]) hwm3_eq hrem3

lemma evalHExpr_const {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {v : ℕ}
    (hv : v < 2 ^ w) : evalHExpr w R A Dc wm (eC v) = some v := by
  simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hv]

lemma evalHExpr_var {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} (s : ℕ) :
    evalHExpr w R A Dc wm (eV s) = some (wm s) := rfl

lemma evalHExpr_add {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hab : a + b < 2 ^ w) : evalHExpr w R A Dc wm (eAdd e₁ e₂) = some (a + b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hab]

lemma evalHExpr_sub {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hle : b ≤ a) :
    evalHExpr w R A Dc wm (eSub e₁ e₂) = some (a - b) := by
  simp only [evalHExpr, h1, h2, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt hb, Option.some.injEq]
  have heq : a + (2 ^ w - b) = (a - b) + 2 ^ w := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma evalHExpr_mul {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hab : a * b < 2 ^ w) (hb : b < 2 ^ (w - 1)) :
    evalHExpr w R A Dc wm (eMul e₁ e₂) = some (a * b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, hab, hb]

lemma evalHExpr_div {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    evalHExpr w R A Dc wm (eDiv e₁ e₂) = some (a / b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, ha, hb0, hb2]

lemma evalHExpr_mod {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (ha : a < 2 ^ (w - 1)) (hb0 : 0 < b) (hb2 : 2 * b ≤ 2 ^ w) :
    evalHExpr w R A Dc wm (eMod e₁ e₂) = some (a % b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, ha, hb0, hb2]

lemma evalHExpr_ult {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eUlt e₁ e₂) = some (if a < b then 1 else 0) := by
  simp [evalHExpr, h1, h2, evalMemBinOp]

lemma evalHExpr_xor {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eXor e₁ e₂) = some (a ^^^ b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp]

lemma evalHExpr_load {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e : HExpr} {a : ℕ}
    (h1 : evalHExpr w R A Dc wm e = some a) :
    evalHExpr w R A Dc wm (eLoad e) = some (wm a) := by
  simp [evalHExpr, h1]

lemma evalHExpr_descr {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e : HExpr} {a : ℕ}
    (h1 : evalHExpr w R A Dc wm e = some a) (ha : a < R * A) (hdc : Dc a < 2 ^ w) :
    evalHExpr w R A Dc wm (eDescr e) = some (Dc a) := by
  simp [evalHExpr, h1, ha, ramWordMask, Nat.mod_eq_of_lt hdc]

/-! ### §4B.2: Constant Bounds, Static Tables, `S1Inst` Builders, and Initial State -/

def HExpr.maxConst : HExpr → ℕ
  | .const v => v
  | .var _ => 0
  | .bin _ e₁ e₂ => max e₁.maxConst e₂.maxConst
  | .load e => e.maxConst
  | .descr e => e.maxConst

def MemStmt.maxConst : MemStmt → ℕ
  | .nop => 0
  | .setConst _ v => v
  | .copy _ _ => 0
  | .binOp _ _ _ _ => 0
  | .loadInd _ _ => 0
  | .storeInd _ _ => 0
  | .loadDescr _ _ => 0
  | .storeOut _ _ => 0
  | .assertNZ _ => 0
  | .seq s₁ s₂ => max s₁.maxConst s₂.maxConst
  | .ifZero _ s₁ s₂ => max s₁.maxConst s₂.maxConst
  | .whileLt _ _ s => s.maxConst

def MemStmt.maxSlot : MemStmt → ℕ
  | .nop => 0
  | .setConst d _ => d
  | .copy d s => max d s
  | .binOp _ d a b => max d (max a b)
  | .loadInd d a => max d a
  | .storeInd a v => max a v
  | .loadDescr d a => max d a
  | .storeOut a v => max a v
  | .assertNZ c => c
  | .seq s₁ s₂ => max s₁.maxSlot s₂.maxSlot
  | .ifZero c s₁ s₂ => max c (max s₁.maxSlot s₂.maxSlot)
  | .whileLt a b s => max a (max b s.maxSlot)

lemma memStmt_allConstsLt_of_maxConst_lt {Bnd : ℕ} (h0 : 0 < Bnd) :
    ∀ s : MemStmt, s.maxConst < Bnd → s.AllConstsLt Bnd
  | .nop, _ => trivial
  | .setConst _ v, h => by simpa [MemStmt.AllConstsLt, MemStmt.maxConst] using h
  | .copy _ _, _ => trivial
  | .binOp _ _ _ _, _ => trivial
  | .loadInd _ _, _ => trivial
  | .storeInd _ _, _ => trivial
  | .loadDescr _ _, _ => trivial
  | .storeOut _ _, _ => trivial
  | .assertNZ _, _ => trivial
  | .seq s₁ s₂, h => by
    dsimp only [MemStmt.maxConst] at h
    exact ⟨memStmt_allConstsLt_of_maxConst_lt h0 s₁ (by omega),
      memStmt_allConstsLt_of_maxConst_lt h0 s₂ (by omega)⟩
  | .ifZero _ s₁ s₂, h => by
    dsimp only [MemStmt.maxConst] at h
    exact ⟨memStmt_allConstsLt_of_maxConst_lt h0 s₁ (by omega),
      memStmt_allConstsLt_of_maxConst_lt h0 s₂ (by omega)⟩
  | .whileLt _ _ s, h => by
    dsimp only [MemStmt.maxConst] at h
    exact memStmt_allConstsLt_of_maxConst_lt h0 s h

lemma memStmt_allSlotsLt_of_maxSlot_lt {Bnd : ℕ} (h0 : 0 < Bnd) :
    ∀ s : MemStmt, s.maxSlot < Bnd → s.AllSlotsLt Bnd
  | .nop, h => by simp [MemStmt.AllSlotsLt]
  | .setConst d _, h => by simpa [MemStmt.AllSlotsLt, MemStmt.maxSlot] using h
  | .copy d s, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega⟩
  | .binOp _ d a b, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega, by omega⟩
  | .loadInd d a, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega⟩
  | .storeInd a v, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega⟩
  | .loadDescr d a, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega⟩
  | .storeOut a v, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega⟩
  | .assertNZ c, h => by simpa [MemStmt.AllSlotsLt, MemStmt.maxSlot] using h
  | .seq s₁ s₂, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨memStmt_allSlotsLt_of_maxSlot_lt h0 s₁ (by omega),
      memStmt_allSlotsLt_of_maxSlot_lt h0 s₂ (by omega)⟩
  | .ifZero c s₁ s₂, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, memStmt_allSlotsLt_of_maxSlot_lt h0 s₁ (by omega),
      memStmt_allSlotsLt_of_maxSlot_lt h0 s₂ (by omega)⟩
  | .whileLt a b s, h => by
    dsimp only [MemStmt.maxSlot] at h
    exact ⟨by omega, by omega, memStmt_allSlotsLt_of_maxSlot_lt h0 s (by omega)⟩

lemma compileHExpr_maxConst : ∀ sp (e : HExpr), (compileHExpr sp e).maxConst = e.maxConst
  | _, .const _ => rfl
  | _, .var _ => rfl
  | sp, .bin _ e₁ e₂ => by
    simp only [compileHExpr, mSeqList, MemStmt.maxConst, HExpr.maxConst]
    rw [compileHExpr_maxConst sp e₁, compileHExpr_maxConst (sp + 1) e₂]
    omega
  | sp, .load e => by
    simp only [compileHExpr, mSeqList, MemStmt.maxConst, HExpr.maxConst]
    rw [compileHExpr_maxConst sp e]; omega
  | sp, .descr e => by
    simp only [compileHExpr, mSeqList, MemStmt.maxConst, HExpr.maxConst]
    rw [compileHExpr_maxConst sp e]; omega

lemma mSeqList_maxConst (ss : List MemStmt) :
    (mSeqList ss).maxConst ≤ ss.foldl (fun acc s => max acc s.maxConst) 0 := by
  have aux : ∀ acc, (mSeqList ss).maxConst ≤
      ss.foldl (fun a s => max a s.maxConst) acc → True := fun _ _ => trivial
  clear aux
  have hfold : ∀ (l : List MemStmt) (acc : ℕ),
      acc ≤ l.foldl (fun a s => max a s.maxConst) acc ∧
      (∀ s ∈ l, s.maxConst ≤ l.foldl (fun a s => max a s.maxConst) acc) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons x xs ih =>
      intro acc
      have h := ih (max acc x.maxConst)
      refine ⟨le_trans (le_max_left _ _) h.1, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hxs
      · exact le_trans (le_max_right _ _) h.1
      · exact h.2 s hxs
  have hmain : ∀ l : List MemStmt,
      (mSeqList l).maxConst ≤ l.foldl (fun a s => max a s.maxConst) 0 := by
    intro l
    induction l with
    | nil => simp [mSeqList, MemStmt.maxConst]
    | cons x xs ih =>
      cases xs with
      | nil => simp [mSeqList]
      | cons y ys =>
        dsimp only [mSeqList, MemStmt.maxConst]
        refine max_le (hfold (x :: y :: ys) 0 |>.2 x (by simp)) ?_
        have hstep := ih
        have hmon : ∀ (l' : List MemStmt) a b, a ≤ b →
            l'.foldl (fun acc s => max acc s.maxConst) a ≤
              l'.foldl (fun acc s => max acc s.maxConst) b := by
          intro l'
          induction l' with
          | nil => intro _ _ h; exact h
          | cons z zs ihz =>
            intro a b hab
            exact ihz (max a z.maxConst) (max b z.maxConst) (max_le_max hab le_rfl)
        exact hstep.trans (hmon (y :: ys) 0 (max 0 x.maxConst) (Nat.zero_le _))
  exact hmain ss

lemma hAssign_maxConst (dst : ℕ) (e : HExpr) :
    (hAssign dst e).maxConst = e.maxConst := by
  simp [hAssign, MemStmt.maxConst, compileHExpr_maxConst]

lemma hStore_maxConst (e₁ e₂ : HExpr) :
    (hStore e₁ e₂).maxConst = max e₁.maxConst e₂.maxConst := by
  simp [hStore, mSeqList, MemStmt.maxConst, compileHExpr_maxConst]

lemma hStoreOut_maxConst (e₁ e₂ : HExpr) :
    (hStoreOut e₁ e₂).maxConst = max e₁.maxConst e₂.maxConst := by
  simp [hStoreOut, mSeqList, MemStmt.maxConst, compileHExpr_maxConst]

lemma hAssertZero_maxConst (e : HExpr) :
    (hAssertZero e).maxConst = max 1 e.maxConst := by
  simp [hAssertZero, mSeqList, MemStmt.maxConst, compileHExpr_maxConst]; omega

lemma hAssertEq_maxConst (e₁ e₂ : HExpr) :
    (hAssertEq e₁ e₂).maxConst = max 1 (max e₁.maxConst e₂.maxConst) := by
  simp [hAssertEq, hAssertZero_maxConst, HExpr.maxConst]

lemma hAssertLe_maxConst (e₁ e₂ : HExpr) :
    (hAssertLe e₁ e₂).maxConst = max 1 (max e₂.maxConst e₁.maxConst) := by
  simp [hAssertLe, hAssertZero_maxConst, HExpr.maxConst]

lemma hAssertNZ_maxConst (e : HExpr) :
    (hAssertNZ e).maxConst = e.maxConst := by
  simp [hAssertNZ, MemStmt.maxConst, compileHExpr_maxConst]

lemma hIfZero_maxConst (e : HExpr) (s₁ s₂ : MemStmt) :
    (hIfZero e s₁ s₂).maxConst = max e.maxConst (max s₁.maxConst s₂.maxConst) := by
  simp [hIfZero, MemStmt.maxConst, compileHExpr_maxConst]

lemma hForRange_maxConst (idxVar boundVar : ℕ) (loE hiE : HExpr) (sBody : MemStmt) :
    (hForRange idxVar boundVar loE hiE sBody).maxConst =
      max loE.maxConst (max hiE.maxConst (max 1 sBody.maxConst)) := by
  simp [hForRange, mSeqList, hAssign_maxConst, MemStmt.maxConst, HExpr.maxConst]
  omega

private lemma hMaxSlot_bitsBE {a b c d e f g : ℕ}
    (ha : a < 200) (hb : b < 200) (hc : c < 200) (hd : d < 200)
    (he : e < 200) (hf : f < 200) (hg : g < 200) :
    (mEmitBitsBE a b c d e f g).maxSlot < 200 := by
  simp only [mEmitBitsBE, mSeqList, MemStmt.maxSlot, Nat.max_lt]
  repeat' (first | apply And.intro | assumption)

private lemma hMaxSlot_repBit {a b c d e v : ℕ}
    (ha : a < 200) (hb : b < 200) (hc : c < 200) (hd : d < 200) (he : e < 200) :
    (mEmitRepBit a b c d e v).maxSlot < 200 := by
  simp only [mEmitRepBit, mSeqList, MemStmt.maxSlot, Nat.max_lt]
  repeat' (first | apply And.intro | assumption)

private lemma hMaxSlot_copyDescrSlice {a b c d e f g : ℕ}
    (ha : a < 200) (hb : b < 200) (hc : c < 200) (hd : d < 200)
    (he : e < 200) (hf : f < 200) (hg : g < 200) :
    (mCopyDescrSlice a b c d e f g).maxSlot < 200 := by
  simp only [mCopyDescrSlice, mSeqList, MemStmt.maxSlot, Nat.max_lt]
  repeat' (first | apply And.intro | assumption)

private lemma hMaxSlot_emitXIn {a b c d e f g : ℕ}
    (ha : a < 200) (hb : b < 200) (hc : c < 200) (hd : d < 200)
    (he : e < 200) (hf : f < 200) (hg : g < 200) :
    (mEmitXIn a b c d e f g).maxSlot < 200 := by
  simp only [mEmitXIn, mSeqList, MemStmt.maxSlot, Nat.max_lt]
  repeat' (first | apply And.intro | assumption)

private lemma hMaxSlot_emitArgs {a b c d e f g h i j k l m : ℕ}
    (ha : a < 200) (hb : b < 200) (hc : c < 200) (hd : d < 200) (he : e < 200)
    (hf : f < 200) (hg : g < 200) (hh : h < 200) (hi : i < 200) (hj : j < 200)
    (hk : k < 200) (hl : l < 200) (hm : m < 200) :
    (mEmitArgs a b c d e f g h i j k l m).maxSlot < 200 := by
  simp only [mEmitArgs, mEmitBitsBE, mSeqList, MemStmt.maxSlot, Nat.max_lt]
  repeat' (first | apply And.intro | assumption)

lemma mEmitSymProgJobTight_maxSlot_lt :
    (mEmitSymProgJobTight emitRegs).maxSlot < 200 := by
  have h1 : (mEmitTrie emitRegs.sPtr emitRegs.strieStart emitRegs.strieCount emitRegs.clen
      emitRegs.c1 emitRegs.c3 emitRegs.sIdx emitRegs.sRec emitRegs.sTag emitRegs.sF1 emitRegs.sF2
      emitRegs.sInnerIdx emitRegs.sTmp1 emitRegs.sTmp2).maxSlot < 200 := by
    simp only [mEmitTrie, mEmitBitsBE, mEmitRepBit, mSeqList, MemStmt.maxSlot, emitRegs, Nat.max_lt]
    repeat' (first | apply And.intro | decide)
  have h2 : (mEmitLib emitRegs.sPtr emitRegs.slibStart emitRegs.slibCount emitRegs.clen
      emitRegs.c1 emitRegs.c2 emitRegs.c6 emitRegs.sIdx emitRegs.sGIdx emitRegs.sRec emitRegs.sF1
      emitRegs.sF2 emitRegs.sF3 emitRegs.sF4 emitRegs.sNumA emitRegs.sAStart emitRegs.sInnerIdx
      emitRegs.sTmp1 emitRegs.sTmp2).maxSlot < 200 := by
    simp only [mEmitLib, mEmitBitsBE, mSeqList, MemStmt.maxSlot, emitRegs, Nat.max_lt]
    repeat' (first | apply And.intro | decide)
  have h3 : (mEmitSymOps emitRegs.sPtr emitRegs.sopsStart emitRegs.sopsCount emitRegs.clen
      emitRegs.c1 emitRegs.c2 emitRegs.c7 emitRegs.sIdx emitRegs.sRec emitRegs.sTag emitRegs.sF1
      emitRegs.sF2 emitRegs.sF3 emitRegs.sF4 emitRegs.sNumA emitRegs.sAStart emitRegs.sAIdx
      emitRegs.sARec emitRegs.sOff emitRegs.sStr emitRegs.sInnerIdx emitRegs.sTmp1
      emitRegs.sTmp2).maxSlot < 200 := by
    simp only [mEmitSymOps, mEmitArgs, mEmitBitsBE, mSeqList, MemStmt.maxSlot, emitRegs, Nat.max_lt]
    repeat' (first | apply And.intro | decide)
  have h4 := hMaxSlot_repBit (a := emitRegs.sPtr) (b := emitRegs.clen) (c := emitRegs.c1)
    (d := emitRegs.sIdx) (e := emitRegs.sTmp1) (v := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := hMaxSlot_bitsBE (a := emitRegs.sPtr) (b := emitRegs.sNumHid) (c := emitRegs.clen)
    (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1) (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := hMaxSlot_emitXIn (a := emitRegs.sPtr) (b := emitRegs.sxInStart) (c := emitRegs.snumIn)
    (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1) (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdata : (mEmitSymData emitRegs).maxSlot < 200 := by
    simp only [mEmitSymData, mSeqList, MemStmt.maxSlot, Nat.max_lt, h4, h5, h6, h1, h2, h3,
      true_and, and_true]
    repeat' (first | apply And.intro | decide)
  have hb1 := hMaxSlot_bitsBE (a := emitRegs.sPtr) (b := emitRegs.cvSymTM) (c := emitRegs.clen)
    (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1) (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb2 := hMaxSlot_bitsBE (a := emitRegs.sPtr) (b := emitRegs.sDLen) (c := emitRegs.clen)
    (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1) (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb3 := hMaxSlot_bitsBE (a := emitRegs.sPtr) (b := emitRegs.sNumHid) (c := emitRegs.clen)
    (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1) (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := hMaxSlot_copyDescrSlice (a := emitRegs.sPtr) (b := emitRegs.ctblDc)
    (c := emitRegs.ctblLen) (d := emitRegs.c1) (e := emitRegs.sIdx) (f := emitRegs.sTmp1)
    (g := emitRegs.sTmp2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbuf : (mWriteSymProgBufTight emitRegs).maxSlot < 200 := by
    simp only [mWriteSymProgBufTight, mSeqList, MemStmt.maxSlot, Nat.max_lt, hdata, hb1, hb2, hb3,
      hc, true_and, and_true]
    repeat' (first | apply And.intro | decide)
  have hser : (mEmitSerializedJob emitRegs.sProc emitRegs.sPos emitRegs.sOutAddr emitRegs.cjbStart
      emitRegs.sTotLen emitRegs.cw emitRegs.cu16 emitRegs.cr emitRegs.c1 emitRegs.sIdx
      emitRegs.sTmp1 emitRegs.sTmp2 emitRegs.sTmp3).maxSlot < 200 := by
    simp only [mEmitSerializedJob, mAssertLt, mSeqList, MemStmt.maxSlot, emitRegs, Nat.max_lt]
    repeat' (first | apply And.intro | decide)
  dsimp only [mEmitSymProgJobTight, mSeqList, MemStmt.maxSlot]
  exact max_lt hbuf hser

lemma mEmitSymProgJobTight_maxConst_lt :
    (mEmitSymProgJobTight emitRegs).maxConst < 128 := by
  have h0 : (0 : ℕ) < 128 := by decide
  have h1 : (1 : ℕ) < 128 := by decide
  have htrie : (mEmitTrie emitRegs.sPtr emitRegs.strieStart emitRegs.strieCount emitRegs.clen
      emitRegs.c1 emitRegs.c3 emitRegs.sIdx emitRegs.sRec emitRegs.sTag emitRegs.sF1 emitRegs.sF2
      emitRegs.sInnerIdx emitRegs.sTmp1 emitRegs.sTmp2).maxConst < 128 := by
    simp only [mEmitTrie, mEmitBitsBE, mEmitRepBit, mSeqList, MemStmt.maxConst, Nat.max_lt, h0,
      and_self]
  have hlib : (mEmitLib emitRegs.sPtr emitRegs.slibStart emitRegs.slibCount emitRegs.clen
      emitRegs.c1 emitRegs.c2 emitRegs.c6 emitRegs.sIdx emitRegs.sGIdx emitRegs.sRec emitRegs.sF1
      emitRegs.sF2 emitRegs.sF3 emitRegs.sF4 emitRegs.sNumA emitRegs.sAStart emitRegs.sInnerIdx
      emitRegs.sTmp1 emitRegs.sTmp2).maxConst < 128 := by
    simp only [mEmitLib, mEmitBitsBE, mSeqList, MemStmt.maxConst, Nat.max_lt, h0, and_self]
  have hops : (mEmitSymOps emitRegs.sPtr emitRegs.sopsStart emitRegs.sopsCount emitRegs.clen
      emitRegs.c1 emitRegs.c2 emitRegs.c7 emitRegs.sIdx emitRegs.sRec emitRegs.sTag emitRegs.sF1
      emitRegs.sF2 emitRegs.sF3 emitRegs.sF4 emitRegs.sNumA emitRegs.sAStart emitRegs.sAIdx
      emitRegs.sARec emitRegs.sOff emitRegs.sStr emitRegs.sInnerIdx emitRegs.sTmp1
      emitRegs.sTmp2).maxConst < 128 := by
    simp only [mEmitSymOps, mEmitArgs, mEmitBitsBE, mSeqList, MemStmt.maxConst, Nat.max_lt, h0,
      and_self]
  have hdata : (mEmitSymData emitRegs).maxConst < 128 := by
    dsimp only [mEmitSymData, mSeqList, MemStmt.maxConst]
    simp only [Nat.max_lt, mEmitRepBit, mEmitBitsBE, mEmitXIn, mSeqList, MemStmt.maxConst,
      htrie, hlib, hops, h0, h1, and_self]
  have hbuf : (mWriteSymProgBufTight emitRegs).maxConst < 128 := by
    dsimp only [mWriteSymProgBufTight, mSeqList, MemStmt.maxConst]
    simp only [Nat.max_lt, mEmitBitsBE, mCopyDescrSlice, mSeqList, MemStmt.maxConst,
      hdata, h0, and_self]
  have hser : (mEmitSerializedJob emitRegs.sProc emitRegs.sPos emitRegs.sOutAddr emitRegs.cjbStart
      emitRegs.sTotLen emitRegs.cw emitRegs.cu16 emitRegs.cr emitRegs.c1 emitRegs.sIdx
      emitRegs.sTmp1 emitRegs.sTmp2 emitRegs.sTmp3).maxConst < 128 := by
    simp only [mEmitSerializedJob, mAssertLt, mSeqList, MemStmt.maxConst, Nat.max_lt, h0,
      and_self]
  dsimp only [mEmitSymProgJobTight, mSeqList, MemStmt.maxConst]
  exact max_lt hbuf hser

/-- Write a static `List ℕ` sequentially to `wm[ptr0 .. ptr0 + xs.length)` via `sPtr`. -/
def hWriteStaticList (sPtr : ℕ) : List ℕ → MemStmt
  | [] => .nop
  | v :: xs =>
    .seq (.seq (hStore (eV sPtr) (eC v)) (hAssign sPtr (eAdd (eV sPtr) (eC 1))))
      (hWriteStaticList sPtr xs)

lemma hWriteStaticList_allSlotsLt (w sPtr : ℕ) (h32 : 32 ≤ 2 ^ w)
    (hs : 32 ≤ sPtr ∧ sPtr < 2 ^ w) :
    ∀ xs : List ℕ, (hWriteStaticList sPtr xs).AllSlotsLt (2 ^ w)
  | [] => trivial
  | v :: xs => by
    refine ⟨⟨hStore_allSlotsLt w (eV sPtr) (eC v) h32 (by simp [HExpr.depth])
        (by simp [HExpr.depth]) hs trivial,
      hAssign_allSlotsLt w sPtr _ hs.2 h32 (by simp [HExpr.depth]) ⟨hs, trivial⟩⟩,
      hWriteStaticList_allSlotsLt w sPtr h32 hs xs⟩

lemma hWriteStaticList_maxConst (Bnd sPtr : ℕ) :
    ∀ xs : List ℕ, (∀ v ∈ xs, v < Bnd) → 1 < Bnd → (hWriteStaticList sPtr xs).maxConst < Bnd
  | [], _, h1 => by simp only [hWriteStaticList, MemStmt.maxConst]; exact Nat.zero_lt_of_lt h1
  | v :: xs, hv, h1 => by
    dsimp only [hWriteStaticList, MemStmt.maxConst]
    rw [hStore_maxConst, hAssign_maxConst]
    simp only [HExpr.maxConst]
    have hv0 : v < Bnd := hv v (by simp)
    have hxs := hWriteStaticList_maxConst Bnd sPtr xs (fun u hu => hv u (by simp [hu])) h1
    omega

lemma hWriteStaticList_instrCount_step (w sPtr v : ℕ) :
    (compileMemStmt w (.seq (hStore (eV sPtr) (eC v))
      (hAssign sPtr (eAdd (eV sPtr) (eC 1))))).instrCount ≤ 64 := by
  simp only [compileMemStmt, hStore, hAssign, compileHExpr, mSeqList, rSeqList,
    rReadWorkConst, rWriteWorkConst, rImm, rAdd, rStoreWork, rLoadWork, RStmt.instrCount]
  omega

lemma hWriteStaticList_instrCount (w sPtr : ℕ) :
    ∀ xs : List ℕ, (compileMemStmt w (hWriteStaticList sPtr xs)).instrCount ≤ 64 * xs.length
  | [] => by simp [hWriteStaticList, compileMemStmt, RStmt.instrCount]
  | v :: xs => by
    have h1 := hWriteStaticList_instrCount_step w sPtr v
    have h2 := hWriteStaticList_instrCount w sPtr xs
    rw [hWriteStaticList, compileMemStmt, RStmt.instrCount]
    simp only [List.length_cons]
    omega

lemma evalMemStmt_hWriteStaticList {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    (sPtr : ℕ) (hs32 : 32 ≤ sPtr) :
    ∀ (xs : List ℕ) (wm om : ℕ → ℕ) (ptr0 rem : ℕ),
      (∀ a, wm a < 2 ^ w) → wm sPtr = ptr0 → 32 ≤ ptr0 → ptr0 + xs.length < 2 ^ w →
      (sPtr < ptr0 ∨ ptr0 + xs.length ≤ sPtr) →
      (∀ v ∈ xs, v < 2 ^ w) → 180 * xs.length ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc (hWriteStaticList sPtr xs) wm om rem = some (wm', om, rem') ∧
        rem - 180 * xs.length ≤ rem' ∧
        wm' sPtr = ptr0 + xs.length ∧
        (∀ i : Fin xs.length, wm' (ptr0 + i.val) = xs[i.val]) ∧
        (∀ a, 32 ≤ a → a ≠ sPtr → (a < ptr0 ∨ ptr0 + xs.length ≤ a) → wm' a = wm a)
  | [], wm, om, ptr0, rem, _, hptr, _, _, _, _, _ => by
    refine ⟨wm, rem, by simp [hWriteStaticList, evalMemStmt], by omega, hptr,
      fun i => i.elim0, fun _ _ _ _ => rfl⟩
  | v :: xs, wm, om, ptr0, rem, hwm, hptr, hp32, hp_lt, hdisj, hxs_w, hrem => by
    have hmul : 180 * (xs.length + 1) = 180 * xs.length + 180 := by ring
    have hv_w : v < 2 ^ w := hxs_w v (by simp)
    simp only [List.length_cons] at hp_lt hdisj hrem
    have hne_ptr : ptr0 ≠ sPtr := by
      rcases hdisj with h | h <;> omega
    have h1_w : 1 < 2 ^ w := by
      calc 1 < 2 ^ 2 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hp1_lt : ptr0 + 1 < 2 ^ w := by omega
    let wm1 := Function.update (Function.update (Function.update wm 0 ptr0) 1 v) ptr0 v
    have hev1 : evalMemStmt w R A u Dc (hStore (eV sPtr) (eC v)) wm om rem =
        some (wm1, om, rem - 24 - 18 - 30) := by
      simp only [hStore, mSeqList, compileHExpr, evalMemStmt, hptr, ramWordMask, Nat.sub_le,
        Nat.mod_eq_of_lt hv_w, show ¬ rem < 24 by omega, show ¬ rem - 24 < 18 by omega,
        show ¬ rem - 24 - 18 < 30 by omega, ↓reduceIte, ↓reduceDIte, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wm1]
    have hwm1_s : wm1 sPtr = ptr0 := by
      dsimp only [wm1]
      rw [Function.update_of_ne hne_ptr.symm, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hptr]
    let wm2 := Function.update (Function.update (Function.update (Function.update wm1 0 ptr0) 1 1)
      0 (ptr0 + 1)) sPtr (ptr0 + 1)
    have hev2 : evalMemStmt w R A u Dc (hAssign sPtr (eAdd (eV sPtr) (eC 1))) wm1 om
          (rem - 24 - 18 - 30) =
        some (wm2, om, rem - 24 - 18 - 30 - 24 - 18 - 42 - 24) := by
      simp only [hAssign, mSeqList, compileHExpr, evalMemStmt, evalMemBinOp, hwm1_s, ramWordMask,
        Nat.sub_le, Nat.mod_eq_of_lt h1_w, Nat.mod_eq_of_lt hp1_lt, Nat.zero_add,
        show ¬ rem - 24 - 18 - 30 < 24 by omega,
        show ¬ rem - 24 - 18 - 30 - 24 < 18 by omega,
        show ¬ rem - 24 - 18 - 30 - 24 - 18 < 42 by omega,
        show ¬ rem - 24 - 18 - 30 - 24 - 18 - 42 < 24 by omega,
        show rem - 24 - 18 - 30 - 24 - 18 - 42 ≤ rem - 24 - 18 - 30 by omega,
        ↓reduceIte, ↓reduceDIte, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wm2]
    have hwm2_lt : ∀ a, wm2 a < 2 ^ w := fun a => by
      dsimp only [wm2, wm1]
      by_cases has : a = sPtr
      · subst has; rw [Function.update_self]; exact hp1_lt
      · rw [Function.update_of_ne has]
        by_cases ha0 : a = 0
        · subst ha0; rw [Function.update_self]; exact hp1_lt
        · rw [Function.update_of_ne ha0]
          by_cases ha1 : a = 1
          · subst ha1; rw [Function.update_self]; exact h1_w
          · rw [Function.update_of_ne ha1, Function.update_of_ne ha0]
            by_cases hap : a = ptr0
            · subst hap; rw [Function.update_self]; exact hv_w
            · rw [Function.update_of_ne hap, Function.update_of_ne ha1,
                Function.update_of_ne ha0]
              exact hwm a
    have hwm2_s : wm2 sPtr = ptr0 + 1 := by simp only [wm2, Function.update_self]
    have hwm2_p : wm2 ptr0 = v := by
      dsimp only [wm2, wm1]
      rw [Function.update_of_ne hne_ptr, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    have hfr2 : ∀ a, 32 ≤ a → a ≠ sPtr → a ≠ ptr0 → wm2 a = wm a := fun a ha hns hnp => by
      dsimp only [wm2, wm1]
      rw [Function.update_of_ne hns, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne hnp, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hdisj' : sPtr < ptr0 + 1 ∨ (ptr0 + 1) + xs.length ≤ sPtr := by
      rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    obtain ⟨wm3, rem3, hev3, hrem3, hwm3_s, hidx3, hfr3⟩ :=
      @evalMemStmt_hWriteStaticList w R A u Dc hw sPtr hs32 xs wm2 om (ptr0 + 1)
        (rem - 24 - 18 - 30 - 24 - 18 - 42 - 24) hwm2_lt hwm2_s
        (by omega) (by omega) hdisj'
        (fun u hu => hxs_w u (by simp [hu])) (by omega)
    refine ⟨wm3, rem3, ?_, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega, fun i => ?_, fun a ha hne_s ha_out => ?_⟩
    · simp only [hWriteStaticList, evalMemStmt, hev1, hev2, hev3,
        show rem - 24 - 18 - 30 ≤ rem by omega,
        show rem - 24 - 18 - 30 - 24 - 18 - 42 - 24 ≤ rem by omega, ↓reduceDIte]
    · rcases i with ⟨_ | k, hk⟩
      · have hfr := hfr3 ptr0 hp32 hne_ptr (Or.inl (by omega))
        simpa using hfr.trans hwm2_p
      · have hmem := hidx3 ⟨k, by simp only [List.length_cons] at hk; omega⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hmem
    · simp only [List.length_cons] at ha_out
      have h3 := hfr3 a ha hne_s (by
        rcases ha_out with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have hne_p0 : a ≠ ptr0 := by rcases ha_out with h | h <;> omega
      exact h3.trans (hfr2 a ha hne_s hne_p0)

/-! #### Named Scalar Variables (`[32..99]` and `[150..199]`) and `combLib` Flat Table -/

def dvN : ℕ := 32
def dvNumGates : ℕ := 33
def dvOutWire : ℕ := 34
def dvEBeta : ℕ := 35
def dvT : ℕ := 36
def dvEu : ℕ := 37
def dvA : ℕ := 38
def dvL : ℕ := 39
def dvK : ℕ := 40
def dvNChoice : ℕ := 41
def dvB0 : ℕ := 42
def dvR : ℕ := 43
def dvU : ℕ := 44
def dvU16 : ℕ := 45
def dvTblDc0 : ℕ := 46
def dvCircDc0 : ℕ := 47
def dvDlen : ℕ := 48
def dvHeap : ℕ := 49
def dvColNZ : ℕ := 50
def dvCombLib : ℕ := 51
def dvSixTbl : ℕ := 52
def dvDTbl : ℕ := 53
def dvCurNX : ℕ := 54
def dvCurD : ℕ := 55
def dvCurL : ℕ := 56
def dvCurNumPos : ℕ := 57
def dvCurGraph : ℕ := 58
def dvCurWidths : ℕ := 59
def dvCurOpsPtr : ℕ := 60
def dvCurOpsLen : ℕ := 61
def dvCurTotWires : ℕ := 62
def dvNextNX : ℕ := 63
def dvNextD : ℕ := 64
def dvNextL : ℕ := 65
def dvNextNumPos : ℕ := 66
def dvNextGraph : ℕ := 67
def dvNextWidths : ℕ := 68
def dvNextOpsPtr : ℕ := 69
def dvNextOpsLen : ℕ := 70
def dvNextTotWires : ℕ := 71
def dvStep : ℕ := 72
def dvStepBnd : ℕ := 73
def dvBlk : ℕ := 74
def dvSub : ℕ := 75
def dvM : ℕ := 76
def dvBPtr : ℕ := 77
def dvI : ℕ := 78
def dvIBnd : ℕ := 79
def dvJ : ℕ := 80
def dvJBnd : ℕ := 81
def dvQ : ℕ := 82
def dvQBnd : ℕ := 83
def dvE : ℕ := 84
def dvEBnd : ℕ := 85
def dvV : ℕ := 86
def dvVBnd : ℕ := 87
def dvTmp1 : ℕ := 88
def dvTmp2 : ℕ := 89
def dvTmp3 : ℕ := 90
def dvTmp4 : ℕ := 91
def dvTmp5 : ℕ := 92
def dvTmp6 : ℕ := 93
def dvTmp7 : ℕ := 94
def dvTmp8 : ℕ := 95
def dvAcc1 : ℕ := 96
def dvAcc2 : ℕ := 97
def dvScore0 : ℕ := 98
def dvScore1 : ℕ := 99

def dvTblPtr : ℕ := 150
def dvS1Depth : ℕ := 151
def dvS1Wc : ℕ := 152
def dvS1GI : ℕ := 153
def dvS1ValS : ℕ := 154
def dvS1NIn : ℕ := 155
def dvS1NHid : ℕ := 156
def dvS1OpsPtr : ℕ := 157
def dvS1OpsLen : ℕ := 158
def dvS1Vert : ℕ := 159
def dvS1APtr : ℕ := 160
def dvS1SPtr : ℕ := 161
def dvWireUsesPtr : ℕ := 162
def dvWireUsesCntPtr : ℕ := 163
def dvW : ℕ := 164
def dvChoiceBase : ℕ := 200

/-- Packed flat word list for a library `lib : List TermCircuit` placed at heap address `lib0`:
`[nG 0, gs0 0, nG 1, gs0 1, ..., gates of ckt 0, gates of ckt 1, ...]`. -/
noncomputable def flatLibGS0 (lib : List TermCircuit) (lib0 : ℕ) : Fin lib.length → ℕ
  | i =>
    lib0 + 2 * lib.length +
      ((List.finRange i.val).map fun j =>
        6 * (lib[j.val]'(lt_trans j.isLt i.isLt)).gates.length).sum

noncomputable def flatLibHeaderWords (lib : List TermCircuit) (lib0 : ℕ) : List ℕ :=
  (List.finRange lib.length).flatMap fun i => [lib[i.val].gates.length, flatLibGS0 lib lib0 i]

noncomputable def flatLibCktGateWords (p : SymbolicTermProg) (i : Fin p.lib.length) : List ℕ :=
  (List.finRange (symLibNG p i)).flatMap fun j =>
    let g := symLibGates p i j
    [g.1, g.2.1,
      if g.2.2.1 then 1 else 0,
      if g.2.2.2.1 then 1 else 0,
      if g.2.2.2.2.1 then 1 else 0,
      if g.2.2.2.2.2 then 1 else 0]

noncomputable def flatLibAllGateWords (lib : List TermCircuit) : List ℕ :=
  let p : SymbolicTermProg := ⟨0, 0, lib, [], []⟩
  (List.finRange p.lib.length).flatMap fun i => flatLibCktGateWords p i

noncomputable def flatLibWords (lib : List TermCircuit) (lib0 : ℕ) : List ℕ :=
  flatLibHeaderWords lib lib0 ++ flatLibAllGateWords lib

lemma flatLibHeaderWords_length (lib : List TermCircuit) (lib0 : ℕ) :
    (flatLibHeaderWords lib lib0).length = 2 * lib.length := by
  unfold flatLibHeaderWords
  induction lib using List.rec with
  | nil => simp
  | cons _ _ _ =>
    simp [List.length_flatMap, List.length_finRange]; ring

lemma flatLibCktGateWords_length (p : SymbolicTermProg) (i : Fin p.lib.length) :
    (flatLibCktGateWords p i).length = 6 * symLibNG p i := by
  unfold flatLibCktGateWords
  simp [List.length_flatMap, List.length_finRange]; ring

lemma flatLibAllGateWords_length (lib : List TermCircuit) :
    (flatLibAllGateWords lib).length = (lib.map fun c => 6 * c.gates.length).sum := by
  unfold flatLibAllGateWords
  rw [List.length_flatMap]
  simp only [flatLibCktGateWords_length, symLibNG]
  have hmap : List.map (fun i : Fin lib.length => 6 * lib[i.val].gates.length)
      (List.finRange lib.length) = lib.map (fun c => 6 * c.gates.length) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp at hk1 hk2
      simp
  rw [← hmap]
  rfl

lemma flatLibWords_length (lib : List TermCircuit) (lib0 : ℕ) :
    (flatLibWords lib lib0).length =
      2 * lib.length + (lib.map fun c => 6 * c.gates.length).sum := by
  rw [flatLibWords, List.length_append, flatLibHeaderWords_length, flatLibAllGateWords_length]

lemma flatLibWords_header (lib : List TermCircuit) (lib0 : ℕ) (i : Fin lib.length) :
    (flatLibWords lib lib0)[2 * i.val]'(by
      rw [flatLibWords_length]; omega) = lib[i.val].gates.length ∧
    (flatLibWords lib lib0)[2 * i.val + 1]'(by
      rw [flatLibWords_length]; omega) = flatLibGS0 lib lib0 i := by
  have hlen : (flatLibHeaderWords lib lib0).length = 2 * lib.length :=
    flatLibHeaderWords_length lib lib0
  have h0 : 2 * i.val < (flatLibHeaderWords lib lib0).length := by omega
  have h1 : 2 * i.val + 1 < (flatLibHeaderWords lib lib0).length := by omega
  have hw0 : (flatLibWords lib lib0)[2 * i.val]'(by rw [flatLibWords_length]; omega) =
      (flatLibHeaderWords lib lib0)[2 * i.val]'h0 := by
    dsimp only [flatLibWords]; exact List.getElem_append_left h0
  have hw1 : (flatLibWords lib lib0)[2 * i.val + 1]'(by rw [flatLibWords_length]; omega) =
      (flatLibHeaderWords lib lib0)[2 * i.val + 1]'h1 := by
    dsimp only [flatLibWords]; exact List.getElem_append_left h1
  rw [hw0, hw1]
  unfold flatLibHeaderWords
  have hpair : ∀ (n : ℕ) (f : Fin n → ℕ × ℕ) (k : Fin n),
      let xs := (List.finRange n).flatMap fun j => [(f j).1, (f j).2]
      xs.length = 2 * n ∧
      xs[2 * k.val]'(by simp [xs]; omega) = (f k).1 ∧
      xs[2 * k.val + 1]'(by simp [xs]; omega) = (f k).2 := by
    intro n f k
    have hl : ((List.finRange n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
      simp [List.length_flatMap, List.length_finRange, mul_comm]
    refine ⟨hl, ?_, ?_⟩
    · have hk' : k.val < n := k.isLt
      have hsplit : List.finRange n =
          ((List.finRange k.val).map (Fin.castLE hk'.le)) ++ [k] ++
            ((List.finRange (n - (k.val + 1))).map fun r => ⟨k.val + 1 + r.val, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro t ht1 ht2
          simp only [List.length_finRange] at ht1
          simp only [List.getElem_finRange, List.append_assoc]
          by_cases htk : t < k.val
          · rw [List.getElem_append_left
              (by simp only [List.length_map, List.length_finRange]; exact htk)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange]
            by_cases hteq : t = k.val
            · subst hteq
              simp
            · have hpos : 0 < t - k.val := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, List.getElem_map, List.getElem_finRange,
                Fin.cast_mk]
              ext; dsimp only; omega
      have hfm := congrArg (List.flatMap fun j => [(f j).1, (f j).2]) hsplit
      rw [List.flatMap_append, List.flatMap_append] at hfm
      have hleft_len : (((List.finRange k.val).map (Fin.castLE hk'.le)).flatMap
          fun j => [(f j).1, (f j).2]).length = 2 * k.val := by
        simp [List.length_flatMap, Function.comp_def, mul_comm]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfm
      have hidx := congrArg (·[2 * k.val]?) hfm
      rw [List.getElem?_eq_getElem (by rw [hl]; omega),
        List.getElem?_append_left (by rw [List.length_append, hleft_len]; simp),
        List.getElem?_append_right hleft_len.le] at hidx
      rw [hleft_len, Nat.sub_self] at hidx
      simpa using Option.some.inj hidx
    · have hk' : k.val < n := k.isLt
      have hsplit : List.finRange n =
          ((List.finRange k.val).map (Fin.castLE hk'.le)) ++ [k] ++
            ((List.finRange (n - (k.val + 1))).map fun r => ⟨k.val + 1 + r.val, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro t ht1 ht2
          simp only [List.length_finRange] at ht1
          simp only [List.getElem_finRange, List.append_assoc]
          by_cases htk : t < k.val
          · rw [List.getElem_append_left
              (by simp only [List.length_map, List.length_finRange]; exact htk)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange]
            by_cases hteq : t = k.val
            · subst hteq
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, List.getElem_map, List.getElem_finRange,
                Fin.cast_mk]
              ext; dsimp only; omega
      have hfm := congrArg (List.flatMap fun j => [(f j).1, (f j).2]) hsplit
      rw [List.flatMap_append, List.flatMap_append] at hfm
      have hleft_len : (((List.finRange k.val).map (Fin.castLE hk'.le)).flatMap
          fun j => [(f j).1, (f j).2]).length = 2 * k.val := by
        simp [List.length_flatMap, Function.comp_def, mul_comm]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfm
      have hidx := congrArg (·[2 * k.val + 1]?) hfm
      rw [List.getElem?_eq_getElem (by rw [hl]; omega),
        List.getElem?_append_left (by rw [List.length_append, hleft_len]; simp),
        List.getElem?_append_right (by omega)] at hidx
      rw [hleft_len, show 2 * k.val + 1 - 2 * k.val = 1 by omega] at hidx
      simpa using Option.some.inj hidx
  have hp := hpair lib.length (fun j => (lib[j.val].gates.length, flatLibGS0 lib lib0 j)) i
  exact ⟨hp.2.1, hp.2.2⟩

lemma list_flatMap_split_prefix {β : Type*} (n : ℕ) (f : Fin n → List β) (k : Fin n) :
    (List.finRange n).flatMap f =
      ((List.finRange k.val).flatMap fun j => f ⟨j.val, lt_trans j.isLt k.isLt⟩) ++
        f k ++
      ((List.finRange (n - (k.val + 1))).flatMap fun r =>
        f ⟨k.val + 1 + r.val, by omega⟩) := by
  have hk' : k.val < n := k.isLt
  have hsplit : List.finRange n =
      ((List.finRange k.val).map (Fin.castLE hk'.le)) ++ [k] ++
        ((List.finRange (n - (k.val + 1))).map fun r => ⟨k.val + 1 + r.val, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro t ht1 ht2
      simp only [List.length_finRange] at ht1
      simp only [List.getElem_finRange, List.append_assoc]
      by_cases htk : t < k.val
      · rw [List.getElem_append_left
          (by simp only [List.length_map, List.length_finRange]; exact htk)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange]
        by_cases hteq : t = k.val
        · subst hteq; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton, List.getElem_map, List.getElem_finRange,
            Fin.cast_mk]
          ext; dsimp only; omega
  have h := congrArg (List.flatMap f) hsplit
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_map, List.flatMap_map] at h
  exact h

lemma flatLibWords_gate (p : SymbolicTermProg) (lib0 : ℕ)
    (i : Fin p.lib.length) (j : Fin (symLibNG p i)) :
    let gs0 := flatLibGS0 p.lib lib0 i
    let g := symLibGates p i j
    let base := gs0 - lib0 + 6 * j.val
    ∃ (h0 : base < (flatLibWords p.lib lib0).length)
      (h1 : base + 1 < (flatLibWords p.lib lib0).length)
      (h2 : base + 2 < (flatLibWords p.lib lib0).length)
      (h3 : base + 3 < (flatLibWords p.lib lib0).length)
      (h4 : base + 4 < (flatLibWords p.lib lib0).length)
      (h5 : base + 5 < (flatLibWords p.lib lib0).length),
      (flatLibWords p.lib lib0)[base]'h0 = g.1 ∧
      (flatLibWords p.lib lib0)[base + 1]'h1 = g.2.1 ∧
      (flatLibWords p.lib lib0)[base + 2]'h2 = (if g.2.2.1 then 1 else 0) ∧
      (flatLibWords p.lib lib0)[base + 3]'h3 = (if g.2.2.2.1 then 1 else 0) ∧
      (flatLibWords p.lib lib0)[base + 4]'h4 = (if g.2.2.2.2.1 then 1 else 0) ∧
      (flatLibWords p.lib lib0)[base + 5]'h5 = (if g.2.2.2.2.2 then 1 else 0) := by
  intro gs0 g base
  let pref := ((List.finRange i.val).map fun r =>
    6 * (p.lib[r.val]'(lt_trans r.isLt i.isLt)).gates.length).sum
  have hgs0 : gs0 = lib0 + 2 * p.lib.length + pref := rfl
  have hpref_len :
      ((List.finRange i.val).flatMap fun r =>
        flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ ⟨r.val, lt_trans r.isLt i.isLt⟩).length =
      pref := by
    rw [List.length_flatMap]
    simp [pref, flatLibCktGateWords_length, symLibNG]
  have hj_len :
      ((List.finRange j.val).flatMap fun r =>
        let g' := symLibGates ⟨0, 0, p.lib, [], []⟩ i ⟨r.val, lt_trans r.isLt j.isLt⟩
        [g'.1, g'.2.1,
          if g'.2.2.1 then 1 else 0,
          if g'.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.2 then 1 else 0]).length = 6 * j.val := by
    rw [List.length_flatMap]
    simp [List.length_finRange, mul_comm]
  have hc1 : (flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ i).length = 6 * symLibNG p i := by
    rw [flatLibCktGateWords_length]; rfl
  have hsum_ge : pref + 6 * (j.val + 1) ≤ (p.lib.map fun c => 6 * c.gates.length).sum := by
    have hs1 := list_flatMap_split_prefix p.lib.length
      (fun r => flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ r) i
    have hlen1 := congrArg List.length hs1
    change (flatLibAllGateWords p.lib).length = _ at hlen1
    rw [flatLibAllGateWords_length] at hlen1
    simp only [List.length_append] at hlen1
    rw [hpref_len, hc1] at hlen1
    have hji : j.val + 1 ≤ symLibNG p i := j.isLt
    omega
  have hb0 : 2 * p.lib.length + pref + 6 * j.val + 5 < (flatLibWords p.lib lib0).length := by
    rw [flatLibWords_length]; omega
  have hbase_eq : base = 2 * p.lib.length + pref + 6 * j.val := by
    dsimp only [base, gs0]; omega
  refine ⟨by rw [hbase_eq]; omega, by rw [hbase_eq]; omega, by rw [hbase_eq]; omega,
    by rw [hbase_eq]; omega, by rw [hbase_eq]; omega, by rw [hbase_eq]; omega, ?_⟩
  have hsplit_all : flatLibAllGateWords p.lib =
      ((List.finRange i.val).flatMap fun r =>
        flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ ⟨r.val, lt_trans r.isLt i.isLt⟩) ++
        flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ i ++
        ((List.finRange (p.lib.length - (i.val + 1))).flatMap fun r =>
          flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩
            ⟨i.val + 1 + r.val, show i.val + 1 + r.val < p.lib.length by omega⟩) :=
    list_flatMap_split_prefix p.lib.length _ i
  have hsplit_ckt : flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ i =
      ((List.finRange j.val).flatMap fun r =>
        let g' := symLibGates ⟨0, 0, p.lib, [], []⟩ i ⟨r.val, lt_trans r.isLt j.isLt⟩
        [g'.1, g'.2.1,
          if g'.2.2.1 then 1 else 0,
          if g'.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.2 then 1 else 0]) ++
      [g.1, g.2.1,
        if g.2.2.1 then 1 else 0,
        if g.2.2.2.1 then 1 else 0,
        if g.2.2.2.2.1 then 1 else 0,
        if g.2.2.2.2.2 then 1 else 0] ++
      ((List.finRange (symLibNG p i - (j.val + 1))).flatMap fun r =>
        let g' := symLibGates ⟨0, 0, p.lib, [], []⟩ i
          ⟨j.val + 1 + r.val, show j.val + 1 + r.val < symLibNG p i by omega⟩
        [g'.1, g'.2.1,
          if g'.2.2.1 then 1 else 0,
          if g'.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.2 then 1 else 0]) := by
    dsimp only [flatLibCktGateWords]
    exact list_flatMap_split_prefix (symLibNG p i) (fun r =>
        let g' := symLibGates ⟨0, 0, p.lib, [], []⟩ i r
        [g'.1, g'.2.1,
          if g'.2.2.1 then 1 else 0,
          if g'.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.1 then 1 else 0,
          if g'.2.2.2.2.2 then 1 else 0]) j
  have hget : ∀ d (hd : d < 6),
      (flatLibWords p.lib lib0)[base + d]'(by rw [hbase_eq]; omega) =
        [g.1, g.2.1,
          if g.2.2.1 then 1 else 0,
          if g.2.2.2.1 then 1 else 0,
          if g.2.2.2.2.1 then 1 else 0,
          if g.2.2.2.2.2 then 1 else 0][d]'hd := by
    intro d hd
    have hhdr : (flatLibHeaderWords p.lib lib0).length = 2 * p.lib.length :=
      flatLibHeaderWords_length p.lib lib0
    have hsub1 : (flatLibWords p.lib lib0)[base + d]? =
        (flatLibAllGateWords p.lib)[pref + 6 * j.val + d]? := by
      have hbw : flatLibWords p.lib lib0 =
          flatLibHeaderWords p.lib lib0 ++ flatLibAllGateWords p.lib := rfl
      rw [hbw, List.getElem?_append_right (by rw [hhdr, hbase_eq]; omega), hhdr, hbase_eq]
      congr 1; omega
    have hsub2 : (flatLibAllGateWords p.lib)[pref + 6 * j.val + d]? =
        (flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ i)[6 * j.val + d]? := by
      rw [hsplit_all, List.getElem?_append_left (by
          rw [List.length_append, hpref_len, hc1]
          have hji : j.val + 1 ≤ symLibNG p i := j.isLt
          omega),
        List.getElem?_append_right (by rw [hpref_len]; omega), hpref_len]
      congr 1; omega
    have hsub3 : (flatLibCktGateWords ⟨0, 0, p.lib, [], []⟩ i)[6 * j.val + d]? =
        ([g.1, g.2.1, if g.2.2.1 then 1 else 0, if g.2.2.2.1 then 1 else 0,
          if g.2.2.2.2.1 then 1 else 0, if g.2.2.2.2.2 then 1 else 0])[d]? := by
      rw [hsplit_ckt, List.getElem?_append_left (by rw [List.length_append, hj_len]; simp; omega),
        List.getElem?_append_right (by rw [hj_len]; omega), hj_len]
      congr 1; omega
    have hall := hsub1.trans (hsub2.trans hsub3)
    rw [List.getElem?_eq_getElem (by rw [hbase_eq]; omega), List.getElem?_eq_getElem hd] at hall
    exact Option.some.inj hall
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
    hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)⟩

lemma flatLibWords_mem_lt (lib : List TermCircuit) (lib0 : ℕ)
    {C_w : ℕ} (hCw : 1 ≤ C_w) (hlibW : ∀ c ∈ lib, c.numIn + c.gates.length ≤ C_w)
    (hwf : ∀ c ∈ lib, c.WellFormed ∧ c.numHid = 0) :
    ∀ v ∈ flatLibWords lib lib0,
      v < max 2 (lib0 + (flatLibWords lib lib0).length + C_w) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · simp only [flatLibHeaderWords, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨i, rfl | rfl⟩ := hv
    · have hc := hlibW lib[i.val] (List.getElem_mem i.isLt)
      have hi : 0 < lib.length := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      rw [flatLibWords_length]
      omega
    · have h1 : ((List.finRange i.val).map fun j =>
          6 * (lib[j.val]'(lt_trans j.isLt i.isLt)).gates.length).sum =
          ((List.finRange i.val).flatMap fun r =>
            flatLibCktGateWords ⟨0, 0, lib, [], []⟩ ⟨r.val, lt_trans r.isLt i.isLt⟩).length := by
        rw [List.length_flatMap]
        simp [flatLibCktGateWords_length, symLibNG]
      have hs1 := list_flatMap_split_prefix lib.length
        (fun r => flatLibCktGateWords ⟨0, 0, lib, [], []⟩ r) i
      have hlen1 := congrArg List.length hs1
      change (flatLibAllGateWords lib).length = _ at hlen1
      rw [flatLibAllGateWords_length] at hlen1
      simp only [List.length_append] at hlen1
      dsimp only [flatLibGS0]
      rw [h1]
      rw [flatLibWords_length]
      omega
  · simp only [flatLibAllGateWords, flatLibCktGateWords, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨i, j, hv⟩ := hv
    have hcwf := hwf lib[i.val] (List.getElem_mem i.isLt)
    have hgate := hcwf.1.2 j j.isLt
    have hcw := hlibW lib[i.val] (List.getElem_mem i.isLt)
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (symLibGates ⟨0, 0, lib, [], []⟩ i j).1 <
          lib[i.val].numIn + lib[i.val].numHid + j.val := hgate.1
      rw [hcwf.2] at h1
      have hj : j.val < lib[i.val].gates.length := j.isLt
      omega
    · have h2 : (symLibGates ⟨0, 0, lib, [], []⟩ i j).2.1 <
          lib[i.val].numIn + lib[i.val].numHid + j.val := hgate.2
      rw [hcwf.2] at h2
      have hj : j.val < lib[i.val].gates.length := j.isLt
      omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

/-! #### Unified Static Table and Runtime Kernels for `ExplicitS1Realization` -/

def s1HdrSize : ℕ := 56

-- Header slot offsets inside `S1StaticTbl`:
def s1OffNI : ℕ := 0
def s1OffNE : ℕ := 1
def s1OffNV : ℕ := 2
def s1OffJ0 : ℕ := 3
def s1OffMnat : ℕ := 4
def s1OffSm : ℕ := 5
def s1OffSM : ℕ := 6
def s1OffDm : ℕ := 7
def s1OffIb : ℕ := 8
def s1OffBj : ℕ := 9
def s1OffBs : ℕ := 10
def s1OffBS : ℕ := 11
def s1OffKb : ℕ := 12
def s1OffCS : ℕ := 13
def s1OffRecSize : ℕ := 14
def s1OffC0 : ℕ := 15
def s1OffHScale : ℕ := 16
def s1OffQScale : ℕ := 17
def s1OffPickWP : ℕ := 18
def s1OffPickWL : ℕ := 19
def s1OffSumB : ℕ := 20
def s1OffTagSel : ℕ := 21
def s1OffTagPay : ℕ := 22
def s1OffTagCnt : ℕ := 23
def s1OffTagRec : ℕ := 24
def s1OffGICnt : ℕ := 25
def s1OffCd : ℕ := 26
def s1OffLibOff : ℕ := 27
def s1OffArity : ℕ := 28
def s1OffCsym : ℕ := 29
def s1OffRecInStart : ℕ := 30
def s1OffBasePtr : ℕ := 31
def s1OffPInvPtr : ℕ := 32
def s1OffQMulPtr : ℕ := 33
def s1OffPickAPtr : ℕ := 34
def s1OffPickBPtr : ℕ := 35
def s1OffDVecPtr : ℕ := 36
def s1OffRecTagPtr : ℕ := 37
def s1OffRecAddrPtr : ℕ := 38
def s1OffSupIncPtr : ℕ := 39
def s1OffDemIncPtr : ℕ := 40
def s1OffRefEndPtr : ℕ := 41
def s1OffPayFinPtr : ℕ := 42
def s1OffPayGrdPtr : ℕ := 43
def s1OffPadOrdPtr : ℕ := 44
def s1OffVertHdrPtr : ℕ := 45
def s1OffOJ : ℕ := 46
def s1OffPayFinLen : ℕ := 47
def s1OffPayGrdLen : ℕ := 48
def s1OffPadOrdLen : ℕ := 49
def s1OffPickOutPtr : ℕ := 50
def s1OffJ0M : ℕ := 51
def s1OffMaxS : ℕ := 52
def s1OffMaxSS : ℕ := 53
def s1OffPwbC : ℕ := 54
def s1OffTotLen : ℕ := 55

/-- Precomputed 3-tuple `(kind, idx, rem)` describing `S1Inst.recAddr k`:
`kind = 0`: `cnt` (`idx = pickOut`, `rem = 0`),
`kind = 1`: `rec` (`idx = k - oJ`, `rem = 0`),
`kind = 2`: `sel` (`idx = (k - oSel) / 2`, `rem = (k - oSel) % 2`),
`kind = 3`: `pay0` (`idx = e`, `rem = r`),
`kind = 4`: `pay1` (`idx = e`, `rem = r`),
`kind = 5`: `pad0` (`idx = i`, `rem = mod`),
`kind = 6`: `pad1` (`idx = i`, `rem = mod`). -/
noncomputable def s1RecAddrSpec {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) (k : ℕ) : ℕ × ℕ × ℕ :=
  let nE := Fintype.card N.E
  let nI := Fintype.card N.I
  let W := P.W
  if h1 : k < W.oJ nE then
    let c := pickConstsOf T W.ib
    have hdiv : k / W.kb < nE :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have hmod : k % W.kb < pickKB c := by
      rw [← P.hkb]; exact Nat.mod_lt _ (P.hkb ▸ pickKB_pos _)
    (0, (pickOut c ⟨k / W.kb, hdiv⟩ ⟨k % W.kb, hmod⟩ : ℕ), 0)
  else if h2 : k < W.oSel nE then
    (1, k - W.oJ nE, 0)
  else if h3 : k < W.oPS nE then
    let k' := k - W.oSel nE
    (2, k' / 2, k' % 2)
  else if h4 : k < W.oPD nE then
    let k' := k - W.oPS nE
    (3, k' / (2 * W.Sm), k' % (2 * W.Sm))
  else if h5 : k < W.oDS nE then
    let k' := k - W.oPD nE
    (4, k' / (2 * W.Sm), k' % (2 * W.Sm))
  else if h6 : k < W.oDD nE nI then
    let k' := k - W.oDS nE
    (5, k' / W.dm, k' % W.dm)
  else
    let k' := k - W.oDD nE nI
    (6, k' / W.dm, k' % W.dm)

/-- Header (`56` words) of static constants & table pointers for `ExplicitS1Realization`. -/
noncomputable def s1StaticHdr {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) : List ℕ :=
  let T := E.T; let P := E.P; let W := P.W
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let eE := eIdx N; let cc := pickConstsOf T W.ib; let gIs := gIList N T.KI
  let arity := W.arity nE nI
  let recSize := W.bj + W.bs + nE * W.bS + nE * W.ib
  let sumB := ∑ e' : Fin nE, T.B_numE (eE.symm e')
  let pwbC := max (2 ^ pickWP cc) (2 ^ pickWL cc * (sumB + 1))
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let pInvPtr := basePtr + s1HdrSize
  let qMulPtr := pInvPtr + nI
  let pickAPtr := qMulPtr + nE
  let pickBPtr := pickAPtr + nE
  let dVecPtr := pickBPtr + nE
  let recTagPtr := dVecPtr + gIs.length * nI
  let recAddrPtr := recTagPtr + nV * gIs.length
  let supIncPtr := recAddrPtr + 3 * arity
  let demIncPtr := supIncPtr + 2 * (nV * nE)
  let refEndPtr := demIncPtr + 2 * (nV * nI)
  let payFinPtr := refEndPtr + 2 * nV
  let payGrdPtr := payFinPtr + payFinOrd.length
  let padOrdPtr := payGrdPtr + 2 * payGrdOrd.length
  let vertHdrPtr := padOrdPtr + 2 * padOrd.length
  let vertBodyPtr := vertHdrPtr + 10 * nV
  let eV := Fintype.equivFin N.V
  let vIncLen : Fin nV → ℕ := fun v =>
    let vv := eV.symm v
    (incDemSrc N vv).length + (incDemDst N vv).length + (incSupSrc N vv).length +
      (incSupDst N vv).length +
      2 * (payGrdOrd.filter fun ep =>
        if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).length
  let totLen := (vertBodyPtr - basePtr) + ((List.finRange nV).map vIncLen).sum
  [nI, nE, nV, T.j₀, T.M_nat, W.sm, W.Sm, W.dm,
   W.ib, W.bj, W.bs, W.bS, W.kb, pickCS cc, recSize, E.C0_nat,
   S.hScale, S.qScale, pickWP cc, pickWL cc, sumB,
   libOff + S1Inst.tagSel, libOff + S1Inst.tagPay P, libOff + S1Inst.tagCnt P,
   libOff + S1Inst.tagRec P, gIs.length, E.C_d, libOff, arity, E.Csym,
   recSize + W.bj + W.bs + nE * W.bS, basePtr,
   pInvPtr, qMulPtr, pickAPtr, pickBPtr, dVecPtr, recTagPtr,
   recAddrPtr, supIncPtr, demIncPtr, refEndPtr, payFinPtr, payGrdPtr,
   padOrdPtr, vertHdrPtr, W.oJ nE, payFinOrd.length, payGrdOrd.length, padOrd.length,
   0, T.j₀ * T.M_nat, 0, 0, pwbC, totLen]

lemma s1StaticHdr_length {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) : (s1StaticHdr S E libOff basePtr).length = s1HdrSize := by
  dsimp only [s1StaticHdr, s1HdrSize]
  rfl

/-- Contiguous sub-arrays following the `56`-word `s1StaticHdr`. -/
noncomputable def s1StaticBody {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (basePtr : ℕ) : List ℕ :=
  let T := E.T; let P := E.P; let W := P.W
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let nV := Fintype.card N.V
  let eV := Fintype.equivFin N.V; let eE := eIdx N; let eI := iIdx N
  let cc := pickConstsOf T W.ib; let gIs := gIList N T.KI; let arity := W.arity nE nI
  let payFinOrd := (Finset.univ : Finset N.E).toList
  let payGrdOrd := (Finset.univ : Finset (N.E × Bool)).toList
  let padOrd := (Finset.univ : Finset (N.I × Bool)).toList
  let pInvL := (List.finRange nI).map fun i => S.pInv (eI.symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul (eE.symm e)
  let pickAL := (List.finRange nE).map fun e => cc.A e
  let pickBL := (List.finRange nE).map fun e => cc.B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i => T.d_vec gI (eI.symm i)
  let recTagL := (List.finRange nV).flatMap fun v =>
    gIs.map fun gI => (S1Inst.recKeys T).idxOf (eV.symm v, gI)
  let recAddrL := (List.finRange arity).flatMap fun k =>
    let r := s1RecAddrSpec P k.val; [r.1, r.2.1, r.2.2]
  let supIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nE).flatMap fun e =>
      [if N.supSrc (eE.symm e) = eV.symm v then 1 else 0,
       if N.supDst (eE.symm e) = eV.symm v then 1 else 0]
  let demIncL := (List.finRange nV).flatMap fun v =>
    (List.finRange nI).flatMap fun i =>
      [if N.demSrc (eI.symm i) = eV.symm v then 1 else 0,
       if N.demDst (eI.symm i) = eV.symm v then 1 else 0]
  let refEndL := (List.finRange nV).flatMap fun v =>
    let ep := S1Inst.refEnd N (eV.symm v); [(eE ep.1 : ℕ), ep.2.toNat]
  let payFinL := payFinOrd.map fun e => (eE e : ℕ)
  let payGrdL := payGrdOrd.flatMap fun ep => [(eE ep.1 : ℕ), ep.2.toNat]
  let padOrdL := padOrd.flatMap fun ip => [(eI ip.1 : ℕ), ip.2.toNat]
  let vIncLists : Fin nV → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ := fun v =>
    let vv := eV.symm v
    let dSrc := (incDemSrc N vv).map fun i => (eI i : ℕ)
    let dDst := (incDemDst N vv).map fun i => (eI i : ℕ)
    let sSrc := (incSupSrc N vv).map fun e => (eE e : ℕ)
    let sDst := (incSupDst N vv).map fun e => (eE e : ℕ)
    let agr := (payGrdOrd.filter fun ep =>
      if ep.2 then N.supDst ep.1 = vv else N.supSrc ep.1 = vv).flatMap fun ep =>
      [(eE ep.1 : ℕ), ep.2.toNat]
    (dSrc, dDst, sSrc, sDst, agr)
  let vertHdrPtr := basePtr + s1HdrSize + nI + nE + nE + nE + gIs.length * nI +
    nV * gIs.length + 3 * arity + 2 * (nV * nE) + 2 * (nV * nI) + 2 * nV +
    payFinOrd.length + 2 * payGrdOrd.length + 2 * padOrd.length
  let vertBodyPtr := vertHdrPtr + 10 * nV
  let vertBodyOff : Fin nV → ℕ := fun v =>
    vertBodyPtr + ((List.finRange v.val).map fun j =>
      let t := vIncLists ⟨j.val, lt_trans j.isLt v.isLt⟩
      t.1.length + t.2.1.length + t.2.2.1.length + t.2.2.2.1.length + t.2.2.2.2.length).sum
  let vertHdrL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    let b := vertBodyOff v
    let p1 := b + t.1.length; let p2 := p1 + t.2.1.length
    let p3 := p2 + t.2.2.1.length; let p4 := p3 + t.2.2.2.1.length
    [b, t.1.length, p1, t.2.1.length, p2, t.2.2.1.length, p3, t.2.2.2.1.length,
     p4, t.2.2.2.2.length / 2]
  let vertBodyL := (List.finRange nV).flatMap fun v =>
    let t := vIncLists v
    t.1 ++ t.2.1 ++ t.2.2.1 ++ t.2.2.2.1 ++ t.2.2.2.2
  pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ recTagL ++ recAddrL ++
    supIncL ++ demIncL ++ refEndL ++ payFinL ++ payGrdL ++ padOrdL ++ vertHdrL ++ vertBodyL

/-- Flat word encoding of all static constants & tables of an `ExplicitS1Realization` starting at
heap address `basePtr`. -/
noncomputable def s1StaticWords {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) : List ℕ :=
  s1StaticHdr S E libOff basePtr ++ s1StaticBody S E basePtr

/-- Abstract `Mem` invariant tying heap memory at `basePtr` to `S`, `E`, `libOff`. -/
structure S1MemOK {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) (wm : ℕ → ℕ) : Prop where
  hdr_nI : wm (basePtr + s1OffNI) = Fintype.card N.I
  hdr_nE : wm (basePtr + s1OffNE) = Fintype.card N.E
  hdr_nV : wm (basePtr + s1OffNV) = Fintype.card N.V
  hdr_j0 : wm (basePtr + s1OffJ0) = E.T.j₀
  hdr_Mnat : wm (basePtr + s1OffMnat) = E.T.M_nat
  hdr_j0M : wm (basePtr + s1OffJ0M) = E.T.j₀ * E.T.M_nat
  hdr_sm : wm (basePtr + s1OffSm) = E.P.W.sm
  hdr_SM : wm (basePtr + s1OffSM) = E.P.W.Sm
  hdr_dm : wm (basePtr + s1OffDm) = E.P.W.dm
  hdr_ib : wm (basePtr + s1OffIb) = E.P.W.ib
  hdr_bj : wm (basePtr + s1OffBj) = E.P.W.bj
  hdr_bs : wm (basePtr + s1OffBs) = E.P.W.bs
  hdr_bS : wm (basePtr + s1OffBS) = E.P.W.bS
  hdr_kb : wm (basePtr + s1OffKb) = E.P.W.kb
  hdr_CS : wm (basePtr + s1OffCS) = pickCS (pickConstsOf E.T E.P.W.ib)
  hdr_recSize : wm (basePtr + s1OffRecSize) =
    E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS + Fintype.card N.E * E.P.W.ib
  hdr_C0 : wm (basePtr + s1OffC0) = E.C0_nat
  hdr_hScale : wm (basePtr + s1OffHScale) = S.hScale
  hdr_qScale : wm (basePtr + s1OffQScale) = S.qScale
  hdr_pwbC : wm (basePtr + s1OffPwbC) =
    max (2 ^ pickWP (pickConstsOf E.T E.P.W.ib))
      (2 ^ pickWL (pickConstsOf E.T E.P.W.ib) *
        (∑ e' : Fin (Fintype.card N.E), E.T.B_numE ((eIdx N).symm e') + 1))
  hdr_tagSel : wm (basePtr + s1OffTagSel) = libOff + S1Inst.tagSel
  hdr_tagPay : wm (basePtr + s1OffTagPay) = libOff + S1Inst.tagPay E.P
  hdr_tagCnt : wm (basePtr + s1OffTagCnt) = libOff + S1Inst.tagCnt E.P
  hdr_tagRec : wm (basePtr + s1OffTagRec) = libOff + S1Inst.tagRec E.P
  hdr_gICnt : wm (basePtr + s1OffGICnt) = (gIList N E.T.KI).length
  hdr_Cd : wm (basePtr + s1OffCd) = E.C_d
  hdr_libOff : wm (basePtr + s1OffLibOff) = libOff
  hdr_arity : wm (basePtr + s1OffArity) = E.P.W.arity (Fintype.card N.E) (Fintype.card N.I)
  hdr_oJ : wm (basePtr + s1OffOJ) = E.P.W.oJ (Fintype.card N.E)
  hdr_recInStart : wm (basePtr + s1OffRecInStart) =
    (E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS + Fintype.card N.E * E.P.W.ib) +
      E.P.W.bj + E.P.W.bs + Fintype.card N.E * E.P.W.bS
  pInv_eq : ∀ i : Fin (Fintype.card N.I),
    wm (wm (basePtr + s1OffPInvPtr) + i.val) = S.pInv ((iIdx N).symm i)
  qMul_eq : ∀ e : Fin (Fintype.card N.E),
    wm (wm (basePtr + s1OffQMulPtr) + e.val) = S.qMul ((eIdx N).symm e)
  dVec_eq : ∀ (g : Fin (gIList N E.T.KI).length) (i : Fin (Fintype.card N.I)),
    wm (wm (basePtr + s1OffDVecPtr) + g.val * Fintype.card N.I + i.val) =
      E.T.d_vec ((gIList N E.T.KI)[g.val]'g.isLt) ((iIdx N).symm i)
  pInvPtr_ge : basePtr ≤ wm (basePtr + s1OffPInvPtr)
  qMulPtr_ge : basePtr ≤ wm (basePtr + s1OffQMulPtr)
  dVecPtr_ge : basePtr ≤ wm (basePtr + s1OffDVecPtr)
  pInvPtr_lt : wm (basePtr + s1OffPInvPtr) + Fintype.card N.I ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  qMulPtr_lt : wm (basePtr + s1OffQMulPtr) + Fintype.card N.E ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  dVecPtr_lt : wm (basePtr + s1OffDVecPtr) + (gIList N E.T.KI).length * Fintype.card N.I ≤
    basePtr + (s1StaticWords S E libOff basePtr).length
  mem_range_ge32 : ∀ (off : ℕ) (hoff : off < (s1StaticWords S E libOff basePtr).length),
    wm (basePtr + off) = (s1StaticWords S E libOff basePtr)[off]'hoff

private lemma s1StaticBody_prefix {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S) (basePtr : ℕ) :
    ∃ (pInvL qMulL pickAL pickBL dVecL rest : List ℕ),
      s1StaticBody S E basePtr =
        pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ rest ∧
      pInvL.length = Fintype.card N.I ∧
      qMulL.length = Fintype.card N.E ∧
      pickAL.length = Fintype.card N.E ∧
      pickBL.length = Fintype.card N.E ∧
      dVecL.length = (gIList N E.T.KI).length * Fintype.card N.I ∧
      (∀ i : Fin (Fintype.card N.I), pInvL[i.val]? = some (S.pInv ((iIdx N).symm i))) ∧
      (∀ e : Fin (Fintype.card N.E), qMulL[e.val]? = some (S.qMul ((eIdx N).symm e))) ∧
      (∀ (g : Fin (gIList N E.T.KI).length) (i : Fin (Fintype.card N.I)),
        dVecL[g.val * Fintype.card N.I + i.val]? =
          some (E.T.d_vec ((gIList N E.T.KI)[g.val]'g.isLt) ((iIdx N).symm i))) := by
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let gIs := gIList N E.T.KI
  let pInvL := (List.finRange nI).map fun i => S.pInv ((iIdx N).symm i)
  let qMulL := (List.finRange nE).map fun e => S.qMul ((eIdx N).symm e)
  let pickAL := (List.finRange nE).map fun e => (pickConstsOf E.T E.P.W.ib).A e
  let pickBL := (List.finRange nE).map fun e => (pickConstsOf E.T E.P.W.ib).B e
  let dVecL := gIs.flatMap fun gI => (List.finRange nI).map fun i =>
    E.T.d_vec gI ((iIdx N).symm i)
  have hpInvL : pInvL.length = nI := (List.length_map _).trans List.length_finRange
  have hqMulL : qMulL.length = nE := (List.length_map _).trans List.length_finRange
  have hpickAL : pickAL.length = nE := (List.length_map _).trans List.length_finRange
  have hpickBL : pickBL.length = nE := (List.length_map _).trans List.length_finRange
  have hdVecL : dVecL.length = gIs.length * nI := by
    simp [dVecL, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have ⟨rest, hrest⟩ : ∃ rest,
      s1StaticBody S E basePtr = pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ rest := by
    dsimp only [s1StaticBody, pInvL, qMulL, pickAL, pickBL, dVecL, nI, nE, gIs]
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  refine ⟨pInvL, qMulL, pickAL, pickBL, dVecL, rest, hrest,
    hpInvL, hqMulL, hpickAL, hpickBL, hdVecL, ?_, ?_, ?_⟩
  · intro i
    dsimp only [pInvL]
    rw [List.getElem?_eq_getElem
      (by simp only [List.length_map, List.length_finRange]; exact i.isLt),
      List.getElem_map, List.getElem_finRange]
    rfl
  · intro e
    dsimp only [qMulL]
    rw [List.getElem?_eq_getElem
      (by simp only [List.length_map, List.length_finRange]; exact e.isLt),
      List.getElem_map, List.getElem_finRange]
    rfl
  · intro g i
    have hd_split := list_flatMap_split_prefix gIs.length
      (fun j : Fin gIs.length => (List.finRange nI).map fun i' =>
        E.T.d_vec (gIs[j.val]'j.isLt) ((iIdx N).symm i')) g
    have hg_eq : gIs = (List.finRange gIs.length).map (fun j : Fin gIs.length => gIs[j.val]) := by
      refine List.ext_getElem (by simp) fun k _ _ => by simp
    have hdg : dVecL = (List.finRange gIs.length).flatMap (fun j : Fin gIs.length =>
        (List.finRange nI).map fun i' =>
          E.T.d_vec (gIs[j.val]'j.isLt) ((iIdx N).symm i')) := by
      dsimp only [dVecL]
      conv_lhs => rw [hg_eq, List.flatMap_map]
    rw [hdg, hd_split]
    have hpl : ∀ (f : Fin g.val → Fin nI → ℕ),
        ((List.finRange g.val).flatMap fun j => (List.finRange nI).map (f j)).length =
          g.val * Fintype.card N.I := fun _ => by
      rw [List.length_flatMap]; simp [List.length_finRange, nI]
    rw [List.getElem?_append_left (by
      rw [List.length_append, hpl, List.length_map, List.length_finRange]
      exact Nat.add_lt_add_left i.isLt _)]
    rw [List.getElem?_append_right (by rw [hpl]; exact Nat.le_add_right _ _)]
    rw [hpl, Nat.add_sub_cancel_left, List.getElem?_eq_getElem
      (by simp only [List.length_map, List.length_finRange]; exact i.isLt),
      List.getElem_map, List.getElem_finRange]
    rfl

lemma s1MemOK_of_eq_words {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (libOff basePtr : ℕ) (_h32 : 32 ≤ basePtr) (wm : ℕ → ℕ)
    (hmem : ∀ i : Fin (s1StaticWords S E libOff basePtr).length,
      wm (basePtr + i.val) = (s1StaticWords S E libOff basePtr)[i.val]) :
    S1MemOK S E libOff basePtr wm := by
  have hget : ∀ off (h : off < (s1StaticWords S E libOff basePtr).length),
      wm (basePtr + off) = (s1StaticWords S E libOff basePtr)[off]'h :=
    fun off h => hmem ⟨off, h⟩
  obtain ⟨pInvL, qMulL, pickAL, pickBL, dVecL, rest, hbody,
    hpInvL, hqMulL, hpickAL, hpickBL, hdVecL, hpInvG, hqMulG, hdVecG⟩ :=
    s1StaticBody_prefix S E basePtr
  have hwords_eq : s1StaticWords S E libOff basePtr =
      s1StaticHdr S E libOff basePtr ++ pInvL ++ qMulL ++ pickAL ++ pickBL ++ dVecL ++ rest := by
    rw [s1StaticWords, hbody]
    simp only [List.append_assoc]
  have hwords_len : (s1StaticWords S E libOff basePtr).length =
      s1HdrSize + pInvL.length + qMulL.length + pickAL.length + pickBL.length +
        dVecL.length + rest.length := by
    rw [hwords_eq]
    simp only [List.length_append, s1StaticHdr_length]
  have hhdr : ∀ k (hk : k < s1HdrSize),
      wm (basePtr + k) = (s1StaticHdr S E libOff basePtr)[k]'(by
        rw [s1StaticHdr_length]; exact hk) := by
    intro k hk
    have hl : k < (s1StaticWords S E libOff basePtr).length := by rw [hwords_len]; omega
    rw [hget k hl]
    dsimp only [s1StaticWords]
    exact List.getElem_append_left (by rw [s1StaticHdr_length]; exact hk)
  let nI := Fintype.card N.I; let nE := Fintype.card N.E; let gIs := gIList N E.T.KI
  have hpInvPtr : wm (basePtr + s1OffPInvPtr) = basePtr + s1HdrSize := by
    rw [hhdr s1OffPInvPtr (by decide)]; rfl
  have hqMulPtr : wm (basePtr + s1OffQMulPtr) = basePtr + s1HdrSize + nI := by
    rw [hhdr s1OffQMulPtr (by decide)]; rfl
  have hdVecPtr : wm (basePtr + s1OffDVecPtr) = basePtr + s1HdrSize + nI + nE + nE + nE := by
    rw [hhdr s1OffDVecPtr (by decide)]; rfl
  refine
    { hdr_nI := by rw [hhdr s1OffNI (by decide)]; rfl
      hdr_nE := by rw [hhdr s1OffNE (by decide)]; rfl
      hdr_nV := by rw [hhdr s1OffNV (by decide)]; rfl
      hdr_j0 := by rw [hhdr s1OffJ0 (by decide)]; rfl
      hdr_Mnat := by rw [hhdr s1OffMnat (by decide)]; rfl
      hdr_j0M := by rw [hhdr s1OffJ0M (by decide)]; rfl
      hdr_sm := by rw [hhdr s1OffSm (by decide)]; rfl
      hdr_SM := by rw [hhdr s1OffSM (by decide)]; rfl
      hdr_dm := by rw [hhdr s1OffDm (by decide)]; rfl
      hdr_ib := by rw [hhdr s1OffIb (by decide)]; rfl
      hdr_bj := by rw [hhdr s1OffBj (by decide)]; rfl
      hdr_bs := by rw [hhdr s1OffBs (by decide)]; rfl
      hdr_bS := by rw [hhdr s1OffBS (by decide)]; rfl
      hdr_kb := by rw [hhdr s1OffKb (by decide)]; rfl
      hdr_CS := by rw [hhdr s1OffCS (by decide)]; rfl
      hdr_recSize := by rw [hhdr s1OffRecSize (by decide)]; rfl
      hdr_C0 := by rw [hhdr s1OffC0 (by decide)]; rfl
      hdr_hScale := by rw [hhdr s1OffHScale (by decide)]; rfl
      hdr_qScale := by rw [hhdr s1OffQScale (by decide)]; rfl
      hdr_pwbC := by rw [hhdr s1OffPwbC (by decide)]; rfl
      hdr_tagSel := by rw [hhdr s1OffTagSel (by decide)]; rfl
      hdr_tagPay := by rw [hhdr s1OffTagPay (by decide)]; rfl
      hdr_tagCnt := by rw [hhdr s1OffTagCnt (by decide)]; rfl
      hdr_tagRec := by rw [hhdr s1OffTagRec (by decide)]; rfl
      hdr_gICnt := by rw [hhdr s1OffGICnt (by decide)]; rfl
      hdr_Cd := by rw [hhdr s1OffCd (by decide)]; rfl
      hdr_libOff := by rw [hhdr s1OffLibOff (by decide)]; rfl
      hdr_arity := by rw [hhdr s1OffArity (by decide)]; rfl
      hdr_oJ := by rw [hhdr s1OffOJ (by decide)]; rfl
      hdr_recInStart := by rw [hhdr s1OffRecInStart (by decide)]; rfl
      pInv_eq := fun i => ?_
      qMul_eq := fun e => ?_
      dVec_eq := fun g i => ?_
      pInvPtr_ge := by rw [hpInvPtr]; omega
      qMulPtr_ge := by rw [hqMulPtr]; omega
      dVecPtr_ge := by rw [hdVecPtr]; omega
      pInvPtr_lt := by
        rw [hpInvPtr, hwords_len, hpInvL]
        omega
      qMulPtr_lt := by
        rw [hqMulPtr, hwords_len, hpInvL, hqMulL]
        omega
      dVecPtr_lt := by
        rw [hdVecPtr, hwords_len, hpInvL, hqMulL, hpickAL, hpickBL, hdVecL]
        omega
      mem_range_ge32 := fun off h => hget off h }
  · rw [hpInvPtr, Nat.add_assoc]
    have hl : s1HdrSize + i.val < (s1StaticWords S E libOff basePtr).length := by
      rw [hwords_len, hpInvL]; omega
    rw [hget (s1HdrSize + i.val) hl]
    have hidx : (s1StaticWords S E libOff basePtr)[s1HdrSize + i.val]? =
        some (S.pInv ((iIdx N).symm i)) := by
      rw [hwords_eq, List.append_assoc _ _ rest, List.append_assoc _ _ (dVecL ++ rest),
        List.append_assoc _ _ (pickBL ++ _), List.append_assoc _ _ (pickAL ++ _),
        List.append_assoc _ _ (qMulL ++ _),
        List.getElem?_append_right (by rw [s1StaticHdr_length]; exact Nat.le_add_right _ _),
        s1StaticHdr_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hpInvL]; exact i.isLt)]
      exact hpInvG i
    have heq := (List.getElem?_eq_getElem hl).symm.trans hidx
    exact Option.some.inj heq
  · rw [hqMulPtr, show basePtr + s1HdrSize + nI + e.val =
        basePtr + (s1HdrSize + (nI + e.val)) by omega]
    have hl : s1HdrSize + (nI + e.val) < (s1StaticWords S E libOff basePtr).length := by
      rw [hwords_len, hpInvL, hqMulL]; omega
    rw [hget (s1HdrSize + (nI + e.val)) hl]
    have hidx : (s1StaticWords S E libOff basePtr)[s1HdrSize + (nI + e.val)]? =
        some (S.qMul ((eIdx N).symm e)) := by
      rw [hwords_eq, List.append_assoc _ _ rest, List.append_assoc _ _ (dVecL ++ rest),
        List.append_assoc _ _ (pickBL ++ _), List.append_assoc _ _ (pickAL ++ _),
        List.append_assoc _ _ (qMulL ++ _),
        List.getElem?_append_right (by rw [s1StaticHdr_length]; omega),
        s1StaticHdr_length, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by rw [hpInvL]; omega),
        hpInvL, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hqMulL]; exact e.isLt)]
      exact hqMulG e
    have heq := (List.getElem?_eq_getElem hl).symm.trans hidx
    exact Option.some.inj heq
  · rw [hdVecPtr, show basePtr + s1HdrSize + nI + nE + nE + nE + g.val * nI + i.val =
        basePtr + (s1HdrSize + (nI + nE + nE + nE + (g.val * nI + i.val))) by omega]
    have hgi : g.val * nI + i.val < gIs.length * nI := by
      have : (g.val + 1) * nI ≤ gIs.length * nI := Nat.mul_le_mul_right nI g.isLt
      rw [Nat.add_one_mul] at this; omega
    have hl : s1HdrSize + (nI + nE + nE + nE + (g.val * nI + i.val)) <
        (s1StaticWords S E libOff basePtr).length := by
      dsimp only [nI, gIs] at hgi
      rw [hwords_len, hpInvL, hqMulL, hpickAL, hpickBL, hdVecL]; dsimp only [nI, nE]; omega
    rw [hget _ hl]
    have hidx : (s1StaticWords S E libOff basePtr)[s1HdrSize +
          (nI + nE + nE + nE + (g.val * nI + i.val))]? =
        some (E.T.d_vec ((gIList N E.T.KI)[g.val]'g.isLt) ((iIdx N).symm i)) := by
      rw [hwords_eq, List.append_assoc _ _ rest,
        List.getElem?_append_right (by
          simp only [List.length_append, s1StaticHdr_length, hpInvL, hqMulL, hpickAL, hpickBL]
          omega),
        List.length_append, List.length_append, List.length_append, List.length_append,
        s1StaticHdr_length, hpInvL, hqMulL, hpickAL, hpickBL,
        show s1HdrSize + (nI + nE + nE + nE + (g.val * nI + i.val)) -
            (s1HdrSize + nI + nE + nE + nE) = g.val * nI + i.val by omega,
        List.getElem?_append_left (by rw [hdVecL]; exact hgi)]
      exact hdVecG g i
    have heq := (List.getElem?_eq_getElem hl).symm.trans hidx
    exact Option.some.inj heq

/-- Sub-routine 1 for `S1Inst`: checks `a` and `(s, S)` against `boxAdmitted`, computes `detKBlk`,
`depth`, and writes `dvS1Depth`, rejecting if invalid (`¬ mem_boxAdmitted_iff`). -/
def hS1CheckBoxAdmitted : MemStmt :=
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
  let pInvP := eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))
  let qMulP := eLoad (eAdd (eV dvTblPtr) (eC s1OffQMulPtr))
  let j0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffJ0))
  let j0ME := eLoad (eAdd (eV dvTblPtr) (eC s1OffJ0M))
  let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))
  let SME := eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))
  let cdE := eLoad (eAdd (eV dvTblPtr) (eC s1OffCd))
  let c0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffC0))
  let hScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffHScale))
  let qScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffQScale))
  mSeqList
    [ hAssign dvAcc1 (eC 0),
      hAssign dvTmp3 (eC 0),
      hForRange dvI dvIBnd (eC 0) nI_E
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
            hIfZero (eUlt (eV dvTmp3) (eV dvTmp1)) .nop (hAssign dvTmp3 (eV dvTmp1)),
            hAssign dvTmp2 (eLoad (eAdd pInvP (eV dvI))),
            hAssign dvAcc1
              (eAdd (eV dvAcc1) (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1)))) ]),
      hAssign dvTmp1 (eC 0),
      hAssign dvTmp2 (eMul cdE (eAdd (eV dvTmp3) (eC 1))),
      hForRange dvI dvIBnd (eC 0) (eV dvW)
        (hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop
          (mSeqList
            [ hAssign dvTmp4 (eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)),
              hAssign dvTmp5 (eMul (eV dvTmp4) j0ME),
              hAssign dvTmp5 (eMul (eV dvTmp5) (eV dvTmp5)),
              hIfZero (eUlt (eV dvTmp5) (eV dvAcc1))
                (hAssign dvTmp2 (eV dvTmp4))
                (hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1))) ])),
      hAssign dvS1Depth (eMul (eV dvTmp1) j0E),
      hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
      hAssertLe (eV dvS1ValS) (eV dvTmp1),
      hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
      hAssign dvAcc2 (eC 0),
      hForRange dvE dvEBnd (eC 0) nE_E
        (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hAssertLe (eV dvTmp3) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
            hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
            hAssign dvAcc2
              (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
      hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)),
      hAssertLe (eV dvAcc2) (eV dvTmp1) ]

/-- Sub-routine 2 for `S1Inst`: computes `dvS1GI` = index of `detGI T a` in `gIList N T.KI`. -/
def hS1FindDetGI : MemStmt :=
  let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
  let gICntE := eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))
  let dVecPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr))
  mSeqList
    [ hAssign dvTmp1 (eC 0),
      hForRange dvI dvIBnd (eC 0) nI_E
        (hIfZero (eLoad (eAdd (eV dvS1APtr) (eV dvI))) .nop (hAssign dvTmp1 (eC 1))),
      hIfZero (eV dvTmp1)
        (hAssign dvS1GI (eC 0))
        (mSeqList
          [ hAssign dvS1GI gICntE,
            hForRange dvJ dvJBnd (eC 0) gICntE
              (hIfZero (eXor (eV dvS1GI) gICntE)
                (mSeqList
                  [ hAssign dvTmp2 (eC 1),
                    hForRange dvI dvIBnd (eC 0) nI_E
                      (mSeqList
                        [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
                          hAssign dvTmp4 (eMul (eV dvS1Depth)
                            (eLoad (eAdd dVecPE (eAdd (eMul (eV dvJ) nI_E) (eV dvI))))),
                          hIfZero (eUlt (eV dvTmp4) (eV dvTmp3))
                            .nop (hAssign dvTmp2 (eC 0)) ]),
                    hIfZero (eXor (eV dvTmp2) (eC 1)) (hAssign dvS1GI (eV dvJ)) .nop ])
                .nop) ]) ]

/-- Sub-routine 3 for `S1Inst`: computes `dvS1Wc = S1Inst.cntWidth P depth`. -/
def hS1ComputeCntWidth : MemStmt :=
  let ibE := eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))
  let pwbCE := eLoad (eAdd (eV dvTblPtr) (eC s1OffPwbC))
  mSeqList
    [ hAssign dvTmp1 (eShl (eC 1) ibE),
      hAssign dvTmp2 (eMul (eV dvS1Depth) (eV dvTmp1)),
      hAssign dvTmp3 (eMul pwbCE (eMul (eV dvTmp2) (eV dvTmp2))),
      hAssign dvTmp4 (eMul (eV dvS1Depth) (eShl (eC 1) (eMul (eC 2) ibE))),
      hIfZero (eUlt (eV dvTmp3) (eV dvTmp4)) .nop (hAssign dvTmp3 (eV dvTmp4)),
      hAssign dvTmp2 (eC 1),
      hAssign dvS1Wc (eV dvW),
      hForRange dvI dvIBnd (eC 0) (eV dvW)
        (hIfZero (eXor (eV dvS1Wc) (eV dvW))
          (hIfZero (eUlt (eV dvTmp3) (eV dvTmp2))
            (hAssign dvTmp2 (eMul (eV dvTmp2) (eC 2)))
            (hAssign dvS1Wc (eAdd (eV dvI) (eC 1))))
          .nop) ]

lemma evalHExpr_shl {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hb : b < w) :
    evalHExpr w R A Dc wm (eShl e₁ e₂) = some ((a <<< b) % 2 ^ w) := by
  simp [evalHExpr, h1, h2, evalMemBinOp, hb, ramWordMask]

lemma evalHExpr_shr {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b)
    (hb : b < w) (ha : a < 2 ^ w) :
    evalHExpr w R A Dc wm (eShr e₁ e₂) = some (a >>> b) := by
  have hlt : a >>> b < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self a _) ha
  simp [evalHExpr, h1, h2, evalMemBinOp, hb, ramWordMask, Nat.mod_eq_of_lt hlt]

lemma evalHExpr_band {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {e₁ e₂ : HExpr} {a b : ℕ}
    (h1 : evalHExpr w R A Dc wm e₁ = some a) (h2 : evalHExpr w R A Dc wm e₂ = some b) :
    evalHExpr w R A Dc wm (eAnd e₁ e₂) = some (a &&& b) := by
  simp [evalHExpr, h1, h2, evalMemBinOp]

lemma hS1CheckBoxAdmitted_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1CheckBoxAdmitted.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1CheckBoxAdmitted, dvAcc1, dvTmp3, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4,
    dvTmp5, dvS1Depth, dvAcc2, dvE, dvEBnd, dvTblPtr, dvS1ValS, dvS1APtr, dvS1SPtr, dvW]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  repeat' rcases List.mem_cons.mp hs with rfl | hs
  all_goals
    try exact absurd hs List.not_mem_nil
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨⟨by omega, by omega⟩, trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    repeat' rcases List.mem_cons.mp hs' with rfl | hs'
    all_goals
      try exact absurd hs' List.not_mem_nil
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ trivial
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨by omega, by omega⟩)
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨by omega, by omega⟩⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨by omega, by omega⟩ ?_
    refine hIfZero_allSlotsLt w _ _ _ h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ trivial ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    repeat' rcases List.mem_cons.mp hs' with rfl | hs'
    all_goals
      try exact absurd hs' List.not_mem_nil
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨by omega, by omega⟩)
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨⟨by omega, by omega⟩, trivial⟩)
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩
  · exact hAssertLe_allSlotsLt w _ _ h32 (by decide) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨⟨by omega, by omega⟩, trivial⟩ ?_
    refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
    repeat' rcases List.mem_cons.mp hs' with rfl | hs'
    all_goals
      try exact absurd hs' List.not_mem_nil
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact hAssertLe_allSlotsLt w _ _ h32 (by decide) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨by omega, by omega⟩⟩
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨by omega, by omega⟩⟩,
       ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩⟩
  · exact hAssertLe_allSlotsLt w _ _ h32 (by decide) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private lemma max_lt_of_mSeqList {Bnd : ℕ} (ss : List MemStmt)
    (h : ∀ s ∈ ss, s.maxConst < Bnd) (h0 : 0 < Bnd) : (mSeqList ss).maxConst < Bnd := by
  refine (mSeqList_maxConst ss).trans_lt ?_
  have aux : ∀ (l : List MemStmt) (acc : ℕ), acc < Bnd → (∀ s ∈ l, s.maxConst < Bnd) →
      l.foldl (fun a s => max a s.maxConst) acc < Bnd := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons s tl ih =>
      intro acc ha hl
      exact ih _ (max_lt ha (hl s List.mem_cons_self)) fun t ht =>
        hl t (List.mem_cons_of_mem s ht)
  exact aux ss 0 h0 h

lemma hS1CheckBoxAdmitted_maxConst {Bnd : ℕ} (_h : 3 ≤ Bnd)
    (hs1 : s1HdrSize < Bnd) : hS1CheckBoxAdmitted.maxConst < Bnd := by
  dsimp only [hS1CheckBoxAdmitted]
  dsimp only [s1HdrSize] at hs1
  have hlt : ∀ c : ℕ, c ≤ 55 → c < Bnd := fun _ hc => by omega
  have hld : ∀ off : ℕ, off ≤ 55 → (eLoad (eAdd (eV dvTblPtr) (eC off))).maxConst < Bnd :=
    fun off ho => by simp only [HExpr.maxConst, max_lt_iff]; exact ⟨by omega, hlt off ho⟩
  have hv : ∀ s : ℕ, (eV s).maxConst < Bnd := fun _ => by simp only [HExpr.maxConst]; omega
  refine max_lt_of_mSeqList _ (fun s hs => ?_) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    refine max_lt (hlt 0 (by decide)) (max_lt (hld s1OffNI (by decide)) (max_lt (hlt 1 (by decide))
      (max_lt_of_mSeqList _ (fun t ht => ?_) (by omega))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hIfZero_maxConst, hAssign_maxConst, MemStmt.maxConst, HExpr.maxConst, max_lt_iff]
      omega
    · rw [hAssign_maxConst]; exact max_lt (hld s1OffPInvPtr (by decide)) (hv dvI)
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hAssign_maxConst]
    exact max_lt (hld s1OffCd (by decide))
      (max_lt (hv dvTmp3) (by simp only [HExpr.maxConst]; omega))
  · rw [hForRange_maxConst, hIfZero_maxConst]
    refine max_lt (by simp only [HExpr.maxConst]; omega)
      (max_lt (hv dvW) (max_lt (by omega) (max_lt
      (by simp only [HExpr.maxConst, max_lt_iff]; omega)
      (max_lt (by simp only [MemStmt.maxConst]; omega)
        (max_lt_of_mSeqList _ (fun t ht => ?_) (by omega))))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · rw [hAssign_maxConst]; exact max_lt (hv dvTmp4) (hld s1OffJ0M (by decide))
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hIfZero_maxConst, hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · rw [hAssign_maxConst]; exact max_lt (hv dvTmp1) (hld s1OffJ0 (by decide))
  · rw [hAssign_maxConst]; exact max_lt (hv dvS1Depth) (hld s1OffSm (by decide))
  · simp only [hAssertLe_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · rw [hAssign_maxConst]; exact max_lt (hv dvS1Depth) (hld s1OffSM (by decide))
  · simp only [hAssign_maxConst, HExpr.maxConst]; omega
  · rw [hForRange_maxConst]
    refine max_lt (by simp only [HExpr.maxConst]; omega)
      (max_lt (hld s1OffNE (by decide)) (max_lt (by omega)
      (max_lt_of_mSeqList _ (fun t ht => ?_) (by omega))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssertLe_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
    · rw [hAssign_maxConst]; exact max_lt (hld s1OffQMulPtr (by decide)) (hv dvE)
    · simp only [hAssign_maxConst, HExpr.maxConst, max_lt_iff]; omega
  · rw [hAssign_maxConst]
    exact max_lt (max_lt (hld s1OffHScale (by decide)) (hv dvAcc1))
      (max_lt (hld s1OffQScale (by decide)) (hld s1OffC0 (by decide)))
  · simp only [hAssertLe_maxConst, HExpr.maxConst, max_lt_iff]; omega

private lemma hS1FindDetGI_loopI_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
    let dVecPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr))
    (hForRange dvI dvIBnd (eC 0) nI_E
      (mSeqList
        [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
          hAssign dvTmp4 (eMul (eV dvS1Depth)
            (eLoad (eAdd dVecPE (eAdd (eMul (eV dvJ) nI_E) (eV dvI))))),
          hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop (hAssign dvTmp2 (eC 0)) ])).AllSlotsLt
      (2 ^ w) := by
  intro nI_E dVecPE
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  have hge : ∀ x, 32 ≤ x ∧ x < 200 → 32 ≤ x ∧ x < 2 ^ w := fun _ hx => ⟨hx.1, by omega⟩
  have hnI_d : nI_E.depth ≤ 32 := by simp [nI_E, HExpr.depth]
  have hnI_v : nI_E.VarsIn 32 (2 ^ w) := ⟨hge dvTblPtr (by decide), trivial⟩
  have hdVec_v : dVecPE.VarsIn 32 (2 ^ w) := ⟨hge dvTblPtr (by decide), trivial⟩
  refine hForRange_allSlotsLt w dvI dvIBnd (eC 0) nI_E _ h32
    (hge dvI (by decide)) (hlt dvIBnd (by decide)) (by decide) hnI_d trivial hnI_v ?_
  have hs1 : (hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI)))).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w dvTmp3 _ (hlt dvTmp3 (by decide)) h32 (by simp [HExpr.depth])
      ⟨hge dvS1APtr (by decide), hge dvI (by decide)⟩
  have hs2 : (hAssign dvTmp4 (eMul (eV dvS1Depth)
      (eLoad (eAdd dVecPE (eAdd (eMul (eV dvJ) nI_E) (eV dvI)))))).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w dvTmp4 _ (hlt dvTmp4 (by decide)) h32
      (by simp [HExpr.depth, nI_E, dVecPE])
      ⟨hge dvS1Depth (by decide), ⟨hdVec_v, ⟨⟨hge dvJ (by decide), hnI_v⟩,
        hge dvI (by decide)⟩⟩⟩
  have hs3 : (hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop
      (hAssign dvTmp2 (eC 0))).AllSlotsLt (2 ^ w) :=
    hIfZero_allSlotsLt w (eUlt (eV dvTmp4) (eV dvTmp3)) .nop _ h32 (by simp [HExpr.depth])
      ⟨hge dvTmp4 (by decide), hge dvTmp3 (by decide)⟩ trivial
      (hAssign_allSlotsLt w dvTmp2 (eC 0) (hlt dvTmp2 (by decide)) h32 (by simp [HExpr.depth])
        trivial)
  exact ⟨hs1, hs2, hs3⟩

private lemma hS1FindDetGI_inner_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    let nI_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))
    let gICntE := eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))
    let dVecPE := eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr))
    (mSeqList
      [ hAssign dvS1GI gICntE,
        hForRange dvJ dvJBnd (eC 0) gICntE
          (hIfZero (eXor (eV dvS1GI) gICntE)
            (mSeqList
              [ hAssign dvTmp2 (eC 1),
                hForRange dvI dvIBnd (eC 0) nI_E
                  (mSeqList
                    [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
                      hAssign dvTmp4 (eMul (eV dvS1Depth)
                        (eLoad (eAdd dVecPE (eAdd (eMul (eV dvJ) nI_E) (eV dvI))))),
                      hIfZero (eUlt (eV dvTmp4) (eV dvTmp3))
                        .nop (hAssign dvTmp2 (eC 0)) ]),
                hIfZero (eXor (eV dvTmp2) (eC 1)) (hAssign dvS1GI (eV dvJ)) .nop ])
            .nop) ]).AllSlotsLt (2 ^ w) := by
  dsimp only [dvTblPtr, dvTmp2, dvS1GI, dvJ, dvJBnd]
  refine hAllSlotsLt_mSeqList _ fun s' hs' => ?_
  repeat' rcases List.mem_cons.mp hs' with rfl | hs'
  all_goals
    try exact absurd hs' List.not_mem_nil
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, trivial⟩
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨⟨by omega, by omega⟩, trivial⟩ ?_
    refine hIfZero_allSlotsLt w _ _ .nop h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, trivial⟩⟩ ?_ trivial
    refine hAllSlotsLt_mSeqList _ fun s'' hs'' => ?_
    repeat' rcases List.mem_cons.mp hs'' with rfl | hs''
    all_goals
      try exact absurd hs'' List.not_mem_nil
    · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
    · exact hS1FindDetGI_loopI_allSlotsLt w h32 h200
    · exact hIfZero_allSlotsLt w _ _ .nop h32 (by decide) ⟨⟨by omega, by omega⟩, trivial⟩
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨by omega, by omega⟩) trivial

lemma hS1FindDetGI_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1FindDetGI.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1FindDetGI, dvTblPtr, dvTmp1, dvI, dvIBnd, dvS1APtr, dvS1GI]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  repeat' rcases List.mem_cons.mp hs with rfl | hs
  all_goals
    try exact absurd hs List.not_mem_nil
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · exact hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨⟨by omega, by omega⟩, trivial⟩
      (hIfZero_allSlotsLt w _ .nop _ h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ trivial
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial))
  · exact hIfZero_allSlotsLt w _ _ _ h32 (by decide) ⟨by omega, by omega⟩
      (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial)
      (hS1FindDetGI_inner_allSlotsLt w h32 h200)

lemma hS1FindDetGI_maxConst {Bnd : ℕ} (h : 36 < Bnd) : hS1FindDetGI.maxConst < Bnd := by
  dsimp only [hS1FindDetGI]
  refine (mSeqList_maxConst _).trans_lt ?_
  simp only [List.foldl, hAssign_maxConst, hForRange_maxConst, hIfZero_maxConst,
    MemStmt.maxConst, HExpr.maxConst]
  simp only [mSeqList, MemStmt.maxConst, hAssign_maxConst, hForRange_maxConst,
    hIfZero_maxConst, HExpr.maxConst]
  simp only [s1OffNI, s1OffGICnt, s1OffDVecPtr] at *
  omega

lemma hS1ComputeCntWidth_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h200 : 200 ≤ 2 ^ w) :
    hS1ComputeCntWidth.AllSlotsLt (2 ^ w) := by
  dsimp only [hS1ComputeCntWidth, dvTblPtr, dvTmp1, dvTmp2, dvS1Depth, dvTmp3, dvTmp4, dvS1Wc,
    dvW, dvI, dvIBnd]
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  repeat' rcases List.mem_cons.mp hs with rfl | hs
  all_goals
    try exact absurd hs List.not_mem_nil
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨trivial, ⟨⟨by omega, by omega⟩, trivial⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨trivial, ⟨trivial, ⟨⟨by omega, by omega⟩, trivial⟩⟩⟩⟩
  · exact hIfZero_allSlotsLt w _ .nop _ h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ trivial
      (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨by omega, by omega⟩)
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) trivial
  · exact hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨by omega, by omega⟩
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32 ⟨by omega, by omega⟩ (by omega)
      (by decide) (by decide) trivial ⟨by omega, by omega⟩ ?_
    exact hIfZero_allSlotsLt w _ _ .nop h32 (by decide)
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      (hIfZero_allSlotsLt w _ _ _ h32 (by decide)
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨⟨by omega, by omega⟩, trivial⟩)
        (hAssign_allSlotsLt w _ _ (by omega) h32 (by decide) ⟨⟨by omega, by omega⟩, trivial⟩))
      trivial

lemma hS1ComputeCntWidth_maxConst {Bnd : ℕ} (h : 56 < Bnd) :
    hS1ComputeCntWidth.maxConst < Bnd := by
  dsimp only [hS1ComputeCntWidth]
  refine (mSeqList_maxConst _).trans_lt ?_
  simp only [List.foldl, hAssign_maxConst, hForRange_maxConst, hIfZero_maxConst,
    MemStmt.maxConst, HExpr.maxConst]
  simp only [s1OffIb, s1OffPwbC] at *
  omega

lemma evalMemStmt_hForRange_run {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (stepCost : ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (wm om : ℕ → ℕ) (rem lo hi : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo_l : loE.LoadsGe 32 w R A Dc wm) (hlo_ev : evalHExpr w R A Dc wm loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = wm a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hle_lh : lo ≤ hi) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) → stepCost ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      ((hi - lo) * (stepCost + 174) + 36) ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
        some (wm', om', rem') ∧
      rem - ((hExprCost w loE + 24) + (hExprCost w hiE + 24) +
        ((hi - lo) * (stepCost + 174) + 36)) ≤ rem' ∧
      Inv 0 wm' := by
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign hw (om := om) (rem := rem) hlo_d hlo_v hwm hlo_l hlo_ev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨hhi_l, hhi_ev⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign hw (om := om) (rem := rem1) hhi_d hhi_v hwm1_lt hhi_l hhi_ev (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hI0 : Inv (hi - lo) wm2 := by
    refine hInv_init wm2 fun a ha => ?_
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  let Inv' : ℕ → (ℕ → ℕ) → Prop := fun n wm' => n ≤ hi - lo ∧ Inv n wm'
  have hInv_lo' : ∀ n wm', Inv' n wm' → wm' boundVar < 2 ^ w ∧
      (n = 0 ↔ wm' boundVar ≤ wm' idxVar) ∧ (0 < n → wm' idxVar + 1 + (n - 1) = wm' boundVar) :=
    fun n wm' ⟨hn_le, hI⟩ => by
      obtain ⟨hb, hi', hlt⟩ := hInv_lo n wm' hI
      refine ⟨hb ▸ hhi_w, ⟨fun hn => by subst hn; omega, fun hle => ?_⟩, fun hn => ?_⟩
      · by_contra hne0
        have hlt' := hlt (Nat.pos_of_ne_zero hne0)
        omega
      · have hlt' := hlt hn
        omega
  obtain ⟨wm', om', rem', hevW, hremW, _, hIF⟩ :=
    evalMemStmt_whileLt_forRange hw idxVar boundVar hidx hne sBody stepCost Inv'
      (fun n wm₁ wm₂ heq ⟨hn_le, hI⟩ => ⟨hn_le, hInv_frame n wm₁ wm₂ heq hI⟩)
      hInv_lo'
      (fun n wm' om' rem' hn ⟨hn_le, hI⟩ hwm' hrem' => by
        obtain ⟨wm1, om1, rem1, hev, hr, h1, h2, hInext⟩ := hStep n wm' om' rem' hn hI hwm' hrem'
        exact ⟨wm1, om1, rem1, hev, hr, h1, h2, by omega, hInext⟩)
      (hi - lo) wm2 om rem2 ⟨le_rfl, hI0⟩ hwm2_lt (by omega)
  refine ⟨wm', om', rem', ?_, by omega, hIF⟩
  exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 rem' hwm hev1
    (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 rem' hwm1_lt hev2
      (by simpa [mSeqList] using hevW))

def MemStmt.NoStoreOut : MemStmt → Bool
  | .nop | .setConst _ _ | .copy _ _ | .binOp _ _ _ _ | .loadInd _ _ | .storeInd _ _
  | .loadDescr _ _ | .assertNZ _ => true
  | .storeOut _ _ => false
  | .ifZero _ s1 s2 | .seq s1 s2 => s1.NoStoreOut && s2.NoStoreOut
  | .whileLt _ _ s => s.NoStoreOut

lemma MemStmt.noStoreOut_compileHExpr (sp : ℕ) (e : HExpr) :
    (compileHExpr sp e).NoStoreOut = true := by
  induction e generalizing sp with
  | const _ | var _ => rfl
  | bin _ e1 e2 ih1 ih2 =>
    simp [compileHExpr, mSeqList, MemStmt.NoStoreOut, ih1, ih2]
  | load e ih | descr e ih =>
    simp [compileHExpr, mSeqList, MemStmt.NoStoreOut, ih]

lemma MemStmt.noStoreOut_mSeqList (ss : List MemStmt)
    (h : ∀ s ∈ ss, s.NoStoreOut = true) : (mSeqList ss).NoStoreOut = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => exact h s (by simp)
    | cons t ts =>
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      exact ⟨h s (by simp), ih fun x hx => h x (by simp [hx])⟩

lemma evalMemStmt_om_eq {w R A u : ℕ} {Dc : ℕ → ℕ} (_hw : 1 ≤ w) :
    ∀ (rem : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (rem' : ℕ),
      ms.NoStoreOut = true →
      evalMemStmt w R A u Dc ms wm om rem = some (wm', om', rem') →
      om' = om := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' rem' _ hev
      simp only [evalMemStmt, Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2.1.symm
    | setConst _ _ | copy _ _ | loadInd _ _ | storeInd _ _ | loadDescr _ _ =>
      intro wm om wm' om' rem' _ hev
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2.1.symm
    | binOp op _ a b =>
      intro wm om wm' om' rem' _ hev
      cases op <;> simp only [evalMemStmt] at hev <;>
        (split_ifs at hev
         cases hbin : evalMemBinOp w _ (wm a) (wm b) with
         | none => rw [hbin] at hev; cases hev
         | some v =>
           rw [hbin] at hev
           simp only [Option.some.injEq, Prod.mk.injEq] at hev
           exact hev.2.1.symm)
    | assertNZ _ =>
      intro wm om wm' om' rem' _ hev
      simp only [evalMemStmt] at hev
      split_ifs at hev
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      exact hev.2.1.symm
    | storeOut _ _ =>
      intro _ _ _ _ _ hns _; simp [MemStmt.NoStoreOut] at hns
    | ifZero c s1 s2 ih1 ih2 =>
      intro wm om wm' om' rem' hns hev
      simp only [MemStmt.NoStoreOut, Bool.and_eq_true] at hns
      simp only [evalMemStmt] at hev
      split_ifs at hev with h24 hc
      · exact ihRem (rem - 18) (by omega) s1 wm om wm' om' rem' hns.1 hev
      · cases hsub : evalMemStmt w R A u Dc s2 wm om (rem - 24) with
        | none => rw [hsub] at hev; cases hev
        | some res =>
          rcases res with ⟨w1, o1, r1⟩
          rw [hsub] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨_, rfl, _⟩
          exact ihRem (rem - 24) (by omega) s2 wm om w1 o1 r1 hns.2 hsub
    | whileLt idx bnd s ihs =>
      intro wm om wm' om' rem' hns hev
      dsimp only [MemStmt.NoStoreOut] at hns
      rw [evalMemStmt] at hev
      split_ifs at hev with h36 hlt
      · cases hbody : evalMemStmt w R A u Dc s wm om (rem - 36) with
        | none => rw [hbody] at hev; cases hev
        | some res =>
          rcases res with ⟨w1, o1, r1⟩
          rw [hbody] at hev
          dsimp only at hev
          split_ifs at hev with hrem'
          have ho1 : o1 = om := ihRem (rem - 36) (by omega) s wm om w1 o1 r1 hns hbody
          have ho' : om' = o1 := ihRem (r1 - 30) (by omega) (.whileLt idx bnd s) w1 o1 wm' om' rem'
            hns hev
          exact ho'.trans ho1
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        exact hev.2.1.symm
    | seq s1 s2 ih1 ih2 =>
      intro wm om wm' om' rem' hns hev
      simp only [MemStmt.NoStoreOut, Bool.and_eq_true] at hns
      rw [evalMemStmt] at hev
      cases h1 : evalMemStmt w R A u Dc s1 wm om rem with
      | none => rw [h1] at hev; cases hev
      | some res =>
        rcases res with ⟨w1, o1, r1⟩
        rw [h1] at hev
        dsimp only at hev
        split_ifs at hev with hle
        have ho1 : o1 = om := ih1 wm om w1 o1 r1 hns.1 h1
        have ho' : om' = o1 :=
          if hlt : r1 < rem then ihRem r1 hlt s2 w1 o1 wm' om' rem' hns.2 hev
          else by
            have hr1 : r1 = rem := by omega
            subst hr1
            exact ih2 w1 o1 wm' om' rem' hns.2 hev
        exact ho'.trans ho1

lemma hAssign_noStoreOut (dst : ℕ) (e : HExpr) : (hAssign dst e).NoStoreOut = true := by
  simp [hAssign, MemStmt.NoStoreOut, MemStmt.noStoreOut_compileHExpr]

lemma hStore_noStoreOut (a v : HExpr) : (hStore a v).NoStoreOut = true := by
  simp [hStore, mSeqList, MemStmt.NoStoreOut, MemStmt.noStoreOut_compileHExpr]

lemma hIfZero_noStoreOut (e : HExpr) {s1 s2 : MemStmt}
    (h1 : s1.NoStoreOut = true) (h2 : s2.NoStoreOut = true) :
    (hIfZero e s1 s2).NoStoreOut = true := by
  simp [hIfZero, MemStmt.NoStoreOut, MemStmt.noStoreOut_compileHExpr, h1, h2]

lemma hForRange_noStoreOut (idx bnd : ℕ) (lo hi : HExpr) {s : MemStmt}
    (hs : s.NoStoreOut = true) : (hForRange idx bnd lo hi s).NoStoreOut = true := by
  simp [hForRange, mSeqList, MemStmt.NoStoreOut, hAssign_noStoreOut, hs]

lemma hAssertZero_noStoreOut (e : HExpr) : (hAssertZero e).NoStoreOut = true := by
  dsimp only [hAssertZero]
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact MemStmt.noStoreOut_compileHExpr _ _
  · simp [MemStmt.NoStoreOut]
  · simp [MemStmt.NoStoreOut]

lemma hAssertEq_noStoreOut (e₁ e₂ : HExpr) : (hAssertEq e₁ e₂).NoStoreOut = true :=
  hAssertZero_noStoreOut _

lemma hAssertLe_noStoreOut (e₁ e₂ : HExpr) : (hAssertLe e₁ e₂).NoStoreOut = true :=
  hAssertZero_noStoreOut _

lemma hAssertNZ_noStoreOut (e : HExpr) : (hAssertNZ e).NoStoreOut = true := by
  simp [hAssertNZ, MemStmt.NoStoreOut, MemStmt.noStoreOut_compileHExpr]

lemma evalMemStmt_hForRange_om_eq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {idxVar boundVar : ℕ} {loE hiE : HExpr} {sBody : MemStmt}
    (hs : sBody.NoStoreOut = true) {wm om wm' om' : ℕ → ℕ} {rem rem' : ℕ}
    (hev : evalMemStmt w R A u Dc (hForRange idxVar boundVar loE hiE sBody) wm om rem =
      some (wm', om', rem')) : om' = om :=
  evalMemStmt_om_eq hw rem _ wm om wm' om' rem'
    (hForRange_noStoreOut idxVar boundVar loE hiE hs) hev

/-! #### Modular `HExpr` Control-Flow & Rejection Combinators -/

lemma hRun_hIfZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {sThen sElse : MemStmt} {wm om : ℕ → ℕ} {rem val : ℕ}
    (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem24 : hExprCost w e + 24 ≤ rem) :
    ∃ wm1 rem1,
      evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
        evalMemStmt w R A u Dc (if val = 0 then sThen else sElse) wm1 om rem1 ∧
      rem - (hExprCost w e + 24) ≤ rem1 ∧
      (∀ a, wm1 a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → wm1 a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hfr1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem val (by omega) hv hwm hl hev
      (by omega)
  have hev1' := hev1
  have hprops1 := evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1' hwm
  have hwm1_lt : ∀ a, wm1 a < 2 ^ w := hprops1.2
  have hif : evalMemStmt w R A u Dc (.ifZero 0 sThen sElse) wm1 om rem1 =
      evalMemStmt w R A u Dc (if val = 0 then sThen else sElse) wm1 om
        (if val = 0 then rem1 - 18 else rem1 - 24) := by
    rw [evalMemStmt, if_neg (by omega), hsp1]
    split_ifs with hv_z
    · rfl
    · cases evalMemStmt w R A u Dc sElse wm1 om (rem1 - 24) <;> rfl
  have hseq : evalMemStmt w R A u Dc (hIfZero e sThen sElse) wm om rem =
      evalMemStmt w R A u Dc (.ifZero 0 sThen sElse) wm1 om rem1 := by
    change evalMemStmt w R A u Dc
      (.seq (compileHExpr 0 e) (.ifZero 0 sThen sElse)) wm om rem = _
    have hlt1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have _ := hlt1
    conv_lhs => rw [evalMemStmt]
    rw [hev1]
    dsimp only
    rw [dif_pos hprops1.1]
  refine ⟨wm1, if val = 0 then rem1 - 18 else rem1 - 24, hseq.trans hif, ?_, hwm1_lt,
    fun a ha => hfr1 a (Or.inr (by omega))⟩
  split_ifs <;> omega

lemma hRun_hAssertZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e : HExpr} {wm om : ℕ → ℕ} {rem : ℕ}
    (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some 0)
    (hrem : hExprCost w e + 66 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertZero e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 66) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hfr1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw e 0 wm om rem 0 (by omega) hv hwm hl hev
      (by omega)
  have hwm1_lt : ∀ a, wm1 a < 2 ^ w :=
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hev2 : evalMemStmt w R A u Dc (.ifZero 0 (.setConst 0 1) (.setConst 0 0)) wm1 om rem1 =
      some (Function.update wm1 0 1, om, rem1 - 18 - 18) := by
    rw [evalMemStmt, if_neg (by omega), hsp1, if_pos rfl]
    simp only [evalMemStmt, show ¬ rem1 - 18 < 18 by omega, ↓reduceIte, ramWordMask,
      Nat.mod_eq_of_lt h1]
  have hwm2_lt :=
    (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om _ om (rem1 - 18 - 18) hev2 hwm1_lt).2
  have hev3 : evalMemStmt w R A u Dc (.assertNZ 0) (Function.update wm1 0 1) om
      (rem1 - 18 - 18) = some (Function.update wm1 0 1, om, rem1 - 18 - 18 - 24) := by
    simp only [evalMemStmt, Function.update_self,
      show ¬ (rem1 - 18 - 18 < 24 ∨ (1 : ℕ) = 0) by omega, ↓reduceIte]
  refine ⟨Function.update wm1 0 1, rem1 - 18 - 18 - 24, ?_, by omega, fun a ha => ?_⟩
  · exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 _ hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om _ om _ _ rem1 _ _ hwm1_lt hev2
        (by simpa [mSeqList] using hev3))
  · rw [Function.update_of_ne (by omega)]
    exact hfr1 a (Or.inr (by omega))

lemma hRun_hAssertEq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e₁ e₂ : HExpr} {wm om : ℕ → ℕ} {rem v : ℕ}
    (hd : max e₁.depth e₂.depth + 1 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e₁.LoadsGe 32 w R A Dc wm ∧ e₂.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm e₁ = some v) (he2 : evalHExpr w R A Dc wm e₂ = some v)
    (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertEq e₁ e₂) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e₁ + hExprCost w e₂ + 108) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  have hev : evalHExpr w R A Dc wm (.bin .bxor e₁ e₂) = some 0 := by
    rw [evalHExpr_xor he1 he2, Nat.xor_self]
  have hcost : hExprCost w (.bin .bxor e₁ e₂) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 108 := by
    have hbin : hExprCost w (.bin .bxor e₁ e₂) =
        hExprCost w e₁ + hExprCost w e₂ + 42 := rfl
    omega
  rw [← hcost]
  exact hRun_hAssertZero hw (e := .bin .bxor e₁ e₂) (by dsimp only [HExpr.depth]; omega)
    ⟨hv.1, hv.2⟩ hwm ⟨hl.1, hl.2⟩ hev (by omega)

lemma hRun_hAssertLe {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {e₁ e₂ : HExpr} {wm om : ℕ → ℕ} {rem v₁ v₂ : ℕ}
    (hd : max e₁.depth e₂.depth + 1 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e₁.LoadsGe 32 w R A Dc wm ∧ e₂.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm e₁ = some v₁) (he2 : evalHExpr w R A Dc wm e₂ = some v₂)
    (hle : v₁ ≤ v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssertLe e₁ e₂) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e₁ + hExprCost w e₂ + 108) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  have hev : evalHExpr w R A Dc wm (.bin .ult e₂ e₁) = some 0 := by
    rw [evalHExpr_ult he2 he1, if_neg (by omega)]
  have hcost : hExprCost w (.bin .ult e₂ e₁) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 108 := by
    dsimp only [hExprCost]; omega
  rw [← hcost]
  exact hRun_hAssertZero hw (e := .bin .ult e₂ e₁) (by dsimp only [HExpr.depth]; omega)
    ⟨hv.2, hv.1⟩ hwm ⟨hl.2, hl.1⟩ hev (by omega)

lemma hRun_hStoreOut {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {addrE valE : HExpr} {wm om : ℕ → ℕ} {rem addr v : ℕ}
    (hd1 : addrE.depth ≤ 32) (hd2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hl1 : addrE.LoadsGe 32 w R A Dc wm) (hl2 : valE.LoadsGe 32 w R A Dc wm)
    (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some v)
    (haddr : addr < R * u / 16) (hv2lt : v < 2)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStoreOut addrE valE) wm om rem =
        some (wm', Function.update om addr v, rem') ∧
      rem - (hExprCost w addrE + hExprCost w valE + 30) ≤ rem' ∧
      (∀ a, 32 ≤ a → wm' a = wm a) := by
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, hfr1⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw addrE 0 wm om rem addr (by omega) hv1 hwm hl1 he1
      (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc hw rem _ wm om wm1 om rem1 hev1 hwm).2
  have hge : ∀ a, 32 ≤ a → wm a = wm1 a := fun a ha => (hfr1 a (Or.inr (by omega))).symm
  obtain ⟨he2', hl2'⟩ := evalHExpr_congr_ge hge valE hv2 hl2
  obtain ⟨wm2, rem2, hev2, hrem2, hsp2, hfr2⟩ :=
    evalMemStmt_compileHExpr w R A u Dc hw valE 1 wm1 om rem1 v hd2 hv2 hwm1_lt hl2'
      (he2' ▸ he2) (by omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc hw rem1 _ wm1 om wm2 om rem2 hev2 hwm1_lt).2
  have hsp0 : wm2 0 = addr := (hfr2 0 (Or.inl (by omega))).trans hsp1
  have hst : evalMemStmt w R A u Dc (.storeOut 0 1) wm2 om rem2 =
      some (wm2, Function.update om addr v, rem2 - 30) := by
    simp only [evalMemStmt, hsp0, hsp2, haddr, hv2lt, not_true_eq_false, or_false,
      show ¬ rem2 < 30 by omega, ↓reduceIte]
  refine ⟨wm2, rem2 - 30, ?_, by omega, fun a ha => ?_⟩
  · exact hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 _ hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 _ hwm1_lt hev2
        (by simpa [mSeqList] using hst))
  · exact (hfr2 a (Or.inr (by omega))).trans (hfr1 a (Or.inr (by omega)))

lemma hReject_seq_right {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    (p q : MemStmt) (hp : p.AllSlotsLt (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp0 : m.padded = false) (hh0 : m.halted = none)
    (hz0 : m.regs rZeroReg = 0)
    (hpc : m.pc + 5 * (compileMemStmt w (.seq p q)).instrCount < 2 ^ w)
    {wm' om' : ℕ → ℕ} {rem' : ℕ}
    (hevp : evalMemStmt w R A u Dc p m.workMem m.outMem rem = some (wm', om', rem'))
    (hq : ∀ m1 r1 rem1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      m1.pc = m.pc + 5 * (compileMemStmt w p).instrCount →
      m1.workMem = wm' → m1.outMem = om' → rem' ≤ rem1 → rem1 ≤ rem →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w q) m1 r1 rem1 = none) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq p q)) m r rem = none := by
  have hpc_p : m.pc + 5 * (compileMemStmt w p).instrCount < 2 ^ w := by
    simp [compileMemStmt, RStmt.instrCount] at hpc; omega
  obtain ⟨m1, r1, rem1, hev1, hp1, hh1, hz1, hpc1, hwm1, hom1, hrem1, hle1, _⟩ :=
    evalRStmt_compileMemStmt w R A u Dc hw rem p m r wm' om' rem'
      hp hwm hp0 hh0 hz0 hpc_p hevp
  rw [compileMemStmt, evalRStmt_seq, hev1]
  exact hq m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 hom1 hrem1 hle1

lemma hReject_assertNZ_zero {w R A u : ℕ} {Dc : ℕ → ℕ}
    (c : ℕ) (hc : c < 2 ^ w) (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (_hz : m.regs rZeroReg = 0) (hc0 : m.workMem c = 0)
    (hrem : 12 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (.assertNZ c)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.assertNZ c)) m r rem = none := by
  have hpc_r : m.pc + 10 < 2 ^ w := by
    simp [compileMemStmt, rSeqList, rReadWorkConst, rAssertNonZero, rReject, rImm, rLoadWork,
      RStmt.instrCount] at hpc
    omega
  have hev_r := hEvalRStmt_rReadWorkConst w R A u Dc 0 8 c ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hc m r rem hp hh (hwm c) hrem hpc_r
  change evalRStmt w R A u Dc (fun _ => false)
    (.seq (rReadWorkConst 0 c 8) (rAssertNonZero 0)) m r rem = none
  rw [evalRStmt_seq, hev_r]
  dsimp only
  unfold rAssertNonZero
  rw [evalRStmt]
  simp only [Function.update_self, hc0, ↓reduceIte, and_self]
  split_ifs <;>
    first
    | rfl
    | (unfold rReject; rw [evalRStmt]; split_ifs <;> simp [execSingleOp])

lemma hReject_hAssertZero {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {e : HExpr} {val : ℕ} (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0) (hl : e.LoadsGe 32 w R A Dc m.workMem)
    (hev : evalHExpr w R A Dc m.workMem e = some val) (hnz : val ≠ 0)
    (hrem : hExprCost w e + 66 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertZero e)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertZero e)) m r rem = none := by
  have h32 : 32 ≤ 2 ^ w := by
    have hpc' := hpc
    simp [hAssertZero, mSeqList, compileMemStmt, rSeqList, rReadWorkConst,
      rAssertNonZero, rReject, rImm, rLoadWork, RStmt.instrCount] at hpc'
    omega
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  let s1 := compileHExpr 0 e
  let s2 : MemStmt := .ifZero 0 (.setConst 0 1) (.setConst 0 0)
  obtain ⟨wm1, rem1, hev1, hrem1, hsp1, _⟩ :=
    evalMemStmt_compileHExpr w R A u Dc (by omega) e 0 m.workMem m.outMem rem val
      (by omega) hv hwm hl hev (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1 m.outMem
    rem1 hev1 hwm).2
  have hs1 : s1.AllSlotsLt (2 ^ w) := compileHExpr_allSlotsLt w h32 0 e (by omega) hv
  have hs2 : s2.AllSlotsLt (2 ^ w) := by dsimp only [s2, MemStmt.AllSlotsLt]; omega
  change evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (.seq s1 (.seq s2 (.assertNZ 0))))
    m r rem = none
  refine hReject_seq_right hw s1 (.seq s2 (.assertNZ 0)) hs1 m r rem hwm hp hh hz ?_ hev1
    (fun m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 hom1 hrem1' _ => ?_)
  · simpa [hAssertZero, mSeqList, compileMemStmt, s1, s2] using hpc
  · have hev2 : evalMemStmt w R A u Dc s2 m1.workMem m1.outMem rem1 =
        some (Function.update m1.workMem 0 0, m1.outMem, rem1 - 24 - 18) := by
      dsimp only [s2]
      rw [evalMemStmt, if_neg (by omega), hwm1, hsp1, if_neg hnz]
      simp [evalMemStmt, show ¬ rem1 - 24 < 18 by omega, ramWordMask]
    have hwm1_lt' : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwm1_lt
    have hpc2 : m1.pc + 5 * (compileMemStmt w (.seq s2 (.assertNZ 0))).instrCount < 2 ^ w := by
      rw [hpc1]
      simpa [hAssertZero, mSeqList, compileMemStmt, s1, s2, RStmt.instrCount, Nat.mul_add,
        Nat.add_assoc] using hpc
    refine hReject_seq_right hw s2 (.assertNZ 0) hs2 m1 r1 rem1 hwm1_lt' hp1 hh1 hz1 hpc2 hev2
      (fun m2 r2 rem2 hp2 hh2 hz2 hpc2' hwm2 _ hrem2' _ => ?_)
    refine hReject_assertNZ_zero 0 (by omega) m2 r2 rem2 ?_ hp2 hh2 hz2
      (by rw [hwm2]; simp) (by omega) ?_
    · rw [hwm2]
      intro a
      by_cases ha : a = 0
      · subst ha; rw [Function.update_self]; omega
      · rw [Function.update_of_ne ha]; exact hwm1_lt' a
    · rw [hpc2', hpc1]
      simpa [hAssertZero, mSeqList, compileMemStmt, s1, s2, RStmt.instrCount, Nat.mul_add,
        Nat.add_assoc] using hpc

lemma hReject_hAssertEq {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {e₁ e₂ : HExpr} {v₁ v₂ : ℕ} (hd : max e₁.depth e₂.depth + 1 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hl : e₁.LoadsGe 32 w R A Dc m.workMem ∧ e₂.LoadsGe 32 w R A Dc m.workMem)
    (he1 : evalHExpr w R A Dc m.workMem e₁ = some v₁)
    (he2 : evalHExpr w R A Dc m.workMem e₂ = some v₂)
    (hne : v₁ ≠ v₂) (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertEq e₁ e₂)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertEq e₁ e₂)) m r rem = none := by
  have hev : evalHExpr w R A Dc m.workMem (.bin .bxor e₁ e₂) = some (v₁ ^^^ v₂) :=
    evalHExpr_xor he1 he2
  have hnz : v₁ ^^^ v₂ ≠ 0 := fun h => hne (nat_eq_of_xor_eq_zero h)
  have hcost : hExprCost w (.bin .bxor e₁ e₂) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 108 := by
    have hbin : hExprCost w (.bin .bxor e₁ e₂) =
        hExprCost w e₁ + hExprCost w e₂ + 42 := rfl
    omega
  exact hReject_hAssertZero hw (e := .bin .bxor e₁ e₂) (by dsimp only [HExpr.depth]; omega)
    hv m r rem hwm hp hh hz hl hev hnz (hcost ▸ hrem) hpc

lemma hReject_hAssertLe {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w)
    {e₁ e₂ : HExpr} {v₁ v₂ : ℕ} (hd : max e₁.depth e₂.depth + 1 ≤ 32)
    (hv : e₁.VarsIn 32 (2 ^ w) ∧ e₂.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hl : e₁.LoadsGe 32 w R A Dc m.workMem ∧ e₂.LoadsGe 32 w R A Dc m.workMem)
    (he1 : evalHExpr w R A Dc m.workMem e₁ = some v₁)
    (he2 : evalHExpr w R A Dc m.workMem e₂ = some v₂)
    (hlt : v₂ < v₁) (hrem : hExprCost w e₁ + hExprCost w e₂ + 108 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hAssertLe e₁ e₂)).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hAssertLe e₁ e₂)) m r rem = none := by
  have hev : evalHExpr w R A Dc m.workMem (.bin .ult e₂ e₁) = some 1 := by
    rw [evalHExpr_ult he2 he1, if_pos hlt]
  have hcost : hExprCost w (.bin .ult e₂ e₁) + 66 =
      hExprCost w e₁ + hExprCost w e₂ + 108 := by dsimp only [hExprCost]; omega
  exact hReject_hAssertZero hw (e := .bin .ult e₂ e₁) (by dsimp only [HExpr.depth]; omega)
    ⟨hv.2, hv.1⟩ m r rem hwm hp hh hz ⟨hl.2, hl.1⟩ hev (by decide) (hcost ▸ hrem) hpc

lemma hReject_hForRange_at {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 2 ≤ w) (h32 : 32 ≤ 2 ^ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hbnd : 32 ≤ boundVar ∧ boundVar < 2 ^ w) (hne : idxVar ≠ boundVar)
    (loE hiE : HExpr) (sBody : MemStmt) (hsB : sBody.AllSlotsLt (2 ^ w))
    (stepCost remNeed : ℕ)
    (hlo_d : loE.depth ≤ 32) (hhi_d : hiE.depth ≤ 32)
    (hlo_v : loE.VarsIn 32 (2 ^ w)) (hhi_v : hiE.VarsIn 32 (2 ^ w))
    (m : SeqMachine) (r rem k lo hi : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hlo_l : loE.LoadsGe 32 w R A Dc m.workMem)
    (hlo_ev : evalHExpr w R A Dc m.workMem loE = some lo)
    (hhi_ev1 : ∀ wm1, (∀ a, 32 ≤ a → a ≠ idxVar → wm1 a = m.workMem a) →
      hiE.LoadsGe 32 w R A Dc wm1 ∧ evalHExpr w R A Dc wm1 hiE = some hi)
    (hk : k < hi - lo) (hhi_w : hi < 2 ^ w)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ n wm₁ wm₂, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) → Inv n wm₁ → Inv n wm₂)
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update m.workMem idxVar lo) boundVar hi a) →
      Inv (hi - lo) wm2)
    (hInv_lo : ∀ n wm', Inv n wm' → wm' boundVar = hi ∧ wm' idxVar = hi - n ∧
      (0 < n → wm' idxVar < hi))
    (hStep : ∀ n wm' om' rem', hi - lo - k < n → Inv n wm' → (∀ a, wm' a < 2 ^ w) →
      stepCost ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ≤ rem1 ∧
        wm1 idxVar = wm' idxVar ∧ wm1 boundVar = wm' boundVar ∧
        Inv (n - 1) (Function.update wm1 idxVar (wm' idxVar + 1)))
    (hRejBody : ∀ m1 r1 rem1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
      (∀ a, m1.workMem a < 2 ^ w) → Inv (hi - lo - k) m1.workMem → remNeed ≤ rem1 →
      m1.pc + 5 * (compileMemStmt w sBody).instrCount < 2 ^ w →
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w sBody) m1 r1 rem1 = none)
    (hrem : (hExprCost w loE + 24) + (hExprCost w hiE + 24) +
      (k * (stepCost + 150) + (24 + 12 + remNeed)) ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hForRange idxVar boundVar loE hiE sBody)).instrCount <
      2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hForRange idxVar boundVar loE hiE sBody)) m r rem = none := by
  obtain ⟨wm1, rem01, hev1, hrem01, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (om := m.outMem) (rem := rem) hlo_d hlo_v hwm hlo_l hlo_ev
      (by omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1 m.outMem
    rem01 hev1 hwm).2
  let incS := hAssign idxVar (.bin .add (.var idxVar) (.const 1))
  let body' := MemStmt.seq sBody incS
  let wStmt := MemStmt.whileLt idxVar boundVar body'
  have hs1 : (hAssign idxVar loE).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w idxVar loE hidx.2 h32 hlo_d hlo_v
  have hs2 : (hAssign boundVar hiE).AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w boundVar hiE hbnd.2 h32 hhi_d hhi_v
  have hsInc : incS.AllSlotsLt (2 ^ w) :=
    hAssign_allSlotsLt w idxVar (.bin .add (.var idxVar) (.const 1)) hidx.2 h32
      (by simp [HExpr.depth]) ⟨⟨hidx.1, hidx.2⟩, trivial⟩
  have hsBody' : body'.AllSlotsLt (2 ^ w) := ⟨hsB, hsInc⟩
  change evalRStmt w R A u Dc (fun _ => false)
    (compileMemStmt w (.seq (hAssign idxVar loE) (.seq (hAssign boundVar hiE) wStmt))) m r rem =
    none
  refine hReject_seq_right hw _ (.seq (hAssign boundVar hiE) wStmt) hs1 m r rem
    hwm hp hh hz ?_ hev1 ?_
  · simpa [hForRange, mSeqList, compileMemStmt, wStmt, body', incS, RStmt.instrCount,
      Nat.mul_add, Nat.add_assoc] using hpc
  intro m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 hom1 hrem1 _
  have hpc12 : m1.pc + 5 * (compileMemStmt w (.seq (hAssign boundVar hiE) wStmt)).instrCount <
      2 ^ w := by
    rw [hpc1]
    simpa [hForRange, mSeqList, compileMemStmt, wStmt, body', incS, RStmt.instrCount,
      Nat.mul_add, Nat.add_assoc] using hpc
  have hwm1_lt' : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwm1_lt
  obtain ⟨hhi_l, hhi_ev⟩ := hhi_ev1 wm1 hfr1
  obtain ⟨wm2, rem02, hev2, hrem02, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (om := m.outMem) (rem := rem1)
      hhi_d hhi_v hwm1_lt hhi_l hhi_ev (by omega)
  have hwm2_lt :=
    (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 m.outMem wm2 m.outMem rem02 hev2
      hwm1_lt).2
  have hI0 : Inv (hi - lo) wm2 := by
    refine hInv_init wm2 fun a ha => ?_
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  refine hReject_seq_right hw _ wStmt hs2 m1 r1 rem1 hwm1_lt' hp1 hh1 hz1 hpc12
    (by rw [hwm1, hom1]; exact hev2) ?_
  intro m2 r2 rem2 hp2 hh2 hz2 hpc2 hwm2 hom2 hrem2 _
  have hpcW : m2.pc + 5 * (compileMemStmt w wStmt).instrCount < 2 ^ w := by
    rw [hpc2, hpc1]
    simpa [hForRange, mSeqList, compileMemStmt, wStmt, body', incS, RStmt.instrCount,
      Nat.mul_add, Nat.add_assoc] using hpc
  have hpc_r0 : m2.pc + 10 < 2 ^ w := by
    simp [wStmt, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork,
      RStmt.instrCount] at hpcW
    omega
  have hev_r0 := hEvalRStmt_rReadWorkConst w R A u Dc 0 8 idxVar ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hidx.2 m2 r2 rem2 hp2 hh2
    (by rw [hwm2]; exact hwm2_lt idxVar) (by omega) hpc_r0
  let m2' : SeqMachine :=
    { regs := Function.update (Function.update m2.regs 8 idxVar) 0 (m2.workMem idxVar),
      pc := m2.pc + 10, padded := false, halted := none,
      workMem := m2.workMem, outMem := m2.outMem }
  have hpc_r1 : m2'.pc + 10 < 2 ^ w := by
    dsimp only [m2']
    simp [wStmt, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork,
      RStmt.instrCount] at hpcW
    omega
  have hev_r1 := hEvalRStmt_rReadWorkConst w R A u Dc 1 8 boundVar ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) hbnd.2 m2' (r2 + 12) (rem2 - 12) rfl rfl
    (by dsimp only [m2']; rw [hwm2]; exact hwm2_lt boundVar) (by omega) hpc_r1
  let mL0 : SeqMachine :=
    { regs := Function.update (Function.update m2'.regs 8 boundVar) 1 (m2'.workMem boundVar),
      pc := m2'.pc + 10, padded := false, halted := none,
      workMem := m2.workMem, outMem := m2.outMem }
  have hmL0_z : mL0.regs rZeroReg = 0 := by
    simp [mL0, m2', show rZeroReg ≠ 8 by decide, show rZeroReg ≠ 1 by decide,
      show rZeroReg ≠ 0 by decide, hz2]
  have hmL0_0 : mL0.regs 0 = mL0.workMem idxVar := by
    simp [mL0, m2', show (0 : Fin 16) ≠ 8 by decide, show (0 : Fin 16) ≠ 1 by decide,
      Function.update_self]
  have hmL0_1 : mL0.regs 1 = mL0.workMem boundVar := by simp [mL0, m2', Function.update_self]
  have hpc_L0 : mL0.pc + 5 * (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w body',
      rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8])).instrCount < 2 ^ w := by
    dsimp only [mL0, m2']
    simp only [wStmt, compileMemStmt, rSeqList, rReadWorkConst, rImm, rLoadWork,
      RStmt.instrCount] at hpcW ⊢
    omega
  rw [show compileMemStmt w wStmt =
      .seq (rReadWorkConst 0 idxVar 8) (.seq (rReadWorkConst 1 boundVar 8)
        (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w body',
          rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8]))) from rfl]
  rw [evalRStmt_seq, hev_r0]
  dsimp only
  rw [evalRStmt_seq, hev_r1]
  dsimp only
  suffices hLoop : ∀ (j n : ℕ) (mL : SeqMachine) (rL remL : ℕ),
      j ≤ k → n = hi - lo - (k - j) → mL.padded = false → mL.halted = none →
      mL.regs rZeroReg = 0 → (∀ a, mL.workMem a < 2 ^ w) →
      Inv n mL.workMem → mL.regs 0 = mL.workMem idxVar → mL.regs 1 = mL.workMem boundVar →
      j * (stepCost + 150) + (12 + remNeed) ≤ remL → mL.pc = mL0.pc →
      evalRStmt w R A u Dc (fun _ => false) (RStmt.whileLt 0 1 (rSeqList [compileMemStmt w body',
        rReadWorkConst 0 idxVar 8, rReadWorkConst 1 boundVar 8])) mL rL remL = none by
    refine hLoop k (hi - lo) mL0 (r2 + 12 + 12) (rem2 - 12 - 12) le_rfl (by omega) rfl rfl
      hmL0_z (by rw [hwm2]; exact hwm2_lt) (by rw [hwm2]; exact hI0) hmL0_0 hmL0_1
      (by omega) rfl
  intro j
  induction j with
  | zero =>
    intro n mL rL remL hjk hn hpL hhL hzL hwmL hIL hr0L hr1L hremL hpcL
    subst hn
    have hinv_k := hInv_lo (hi - lo - k) mL.workMem hIL
    have hltL : mL.workMem idxVar < mL.workMem boundVar := by
      rw [hinv_k.1]; exact hinv_k.2.2 (by omega)
    refine hEvalRStmt_whileLt_inner_reject_now w R A u Dc idxVar boundVar body' mL rL remL hpL
      hhL hr0L hr1L hltL (by omega) (by rw [hpcL]; exact hpc_L0) (fun m1 r1 hp1 hh1 hz1 hpc1
        hwm1 _ => ?_) hzL
    have hIL1 : Inv (hi - lo - k) m1.workMem := by rw [hwm1]; exact hIL
    have hwm1' : ∀ a, m1.workMem a < 2 ^ w := by rw [hwm1]; exact hwmL
    have hpc_s : m1.pc + 5 * (compileMemStmt w sBody).instrCount < 2 ^ w := by
      rw [hpc1, hpcL]
      simp [body', compileMemStmt, rSeqList, RStmt.instrCount] at hpc_L0 ⊢
      omega
    exact hEvalRStmt_compileMemStmt_seq_left w R A u Dc sBody incS m1 r1 (remL - 12)
      (hRejBody m1 r1 (remL - 12) hp1 hh1 hz1 hwm1' hIL1 (by omega) hpc_s)
  | succ j ih =>
    intro n mL rL remL hjk hn hpL hhL hzL hwmL hIL hr0L hr1L hremL hpcL
    have hstep_le : stepCost + 150 ≤ (j + 1) * (stepCost + 150) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
    have hmul_j : (j + 1) * (stepCost + 150) = j * (stepCost + 150) + (stepCost + 150) :=
      Nat.succ_mul j _
    have hkn : hi - lo - k < n := by omega
    have hn_pos : 0 < n := by omega
    have hinv_n := hInv_lo n mL.workMem hIL
    have hltL : mL.workMem idxVar < mL.workMem boundVar := by
      rw [hinv_n.1]; exact hinv_n.2.2 hn_pos
    obtain ⟨wmS, omS, remS, hevS, hremS, hidxS, hbndS, hInext⟩ :=
      hStep n mL.workMem mL.outMem (remL - 12) hkn hIL hwmL (by omega)
    have hwmS_lt :=
      (evalMemStmt_props w R A u Dc (by omega) (remL - 12) _ mL.workMem mL.outMem wmS omS remS
        hevS hwmL).2
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hidx1_lt : mL.workMem idxVar + 1 < 2 ^ w := by
      have := hinv_n.1
      have := hinv_n.2.2 hn_pos
      omega
    have heinc : evalHExpr w R A Dc wmS (.bin .add (.var idxVar) (.const 1)) =
        some (mL.workMem idxVar + 1) := by
      simp [evalHExpr, hidxS, evalMemBinOp, ramWordMask, Nat.mod_eq_of_lt h1_w,
        Nat.mod_eq_of_lt hidx1_lt]
    obtain ⟨wmInc, remInc, hevInc, hremInc, hvalInc, hfrInc⟩ :=
      evalMemStmt_hAssign (by omega) (dst := idxVar) (e := .bin .add (.var idxVar) (.const 1))
        (om := omS) (rem := remS) (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hwmS_lt
        ⟨trivial, trivial⟩ heinc
        (show hExprCost w (.bin .add (.var idxVar) (.const 1)) + 24 ≤ remS by
          dsimp only [hExprCost]; omega)
    have hI2 : Inv (n - 1) wmInc := by
      refine hInv_frame (n - 1) (Function.update wmS idxVar (mL.workMem idxVar + 1)) wmInc
        (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hvalInc]
      · rw [Function.update_of_ne hia, hfrInc a ha hia]
    have hwmInc_lt :=
      (evalMemStmt_props w R A u Dc (by omega) remS _ wmS omS wmInc omS remInc hevInc
        hwmS_lt).2
    have hevB := hMemStmt_seq_eq (by omega) hwmL hevS hevInc
    refine hEvalRStmt_whileLt_inner_reject_step w R A u Dc hw idxVar boundVar body' hidx.2
      hbnd.2 hsBody' mL rL remL hwmL hpL hhL hzL hr0L hr1L hltL (by omega)
      (by rw [hpcL]; exact hpc_L0) hevB (by dsimp only [hExprCost] at hremInc; omega)
      (fun mNext rNext remNext hpN hhN hzN hpcN
        hwmN _ hr0N hr1N hremN _ => ?_)
    have hn_eq : n - 1 = hi - lo - (k - j) := by omega
    refine ih (n - 1) mNext rNext remNext (by omega) hn_eq hpN hhN hzN
      (by rw [hwmN]; exact hwmInc_lt) (by rw [hwmN]; exact hI2)
      (by rw [hwmN]; exact hr0N) (by rw [hwmN]; exact hr1N)
      (by have : 108 ≤ 120 := by decide
          dsimp only [hExprCost] at hremInc
          omega)
      (by rw [hpcN, hpcL])

/-! #### Runtime `S1` Check, Indexing, and Sizing Proofs -/

structure S1ArithOK {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    (w maxA : ℕ) : Prop where
  max1_lt : maxA + 1 < 2 ^ (w - 1)
  maxSq_lt : maxA ^ 2 < 2 ^ (w - 1)
  normCap_lt : (∑ i : N.I, S.pInv i) * maxA ^ 2 < 2 ^ (w - 1)
  cd2_lt : 2 * (E.C_d * (maxA + 1)) < 2 ^ (w - 1)
  j0M_lt : E.T.j₀ * E.T.M_nat < 2 ^ (w - 1)
  binMul_lt : E.C_d * (maxA + 1) * (E.T.j₀ * E.T.M_nat) < 2 ^ (w - 1)
  binSq_lt : (E.C_d * (maxA + 1) * (E.T.j₀ * E.T.M_nat)) ^ 2 < 2 ^ w
  sm_lt : E.P.W.sm < 2 ^ (w - 1)
  smMul_lt : E.C_d * (maxA + 1) * E.T.j₀ * E.P.W.sm < 2 ^ w
  Sm_lt : E.P.W.Sm < 2 ^ (w - 1)
  SmMul_lt : E.C_d * (maxA + 1) * E.T.j₀ * E.P.W.Sm < 2 ^ w
  smSM_lt : E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm) < 2 ^ (w - 1)
  ssSq_lt : (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) ^ 2 < 2 ^ (w - 1)
  enQ_lt : (∑ e : N.E, S.qMul e) *
    (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) ^ 2 < 2 ^ w
  enH_lt : S.hScale * ((∑ i : N.I, S.pInv i) * maxA ^ 2) + S.qScale * E.C0_nat < 2 ^ w
  c0_lt : E.C0_nat < 2 ^ (w - 1)
  nI_lt : Fintype.card N.I < 2 ^ (w - 1)
  gINI_lt : (gIList N E.T.KI).length * Fintype.card N.I < 2 ^ w
  dVec_lt : ∀ gI ∈ gIList N E.T.KI, ∀ i,
    E.T.d_vec gI i < 2 ^ (w - 1) ∧ E.C_d * (maxA + 1) * E.T.j₀ * E.T.d_vec gI i < 2 ^ w
  ib2_lt : 2 * E.P.W.ib < w - 1
  ibPow_lt : E.C_d * (maxA + 1) * E.T.j₀ * 2 ^ E.P.W.ib < 2 ^ w
  ibSq_lt : (E.C_d * (maxA + 1) * E.T.j₀ * 2 ^ E.P.W.ib) ^ 2 < 2 ^ (w - 1)
  pwb_lt : pickWidthBound (pickConstsOf E.T E.P.W.ib) (E.C_d * (maxA + 1) * E.T.j₀) <
    2 ^ (w - 1)

lemma s1NormSq_le_cap {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') {a : N.I → ℕ} {maxA : ℕ} (ha : ∀ i, a i ≤ maxA) :
    S.normSqNat a ≤ (∑ i : N.I, S.pInv i) * maxA ^ 2 := by
  unfold ExactRatNormSpec.normSqNat
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha i) 2)

lemma evalMemStmt_mSeqList_append {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (xs ys : List MemStmt) (_ : xs ≠ []) (_ : ys ≠ [])
      (wm om wm1 om1 wm2 om2 : ℕ → ℕ) (rem rem1 rem2 : ℕ),
      (∀ a, wm a < 2 ^ w) →
      evalMemStmt w R A u Dc (mSeqList xs) wm om rem = some (wm1, om1, rem1) →
      evalMemStmt w R A u Dc (mSeqList ys) wm1 om1 rem1 = some (wm2, om2, rem2) →
      evalMemStmt w R A u Dc (mSeqList (xs ++ ys)) wm om rem = some (wm2, om2, rem2)
  | [], _, hxs, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hxs
  | [x], ys, _, hys, wm, om, wm1, om1, wm2, om2, rem, rem1, rem2, hwm, h1, h2 => by
    have hcons : mSeqList ([x] ++ ys) = MemStmt.seq x (mSeqList ys) := by
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' => rfl
    rw [hcons]
    exact hMemStmt_seq_eq hw hwm h1 h2
  | x1 :: x2 :: xs', ys, _, hys, wm, om, wm1, om1, wm2, om2, rem, rem1, rem2, hwm, h1, h2 => by
    have hx2 : mSeqList (x1 :: x2 :: xs') = MemStmt.seq x1 (mSeqList (x2 :: xs')) := rfl
    have happ : mSeqList ((x1 :: x2 :: xs') ++ ys) =
        MemStmt.seq x1 (mSeqList ((x2 :: xs') ++ ys)) := rfl
    rw [hx2, evalMemStmt] at h1
    cases hx : evalMemStmt w R A u Dc x1 wm om rem with
    | none => rw [hx] at h1; cases h1
    | some st =>
      rcases st with ⟨wmx, omx, remx⟩
      rw [hx] at h1
      dsimp only at h1
      have hprops := evalMemStmt_props w R A u Dc hw rem _ wm om wmx omx remx hx hwm
      rw [dif_pos hprops.1] at h1
      have hwx : ∀ a, wmx a < 2 ^ w := hprops.2
      have ih := evalMemStmt_mSeqList_append hw (x2 :: xs') ys (List.cons_ne_nil _ _) hys
        wmx omx wm1 om1 wm2 om2 remx rem1 rem2 hwx h1 h2
      rw [happ]
      exact hMemStmt_seq_eq hw hwm hx ih

private lemma evalMemStmt_rem_mono {w R A u : ℕ} {Dc : ℕ → ℕ} :
    ∀ (rem₁ : ℕ) (ms : MemStmt) (wm om wm' om' : ℕ → ℕ) (rem₁' rem₂ : ℕ),
      rem₁ ≤ rem₂ →
      evalMemStmt w R A u Dc ms wm om rem₁ = some (wm', om', rem₁') →
      rem₁' ≤ rem₁ ∧
      ∃ rem₂', evalMemStmt w R A u Dc ms wm om rem₂ = some (wm', om', rem₂') ∧
        rem₁' ≤ rem₂' ∧ rem₂' ≤ rem₂ := by
  intro rem₁
  induction rem₁ using Nat.strong_induction_on with
  | _ rem₁ ihRem =>
    intro ms
    induction ms with
    | nop =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      rw [evalMemStmt] at hev ⊢
      cases hev
      exact ⟨le_rfl, rem₂, rfl, hle, le_rfl⟩
    | setConst _ _ | copy _ _ | loadInd _ _ | storeInd _ _
    | loadDescr _ _ | storeOut _ _ | assertNZ _ =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      simp only [evalMemStmt] at hev ⊢
      split_ifs at hev with h1
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩
      split_ifs with h2
      · omega
      · exact ⟨Nat.sub_le _ _, _, rfl, by omega, Nat.sub_le _ _⟩
    | binOp op dst a b =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      cases op <;> simp only [evalMemStmt] at hev ⊢ <;>
        (split_ifs at hev with hc1
         rw [if_neg (by omega)]
         cases hbin : evalMemBinOp w _ (wm a) (wm b) with
         | none => rw [hbin] at hev; cases hev
         | some v =>
           rw [hbin] at hev
           simp only [Option.some.injEq, Prod.mk.injEq] at hev
           rcases hev with ⟨rfl, rfl, rfl⟩
           exact ⟨Nat.sub_le _ _, _, rfl, by omega, Nat.sub_le _ _⟩)
    | ifZero c s1 s2 _ _ =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      rw [evalMemStmt] at hev ⊢
      split_ifs at hev with h24 hc
      · obtain ⟨h1, rem₂', hev2, h12, h2⟩ :=
          ihRem (rem₁ - 18) (by omega) s1 wm om wm' om' rem₁' (rem₂ - 18) (by omega) hev
        rw [if_neg (by omega), if_pos hc]
        exact ⟨by omega, rem₂', hev2, h12, by omega⟩
      · cases hs2 : evalMemStmt w R A u Dc s2 wm om (rem₁ - 24) with
        | none => rw [hs2] at hev; cases hev
        | some res =>
          rcases res with ⟨w1, o1, r1⟩
          rw [hs2] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          obtain ⟨h1, rem₂', hev2, h12, h2⟩ :=
            ihRem (rem₁ - 24) (by omega) s2 wm om w1 o1 r1 (rem₂ - 24) (by omega) hs2
          rw [if_neg (by omega), if_neg hc, hev2]
          exact ⟨by omega, rem₂', rfl, h12, by omega⟩
    | whileLt idx bnd s _ =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      rw [evalMemStmt] at hev ⊢
      split_ifs at hev with h36 hlt
      · cases hbody : evalMemStmt w R A u Dc s wm om (rem₁ - 36) with
        | none => rw [hbody] at hev; cases hev
        | some res =>
          rcases res with ⟨w1, o1, r1⟩
          rw [hbody] at hev
          dsimp only at hev
          split_ifs at hev with hrem1
          obtain ⟨hr1_le, r2, hbody2, hr12, hr2_le⟩ :=
            ihRem (rem₁ - 36) (by omega) s wm om w1 o1 r1 (rem₂ - 36) (by omega) hbody
          obtain ⟨hr1'_le, rem₂', hev2, h12, h2_le⟩ :=
            ihRem (r1 - 30) (by omega) (.whileLt idx bnd s) w1 o1 wm' om' rem₁' (r2 - 30)
              (by omega) hev
          rw [dif_neg (by omega), if_pos hlt, hbody2]
          dsimp only
          rw [dif_neg (by omega)]
          exact ⟨by omega, rem₂', hev2, h12, by omega⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        rw [dif_neg (by omega), if_neg hlt]
        exact ⟨Nat.sub_le _ _, rem₂ - 36, rfl, by omega, Nat.sub_le _ _⟩
    | seq s1 s2 ih1 ih2 =>
      intro wm om wm' om' rem₁' rem₂ hle hev
      rw [evalMemStmt] at hev ⊢
      cases h1 : evalMemStmt w R A u Dc s1 wm om rem₁ with
      | none => rw [h1] at hev; cases hev
      | some res =>
        rcases res with ⟨w1, o1, r1⟩
        rw [h1] at hev
        dsimp only at hev
        split_ifs at hev with hle1
        obtain ⟨hr1_le, r2, h2, hr12, hr2_le⟩ := ih1 wm om w1 o1 r1 rem₂ hle h1
        have ⟨hr2'_le, rem₂', hev2, h12, h2_le⟩ :=
          if hlt : r1 < rem₁ then ihRem r1 hlt s2 w1 o1 wm' om' rem₁' r2 hr12 hev
          else by
            have hr1 : r1 = rem₁ := by omega
            subst hr1
            exact ih2 w1 o1 wm' om' rem₁' r2 hr12 hev
        rw [h2]
        dsimp only
        rw [dif_pos hr2_le]
        exact ⟨by omega, rem₂', hev2, h12, by omega⟩

lemma hReject_mSeqList_append_right {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 2 ≤ w) :
    ∀ (xs ys : List MemStmt) (_ : xs ≠ []) (_ : ys ≠ [])
      (_ : (mSeqList xs).AllSlotsLt (2 ^ w))
      (m : SeqMachine) (r rem : ℕ)
      (_ : ∀ a, m.workMem a < 2 ^ w) (_ : m.padded = false) (_ : m.halted = none)
      (_ : m.regs rZeroReg = 0)
      (_ : m.pc + 5 * (compileMemStmt w (mSeqList (xs ++ ys))).instrCount < 2 ^ w)
      {wm' om' : ℕ → ℕ} {rem' : ℕ}
      (_ : evalMemStmt w R A u Dc (mSeqList xs) m.workMem m.outMem rem = some (wm', om', rem'))
      (_ : ∀ m1 r1 rem1, m1.padded = false → m1.halted = none → m1.regs rZeroReg = 0 →
        m1.pc = m.pc + 5 * (compileMemStmt w (mSeqList xs)).instrCount →
        m1.workMem = wm' → m1.outMem = om' → rem' ≤ rem1 → rem1 ≤ rem →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (mSeqList ys)) m1 r1 rem1 =
          none),
      evalRStmt w R A u Dc (fun _ => false)
        (compileMemStmt w (mSeqList (xs ++ ys))) m r rem = none := by
  intro xs
  induction xs with
  | nil =>
    intro ys hxs
    exact absurd rfl hxs
  | cons x1 rest ih =>
    intro ys _ hys hsx m r rem hwm hp0 hh0 hz0 hpc wm' om' rem' hevp hq
    cases rest with
    | nil =>
      have hcons : mSeqList ([x1] ++ ys) = MemStmt.seq x1 (mSeqList ys) := by
        cases ys with
        | nil => exact absurd rfl hys
        | cons y ys' => rfl
      rw [hcons] at hpc ⊢
      exact hReject_seq_right hw x1 (mSeqList ys) hsx m r rem hwm hp0 hh0 hz0 hpc hevp hq
    | cons x2 xs' =>
      have hx2 : mSeqList (x1 :: x2 :: xs') = MemStmt.seq x1 (mSeqList (x2 :: xs')) := rfl
      have happ : mSeqList ((x1 :: x2 :: xs') ++ ys) =
          MemStmt.seq x1 (mSeqList ((x2 :: xs') ++ ys)) := rfl
      rw [hx2] at hsx hevp
      rw [happ] at hpc ⊢
      rw [evalMemStmt] at hevp
      cases hx : evalMemStmt w R A u Dc x1 m.workMem m.outMem rem with
      | none => rw [hx] at hevp; cases hevp
      | some st =>
        rcases st with ⟨wmx, omx, remx⟩
        rw [hx] at hevp
        dsimp only at hevp
        have hx_le : remx ≤ rem := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem
          wmx omx remx hx hwm).1
        rw [dif_pos hx_le] at hevp
        refine hReject_seq_right hw x1 (mSeqList ((x2 :: xs') ++ ys)) hsx.1 m r rem
          hwm hp0 hh0 hz0 hpc hx (fun m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 hom1 hrem1 hle1 => ?_)
        have hwm1_lt : ∀ a, m1.workMem a < 2 ^ w := by
          rw [hwm1]
          exact (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wmx omx remx hx
            hwm).2
        have hpc1_app : m1.pc + 5 * (compileMemStmt w (mSeqList ((x2 :: xs') ++ ys))).instrCount <
            2 ^ w := by
          rw [hpc1]
          simpa [compileMemStmt, RStmt.instrCount, Nat.mul_add, Nat.add_assoc] using hpc
        obtain ⟨_, rem1', hev1', hrem_le, _⟩ :=
          evalMemStmt_rem_mono remx (mSeqList (x2 :: xs')) wmx omx wm' om' rem' rem1 hrem1 hevp
        refine ih ys (List.cons_ne_nil _ _) hys hsx.2
          m1 r1 rem1 hwm1_lt hp1 hh1 hz1 hpc1_app (by rw [hwm1, hom1]; exact hev1')
          (fun m2 r2 rem2 hp2 hh2 hz2 hpc2 hwm2 hom2 hrem2 hle2 => ?_)
        refine hq m2 r2 rem2 hp2 hh2 hz2 ?_ hwm2 hom2 (le_trans hrem_le hrem2)
          (le_trans hle2 hle1)
        rw [hpc2, hpc1, hx2]
        simp [compileMemStmt, RStmt.instrCount, Nat.mul_add, Nat.add_assoc]

private lemma evalHExpr_var_eq {w R A : ℕ} {Dc : ℕ → ℕ} {wm : ℕ → ℕ} {s v : ℕ}
    (h : wm s = v) : evalHExpr w R A Dc wm (eV s) = some v := by
  rw [evalHExpr, h]

lemma hS1NormSq_spec {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr aPtr : ℕ} (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hAP : wm dvS1APtr = aPtr)
    (a : N.I → ℕ)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (hBound : S.normSqNat a < 2 ^ (w - 1) ∧ (maxDem N a) ^ 2 < 2 ^ (w - 1)) :
    let nI := Fintype.card N.I
    let loopStmt : MemStmt :=
      hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))
        (mSeqList
          [ hAssign dvTmp1 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
            hIfZero (eUlt (eV dvTmp3) (eV dvTmp1)) .nop (hAssign dvTmp3 (eV dvTmp1)),
            hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr)))
              (eV dvI))),
            hAssign dvAcc1
              (eAdd (eV dvAcc1) (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1)))) ])
    ∀ rem, wm dvAcc1 = 0 → wm dvTmp3 = 0 →
      216 + nI * (1600 + 420 * w) ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc loopStmt wm om rem = some (wm', om, rem') ∧
        rem - (216 + nI * (1600 + 420 * w)) ≤ rem' ∧
        wm' dvAcc1 = S.normSqNat a ∧
        wm' dvTmp3 = maxDem N a ∧
        (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1] → wm' x = wm x) := by
  intro nI loopStmt rem hacc0 hmx0 hrem
  have h_lt : ∀ (c : ℕ), c < 200 → c < 2 ^ w := fun _ hc => lt_of_lt_of_le hc h200
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hnI_w : nI < 2 ^ w := by dsimp only [nI]; rw [← hS1.hdr_nI]; exact hwm _
  let pTerm : ℕ → ℕ := fun j =>
    if h : j < nI then S.pInv ((iIdx N).symm ⟨j, h⟩) * a ((iIdx N).symm ⟨j, h⟩) ^ 2 else 0
  let pSum : ℕ → ℕ := fun k => ((List.range k).map pTerm).sum
  let pMax : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun acc j =>
      if h : j < nI then max acc (a ((iIdx N).symm ⟨j, h⟩)) else acc) 0
  have hpSum_sub : ∀ k, pSum k =
      ∑ j ∈ (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k), pTerm j.val := by
    intro k
    induction k with
    | zero => simp [pSum]
    | succ k ih =>
      dsimp only [pSum]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      change pSum k + pTerm k = _
      rw [ih]
      by_cases hkn : k < nI
      · have hf : (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k + 1) =
            insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hf, Finset.sum_insert (by simp)]; ring
      · have hf : (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k + 1) =
            (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hf, show pTerm k = 0 from by simp [pTerm, hkn], add_zero]
  have hpSum_le : ∀ k ≤ nI, pSum k ≤ S.normSqNat a := by
    intro k _
    have hsplit : S.normSqNat a = ∑ j : Fin nI, pTerm j.val := by
      unfold ExactRatNormSpec.normSqNat
      rw [← (iIdx N).symm.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by simp [pTerm]
    rw [hsplit, hpSum_sub k]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hpSum_all : pSum nI = S.normSqNat a := by
    have hfilt : (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < nI) = Finset.univ := by
      ext j; simp
    rw [hpSum_sub nI, hfilt]
    unfold ExactRatNormSpec.normSqNat
    rw [← (iIdx N).symm.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by simp [pTerm]
  have hpMax_all : pMax nI = maxDem N a := by
    let g := fun acc j => if h : j < nI then max acc (a ((iIdx N).symm ⟨j, h⟩)) else acc
    have hfold : ∀ k ≤ nI, (List.range k).foldl g 0 =
        ((Finset.univ : Finset (Fin nI)).filter fun j => j.val < k).sup
          (fun j => a ((iIdx N).symm j)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hk)]
        have hf : (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k + 1) =
            insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin nI)).filter (fun j => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hf, Finset.sup_insert]
        dsimp only [g]
        rw [dif_pos (by omega : k < nI), max_comm]
    have hfilt : (Finset.univ : Finset (Fin nI)).filter (fun j => j.val < nI) = Finset.univ := by
      ext j; simp
    dsimp only [pMax]
    rw [hfold nI le_rfl, hfilt]
    unfold maxDem
    exact le_antisymm
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ ((iIdx N).symm j)))
      (Finset.sup_le fun i _ => by
        simpa using Finset.le_sup (f := fun j => a ((iIdx N).symm j)) (Finset.mem_univ (iIdx N i)))
  let kept : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1]
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nI ∧ wm' dvIBnd = nI ∧ wm' dvI = nI - n ∧
    wm' dvAcc1 = pSum (nI - n) ∧ wm' dvTmp3 = pMax (nI - n) ∧
    (∀ x, 32 ≤ x → x ∉ kept → wm' x = wm x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, ha1, ht3, hoth⟩
    refine ⟨hn, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [← heq dvIBnd (by decide)]; exact hb
    · rw [← heq dvI (by decide)]; exact hi
    · rw [← heq dvAcc1 (by decide)]; exact ha1
    · rw [← heq dvTmp3 (by decide)]; exact ht3
    · rw [← heq x hx]; exact hoth x hx hnot
  have hInv_init : ∀ wm2, (∀ x, 32 ≤ x → wm2 x =
      Function.update (Function.update wm dvI 0) dvIBnd nI x) → Inv (nI - 0) wm2 := by
    intro wm2 h2
    refine ⟨by omega, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 dvAcc1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hacc0, Nat.sub_zero, Nat.sub_self]; simp [pSum]
    · rw [h2 dvTmp3 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hmx0, Nat.sub_zero, Nat.sub_self]; simp [pMax]
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [kept, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [kept, h])
      rw [h2 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInv_lo : ∀ n wm', Inv n wm' → wm' dvIBnd = nI ∧ wm' dvI = nI - n ∧
      (0 < n → wm' dvI < nI) := fun n wm' ⟨hn, hb, hi, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStep : ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ x, wm' x < 2 ^ w) →
      1426 + 420 * w ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp1 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
              hIfZero (eUlt (eV dvTmp3) (eV dvTmp1)) .nop (hAssign dvTmp3 (eV dvTmp1)),
              hAssign dvTmp2 (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr)))
                (eV dvI))),
              hAssign dvAcc1
                (eAdd (eV dvAcc1) (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1)))) ])
          wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - (1426 + 420 * w) ≤ rem1 ∧
        wm1 dvI = wm' dvI ∧ wm1 dvIBnd = wm' dvIBnd ∧
        Inv (n - 1) (Function.update wm1 dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', ha1', ht3', hoth'⟩ hwm' hrem'
    let k := nI - n
    have hk_lt : k < nI := by omega
    have hk_succ : nI - (n - 1) = k + 1 := by omega
    have hnot_ge : ∀ m, 200 ≤ m → m ∉ kept := fun m hm h => by
      simp only [kept, List.mem_cons, List.not_mem_nil, or_false,
        dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1] at h
      omega
    have hnot_tbl : basePtr + s1OffPInvPtr ∉ kept := hnot_ge _ (by omega)
    have hnot_a : aPtr + k ∉ kept := hnot_ge _ (by omega)
    have hTbl' : wm' dvTblPtr = basePtr := (hoth' dvTblPtr (by decide) (by decide)).trans hTbl
    have hAP' : wm' dvS1APtr = aPtr := (hoth' dvS1APtr (by decide) (by decide)).trans hAP
    have ha_k : wm' (aPtr + k) = a ((iIdx N).symm ⟨k, hk_lt⟩) :=
      (hoth' (aPtr + k) (by omega) hnot_a).trans (ha ⟨k, hk_lt⟩)
    have hpInvP : wm' (basePtr + s1OffPInvPtr) = wm (basePtr + s1OffPInvPtr) :=
      hoth' (basePtr + s1OffPInvPtr) (by omega) hnot_tbl
    have hnot_pi : wm (basePtr + s1OffPInvPtr) + k ∉ kept :=
      hnot_ge _ (by have := hS1.pInvPtr_ge; omega)
    have hpInv_k : wm' (wm (basePtr + s1OffPInvPtr) + k) = S.pInv ((iIdx N).symm ⟨k, hk_lt⟩) :=
      (hoth' _ (by have := hS1.pInvPtr_ge; omega) hnot_pi).trans (hS1.pInv_eq ⟨k, hk_lt⟩)
    have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
      dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
    have hBaseW : basePtr + s1OffPInvPtr < 2 ^ w := by
      dsimp only [s1OffPInvPtr, s1HdrSize] at *; omega
    have hAKW : aPtr + k < 2 ^ w := by omega
    have hPIW : wm (basePtr + s1OffPInvPtr) + k < 2 ^ w := by
      have hplt := hS1.pInvPtr_lt; omega
    have hae : evalHExpr w R A Dc wm' (eAdd (eV dvS1APtr) (eV dvI)) = some (aPtr + k) :=
      evalHExpr_add (evalHExpr_var_eq hAP') (evalHExpr_var_eq hi') hAKW
    have he1 : evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvS1APtr) (eV dvI))) =
        some (a ((iIdx N).symm ⟨k, hk_lt⟩)) := by
      rw [evalHExpr, hae]; exact congrArg some ha_k
    have hl1 : (eLoad (eAdd (eV dvS1APtr) (eV dvI))).LoadsGe 32 w R A Dc wm' :=
      ⟨⟨trivial, trivial⟩, aPtr + k, hae, by omega⟩
    obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp1)
        (e := eLoad (eAdd (eV dvS1APtr) (eV dvI))) (om := om') (rem := rem')
        (by decide) ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
        hwm' hl1 he1
        (show hExprCost w (eLoad (eAdd (eV dvS1APtr) (eV dvI))) + 24 ≤ rem' by
          simp only [hExprCost]; omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om' wm1 om' rem1 hev1
      hwm').2
    have hm1_t3 : wm1 dvTmp3 = pMax k := (hfr1 dvTmp3 (by decide) (by decide)).trans ht3'
    have heUlt : evalHExpr w R A Dc wm1 (eUlt (eV dvTmp3) (eV dvTmp1)) =
        some (if pMax k < a ((iIdx N).symm ⟨k, hk_lt⟩) then 1 else 0) :=
      evalHExpr_ult (evalHExpr_var_eq hm1_t3) (evalHExpr_var_eq hv1)
    obtain ⟨wm2a, rem2a, hev2a, hrem2a, hwm2a_lt, hfr2a⟩ :=
      hRun_hIfZero (by omega) (e := eUlt (eV dvTmp3) (eV dvTmp1))
        (sThen := .nop) (sElse := hAssign dvTmp3 (eV dvTmp1)) (om := om') (rem := rem1)
        (by decide) ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
        hwm1_lt ⟨trivial, trivial⟩ heUlt
        (show hExprCost w (eUlt (eV dvTmp3) (eV dvTmp1)) + 24 ≤ rem1 by
          simp only [hExprCost] at hrem1 ⊢; omega)
    have hmx_next : pMax (k + 1) = max (pMax k) (a ((iIdx N).symm ⟨k, hk_lt⟩)) := by
      dsimp only [pMax]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        dif_pos (by omega : k < nI)]
    obtain ⟨wm2, rem2, hev2, hrem2, hv2_t3, hfr2⟩ :
        ∃ wm2 rem2,
          evalMemStmt w R A u Dc (hIfZero (eUlt (eV dvTmp3) (eV dvTmp1)) .nop
            (hAssign dvTmp3 (eV dvTmp1))) wm1 om' rem1 = some (wm2, om', rem2) ∧
          rem1 - 162 ≤ rem2 ∧
          wm2 dvTmp3 = pMax (k + 1) ∧
          (∀ x, 32 ≤ x → x ≠ dvTmp3 → wm2 x = wm1 x) := by
      by_cases hlt_mx : pMax k < a ((iIdx N).symm ⟨k, hk_lt⟩)
      · rw [if_pos hlt_mx, if_neg (by decide)] at hev2a
        have hv1_2a : wm2a dvTmp1 = a ((iIdx N).symm ⟨k, hk_lt⟩) :=
          (hfr2a dvTmp1 (by decide)).trans hv1
        obtain ⟨wm2, rem2, hev2', hrem2', hv2', hfr2'⟩ :=
          evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eV dvTmp1)
            (om := om') (rem := rem2a) (by decide) ⟨by decide, h_lt _ (by decide)⟩ hwm2a_lt
            trivial (evalHExpr_var_eq hv1_2a)
            (show hExprCost w (eV dvTmp1) + 24 ≤ rem2a by
              simp only [hExprCost] at hrem1 hrem2a ⊢; omega)
        refine ⟨wm2, rem2, hev2a.trans hev2', by
          simp only [hExprCost] at hrem2a hrem2'; omega, ?_, fun x hx hne => ?_⟩
        · rw [hv2', hmx_next, max_eq_right hlt_mx.le]
        · rw [hfr2' x hx hne, hfr2a x hx]
      · rw [if_neg hlt_mx, if_pos rfl, evalMemStmt] at hev2a
        refine ⟨wm2a, rem2a, hev2a, by simp only [hExprCost] at hrem2a; omega, ?_,
          fun x hx _ => hfr2a x hx⟩
        · rw [hfr2a dvTmp3 (by decide), hm1_t3, hmx_next, max_eq_left (not_lt.mp hlt_mx)]
    have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om' wm2 om' rem2 hev2
      hwm1_lt).2
    have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp3] → wm2 x = wm' x := fun x hx hnot => by
      have hx3 : x ≠ dvTmp3 := fun h => hnot (by simp [h])
      have hx1 : x ≠ dvTmp1 := fun h => hnot (by simp [h])
      exact (hfr2 x hx hx3).trans (hfr1 x hx hx1)
    have hTbl2 : wm2 dvTblPtr = basePtr := (hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl'
    have hI2 : wm2 dvI = k := (hkeep2 dvI (by decide) (by decide)).trans hi'
    have hpInvP2 : wm2 (basePtr + s1OffPInvPtr) = wm (basePtr + s1OffPInvPtr) :=
      (hkeep2 _ (by omega) (by
        intro h; rcases List.mem_cons.mp h with h | h
        · exact hnot_tbl (by simp [kept, h])
        · simp only [List.mem_singleton] at h; exact hnot_tbl (by simp [kept, h]))).trans hpInvP
    have hpInv2_k : wm2 (wm (basePtr + s1OffPInvPtr) + k) = S.pInv ((iIdx N).symm ⟨k, hk_lt⟩) :=
      (hkeep2 _ (by have := hS1.pInvPtr_ge; omega) (by
        intro h; rcases List.mem_cons.mp h with h | h
        · exact hnot_pi (by simp [kept, h])
        · simp only [List.mem_singleton] at h; exact hnot_pi (by simp [kept, h]))).trans hpInv_k
    have he3_in : evalHExpr w R A Dc wm2 (eAdd (eV dvTblPtr) (eC s1OffPInvPtr)) =
        some (basePtr + s1OffPInvPtr) := by
      have hc : evalHExpr w R A Dc wm2 (eC s1OffPInvPtr) = some s1OffPInvPtr := by
        simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt
          (show s1OffPInvPtr < 2 ^ w by dsimp only [s1OffPInvPtr]; omega)]
      exact evalHExpr_add (evalHExpr_var_eq hTbl2) hc hBaseW
    have he3_ld : evalHExpr w R A Dc wm2 (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))) =
        some (wm (basePtr + s1OffPInvPtr)) := by
      rw [evalHExpr, he3_in]
      exact congrArg some hpInvP2
    have he3_adr : evalHExpr w R A Dc wm2
        (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))) (eV dvI)) =
        some (wm (basePtr + s1OffPInvPtr) + k) :=
      evalHExpr_add he3_ld (evalHExpr_var_eq hI2) hPIW
    have he3 : evalHExpr w R A Dc wm2
        (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))) (eV dvI))) =
        some (S.pInv ((iIdx N).symm ⟨k, hk_lt⟩)) := by
      rw [evalHExpr, he3_adr]
      exact congrArg some hpInv2_k
    have hl3 : (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))) (eV dvI))).LoadsGe
        32 w R A Dc wm2 :=
      ⟨⟨⟨⟨trivial, trivial⟩, basePtr + s1OffPInvPtr, he3_in, by omega⟩, trivial⟩,
        wm (basePtr + s1OffPInvPtr) + k, he3_adr, by have := hS1.pInvPtr_ge; omega⟩
    obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp2)
        (e := eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffPInvPtr))) (eV dvI)))
        (om := om') (rem := rem2) (by decide)
        ⟨⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
        hwm2_lt hl3 he3
        (show hExprCost w _ + 24 ≤ rem2 by simp only [hExprCost] at hrem1 ⊢; omega)
    have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om' wm3 om' rem3 hev3
      hwm2_lt).2
    have hm3_acc : wm3 dvAcc1 = pSum k :=
      (hfr3 dvAcc1 (by decide) (by decide)).trans ((hkeep2 dvAcc1 (by decide) (by
        decide)).trans ha1')
    have hm3_t1 : wm3 dvTmp1 = a ((iIdx N).symm ⟨k, hk_lt⟩) :=
      (hfr3 dvTmp1 (by decide) (by decide)).trans ((hfr2 dvTmp1 (by decide) (by decide)).trans hv1)
    have ha_le_max : a ((iIdx N).symm ⟨k, hk_lt⟩) ≤ maxDem N a :=
      Finset.le_sup (Finset.mem_univ ((iIdx N).symm ⟨k, hk_lt⟩))
    have ha_sq_lt : a ((iIdx N).symm ⟨k, hk_lt⟩) * a ((iIdx N).symm ⟨k, hk_lt⟩) < 2 ^ (w - 1) := by
      have hsq : a ((iIdx N).symm ⟨k, hk_lt⟩) * a ((iIdx N).symm ⟨k, hk_lt⟩) ≤
          (maxDem N a) ^ 2 := by
        rw [← Nat.pow_two]; exact Nat.pow_le_pow_left ha_le_max 2
      omega
    have ha_lt_half : a ((iIdx N).symm ⟨k, hk_lt⟩) < 2 ^ (w - 1) :=
      lt_of_le_of_lt (Nat.le_mul_self _) ha_sq_lt
    have hpT_le : pTerm k ≤ S.normSqNat a := by
      have hp1 : pTerm k ≤ pSum (k + 1) := by
        dsimp only [pSum]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        omega
      exact hp1.trans (hpSum_le (k + 1) hk_lt)
    have hpT_eq : pTerm k = S.pInv ((iIdx N).symm ⟨k, hk_lt⟩) *
        (a ((iIdx N).symm ⟨k, hk_lt⟩) * a ((iIdx N).symm ⟨k, hk_lt⟩)) := by
      simp [pTerm, hk_lt, Nat.pow_two]
    have hpSum_next : pSum k + pTerm k = pSum (k + 1) := by
      dsimp only [pSum]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hsum_lt : pSum k + pTerm k < 2 ^ w := by
      rw [hpSum_next]
      exact lt_of_le_of_lt (hpSum_le (k + 1) hk_lt) (lt_of_lt_of_le hBound.1 h2w_half)
    have he4_sq : evalHExpr w R A Dc wm3 (eMul (eV dvTmp1) (eV dvTmp1)) =
        some (a ((iIdx N).symm ⟨k, hk_lt⟩) * a ((iIdx N).symm ⟨k, hk_lt⟩)) :=
      evalHExpr_mul (evalHExpr_var_eq hm3_t1) (evalHExpr_var_eq hm3_t1) (by omega) ha_lt_half
    have he4_mul : evalHExpr w R A Dc wm3
        (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1))) = some (pTerm k) := by
      rw [hpT_eq]
      exact evalHExpr_mul (evalHExpr_var_eq hv3) he4_sq
        (by rw [← hpT_eq]; exact lt_of_le_of_lt hpT_le (lt_of_lt_of_le hBound.1 h2w_half))
        ha_sq_lt
    have he4 : evalHExpr w R A Dc wm3
        (eAdd (eV dvAcc1) (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1)))) =
        some (pSum (k + 1)) := by
      rw [← hpSum_next]
      exact evalHExpr_add (evalHExpr_var_eq hm3_acc) he4_mul hsum_lt
    obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvAcc1)
        (e := eAdd (eV dvAcc1) (eMul (eV dvTmp2) (eMul (eV dvTmp1) (eV dvTmp1))))
        (om := om') (rem := rem3) (by decide)
        ⟨⟨by decide, h_lt _ (by decide)⟩,
         ⟨⟨by decide, h_lt _ (by decide)⟩,
          ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩⟩⟩
        hwm3_lt ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ he4
        (show hExprCost w _ + 24 ≤ rem3 by simp only [hExprCost] at hrem1 hrem3 ⊢; omega)
    have hseq34 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4
    have hseq234 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hseq34
    have hevAll := hMemStmt_seq_eq (by omega) hwm' hev1 hseq234
    have hm4_eq : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvAcc1] → wm4 x = wm' x := by
      intro x hx hnot
      have hx4 : x ≠ dvAcc1 := fun h => hnot (by simp [h])
      have hx3 : x ≠ dvTmp2 := fun h => hnot (by simp [h])
      exact (hfr4 x hx hx4).trans ((hfr3 x hx hx3).trans (hkeep2 x hx (fun h =>
        by simp only [List.mem_cons, List.not_mem_nil, or_false] at h
           rcases h with h | h <;> exact hnot (by simp [h]))))
    refine ⟨wm4, om', rem4, ?_, by simp only [hExprCost] at hrem1 hrem3 hrem4; omega,
      hm4_eq dvI (by decide) (by decide), hm4_eq dvIBnd (by decide) (by decide),
      ⟨by omega, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
    · simpa [mSeqList, MemStmt.seq] using hevAll
    · rw [Function.update_of_ne (by decide)]
      exact (hm4_eq dvIBnd (by decide) (by decide)).trans hb'
    · rw [Function.update_self, hi']; omega
    · rw [Function.update_of_ne (by decide), hv4, hk_succ]
    · rw [Function.update_of_ne (by decide)]
      have h4_t3 := hfr4 dvTmp3 (by decide) (by decide)
      have h3_t3 := hfr3 dvTmp3 (by decide) (by decide)
      rw [h4_t3, h3_t3, hv2_t3, hk_succ]
    · rw [Function.update_of_ne (fun h => hnot (by simp [kept, h]))]
      exact (hm4_eq x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [kept, h])).trans (hoth' x hx hnot)
  have hlo_ev : evalHExpr w R A Dc wm (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi_ev : ∀ wm1, (∀ a, 32 ≤ a → a ≠ dvI → wm1 a = wm a) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))).LoadsGe 32 w R A Dc wm1 ∧
      evalHExpr w R A Dc wm1 (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) = some nI := by
    intro wm1 h1
    have htbl1 : wm1 dvTblPtr = basePtr := (h1 dvTblPtr (by decide) (by decide)).trans hTbl
    have hni1 : wm1 (basePtr + s1OffNI) = nI :=
      (h1 (basePtr + s1OffNI) (by omega) (by dsimp only [dvI, s1OffNI]; omega)).trans hS1.hdr_nI
    have hbw : basePtr + s1OffNI < 2 ^ w := by
      have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
        dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
      dsimp only [s1OffNI, s1HdrSize] at *; omega
    have he_add : evalHExpr w R A Dc wm1 (eAdd (eV dvTblPtr) (eC s1OffNI)) =
        some (basePtr + s1OffNI) := by
      have hc : evalHExpr w R A Dc wm1 (eC s1OffNI) = some s1OffNI := by
        simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt
          (show s1OffNI < 2 ^ w by dsimp only [s1OffNI]; omega)]
      exact evalHExpr_add (evalHExpr_var_eq htbl1) hc hbw
    exact ⟨⟨⟨trivial, trivial⟩, basePtr + s1OffNI, he_add, by omega⟩,
      by rw [evalHExpr, he_add]; exact congrArg some hni1⟩
  dsimp only [loopStmt]
  obtain ⟨wm', om', rem', hevF, hremF, hIF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by decide, h_lt _ (by decide)⟩
      ⟨by decide, h_lt _ (by decide)⟩ (by decide) (eC 0)
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) _ (1426 + 420 * w)
      (by decide) (by decide) trivial ⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩
      wm om rem 0 nI hwm trivial hlo_ev hhi_ev (Nat.zero_le _) hnI_w Inv hInv_fr
      hInv_init hInv_lo hStep (by
        simp only [hExprCost, Nat.sub_zero]
        have : nI * (1426 + 420 * w + 174) = nI * (1600 + 420 * w) := by ring
        omega)
  have hom_eq : om' = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      refine ⟨hAssign_noStoreOut _ _, hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _),
        hAssign_noStoreOut _ _, hAssign_noStoreOut _ _⟩) hevF
  subst hom_eq
  rcases hIF with ⟨_, _, _, ha1F, ht3F, hothF⟩
  simp only [Nat.sub_zero] at ha1F ht3F
  exact ⟨wm', rem', hevF, by
    simp only [hExprCost, Nat.sub_zero] at hremF
    have : nI * (1426 + 420 * w + 174) = nI * (1600 + 420 * w) := by ring
    omega,
    ha1F.trans hpSum_all, ht3F.trans hpMax_all, hothF⟩

private lemma hS1DetKBlk_step {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {basePtr maxA : ℕ} (hBase200 : 200 ≤ basePtr)
    (hj0M_w : basePtr + s1OffJ0M < 2 ^ w) (hA : S1ArithOK S E w maxA)
    (a : N.I → ℕ) (hi0 : ℕ) (hhi0_le : hi0 ≤ E.C_d * (maxA + 1))
    (wm2 : ℕ → ℕ) (h2_tbl : wm2 dvTblPtr = basePtr)
    (h2_j0M : wm2 (basePtr + s1OffJ0M) = E.T.j₀ * E.T.M_nat)
    (h2_acc1 : wm2 dvAcc1 = S.normSqNat a) :
    let j0ME := eLoad (eAdd (eV dvTblPtr) (eC s1OffJ0M))
    let keptL : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4, dvTmp5]
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
      n ≤ w ∧ wm' dvIBnd = w ∧ wm' dvI = w - n ∧
      wm' dvTmp1 ≤ wm' dvTmp2 ∧ wm' dvTmp2 ≤ hi0 ∧
      wm' dvTmp2 - wm' dvTmp1 ≤ hi0 / 2 ^ (w - n) ∧
      (wm' dvTmp1 = 0 ∨ ((wm' dvTmp1 - 1) * (E.T.j₀ * E.T.M_nat)) ^ 2 < S.normSqNat a) ∧
      S.normSqNat a ≤ (wm' dvTmp2 * (E.T.j₀ * E.T.M_nat)) ^ 2 ∧
      (∀ x, 32 ≤ x → x ∉ keptL → wm' x = wm2 x)
    ∀ n wm' om' rem', 0 < n → Inv n wm' → (∀ x, wm' x < 2 ^ w) →
      228 * w + 924 ≤ rem' →
      ∃ wm3 om3 rem3,
        evalMemStmt w R A u Dc
          (hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop
            (mSeqList
              [ hAssign dvTmp4 (eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)),
                hAssign dvTmp5 (eMul (eV dvTmp4) j0ME),
                hAssign dvTmp5 (eMul (eV dvTmp5) (eV dvTmp5)),
                hIfZero (eUlt (eV dvTmp5) (eV dvAcc1))
                  (hAssign dvTmp2 (eV dvTmp4))
                  (hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1))) ]))
          wm' om' rem' = some (wm3, om3, rem3) ∧
        rem' - (228 * w + 924) ≤ rem3 ∧
        wm3 dvI = wm' dvI ∧ wm3 dvIBnd = wm' dvIBnd ∧
        Inv (n - 1) (Function.update wm3 dvI (wm' dvI + 1)) := by
  intro j0ME keptL Inv
  have h_lt : ∀ (c : ℕ), c < 200 → c < 2 ^ w := fun _ hc => lt_of_lt_of_le hc h200
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hnot_ge : ∀ m, 200 ≤ m → m ∉ keptL := fun m hm h => by
    simp only [keptL, List.mem_cons, List.not_mem_nil, or_false,
      dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4, dvTmp5] at h
    omega
  intro n wm' om' rem' hn ⟨hn_le, hb', hi', hle', hhi', hdiv', hloB', hhiB', hoth'⟩ hwm' hrem'
  let lo := wm' dvTmp1
  let hi := wm' dvTmp2
  have hlo_hi_div : hi0 / 2 ^ (w - (n - 1)) = (hi0 / 2 ^ (w - n)) / 2 := by
    have hpow : 2 ^ (w - (n - 1)) = 2 ^ (w - n) * 2 := by
      rw [show w - (n - 1) = w - n + 1 by omega, pow_succ]
    rw [hpow, Nat.div_div_eq_div_mul]
  have heUlt0 : evalHExpr w R A Dc wm' (eUlt (eV dvTmp1) (eV dvTmp2)) =
      some (if lo < hi then 1 else 0) :=
    evalHExpr_ult (evalHExpr_var_eq (rfl : wm' dvTmp1 = lo))
      (evalHExpr_var_eq (rfl : wm' dvTmp2 = hi))
  obtain ⟨wmA, remA, hevA, hremA, hwmA_lt, hfrA⟩ :=
    hRun_hIfZero (by omega) (e := eUlt (eV dvTmp1) (eV dvTmp2)) (sThen := .nop)
      (sElse := mSeqList
        [ hAssign dvTmp4 (eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)),
          hAssign dvTmp5 (eMul (eV dvTmp4) j0ME),
          hAssign dvTmp5 (eMul (eV dvTmp5) (eV dvTmp5)),
          hIfZero (eUlt (eV dvTmp5) (eV dvAcc1))
            (hAssign dvTmp2 (eV dvTmp4))
            (hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1))) ])
      (om := om') (rem := rem') (by decide)
      ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
      hwm' ⟨trivial, trivial⟩ heUlt0
      (show hExprCost w (eUlt (eV dvTmp1) (eV dvTmp2)) + 24 ≤ rem' by
        simp only [hExprCost]; omega)
  by_cases hlt_lh : lo < hi
  · rw [if_pos hlt_lh, if_neg (by decide)] at hevA
    let mid := (lo + hi) / 2
    have hlo_a : wmA dvTmp1 = lo := hfrA dvTmp1 (by decide)
    have hhi_a : wmA dvTmp2 = hi := hfrA dvTmp2 (by decide)
    have hsum_half : lo + hi < 2 ^ (w - 1) := by
      have := hA.cd2_lt; dsimp only [lo, hi] at *; omega
    have he_mid_add : evalHExpr w R A Dc wmA (eAdd (eV dvTmp1) (eV dvTmp2)) =
        some (lo + hi) :=
      evalHExpr_add (evalHExpr_var_eq hlo_a) (evalHExpr_var_eq hhi_a)
        (lt_of_lt_of_le hsum_half h2w_half)
    have he_mid : evalHExpr w R A Dc wmA (eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)) =
        some mid := by
      have h2w : 2 < 2 ^ w := by omega
      exact evalHExpr_div he_mid_add (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h2w])
        hsum_half (by omega) (by omega)
    obtain ⟨wmB, remB, hevB, hremB, hvB, hfrB⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp4)
        (e := eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)) (om := om') (rem := remA)
        (by decide)
        ⟨⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩, trivial⟩
        hwmA_lt ⟨⟨trivial, trivial⟩, trivial⟩ he_mid
        (show hExprCost w _ + 24 ≤ remA by simp only [hExprCost] at hremA ⊢; omega)
    have hwmB_lt := (evalMemStmt_props w R A u Dc (by omega) remA _ wmA om' wmB om' remB hevB
      hwmA_lt).2
    have hkeepB : ∀ x, 32 ≤ x → x ≠ dvTmp4 → wmB x = wm' x := fun x hx hne =>
      (hfrB x hx hne).trans (hfrA x hx)
    have hB_tbl : wmB dvTblPtr = basePtr :=
      (hkeepB dvTblPtr (by decide) (by decide)).trans
        ((hoth' dvTblPtr (by decide) (by decide)).trans h2_tbl)
    have hnot_j0M : basePtr + s1OffJ0M ∉ keptL := hnot_ge _ (by omega)
    have hB_j0M : wmB (basePtr + s1OffJ0M) = E.T.j₀ * E.T.M_nat :=
      (hkeepB _ (by omega) (by dsimp only [dvTmp4]; omega)).trans
        ((hoth' _ (by omega) hnot_j0M).trans h2_j0M)
    have hj0ME_in : evalHExpr w R A Dc wmB (eAdd (eV dvTblPtr) (eC s1OffJ0M)) =
        some (basePtr + s1OffJ0M) := by
      have hj0m_off : s1OffJ0M < 2 ^ w := by dsimp only [s1OffJ0M]; omega
      exact evalHExpr_add (evalHExpr_var_eq hB_tbl)
        (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hj0m_off]) hj0M_w
    have hj0ME_ev : evalHExpr w R A Dc wmB j0ME = some (E.T.j₀ * E.T.M_nat) := by
      dsimp only [j0ME]; rw [evalHExpr, hj0ME_in]; exact congrArg some hB_j0M
    have hmid_le : mid ≤ hi0 := by dsimp only [mid]; omega
    have hmj_lt : mid * (E.T.j₀ * E.T.M_nat) < 2 ^ (w - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hmid_le.trans hhi0_le)) hA.binMul_lt
    have he_mj : evalHExpr w R A Dc wmB (eMul (eV dvTmp4) j0ME) =
        some (mid * (E.T.j₀ * E.T.M_nat)) :=
      evalHExpr_mul (evalHExpr_var_eq hvB) hj0ME_ev (lt_of_lt_of_le hmj_lt h2w_half) hA.j0M_lt
    have hl_mj : (eMul (eV dvTmp4) j0ME).LoadsGe 32 w R A Dc wmB :=
      ⟨trivial, ⟨⟨trivial, trivial⟩, basePtr + s1OffJ0M, hj0ME_in, by omega⟩⟩
    obtain ⟨wmC, remC, hevC, hremC, hvC, hfrC⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp5) (e := eMul (eV dvTmp4) j0ME)
        (om := om') (rem := remB) (by decide)
        ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩⟩
        hwmB_lt hl_mj he_mj
        (show hExprCost w _ + 24 ≤ remB by
          simp only [hExprCost, j0ME] at hremA hremB ⊢; omega)
    have hwmC_lt := (evalMemStmt_props w R A u Dc (by omega) remB _ wmB om' wmC om' remC hevC
      hwmB_lt).2
    have hsq_lt : (mid * (E.T.j₀ * E.T.M_nat)) ^ 2 < 2 ^ w :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (hmid_le.trans hhi0_le)) 2)
        hA.binSq_lt
    have he_sq : evalHExpr w R A Dc wmC (eMul (eV dvTmp5) (eV dvTmp5)) =
        some ((mid * (E.T.j₀ * E.T.M_nat)) ^ 2) := by
      rw [Nat.pow_two]
      exact evalHExpr_mul (evalHExpr_var_eq hvC) (evalHExpr_var_eq hvC)
        (by rw [← Nat.pow_two]; exact hsq_lt) hmj_lt
    obtain ⟨wmD, remD, hevD, hremD, hvD, hfrD⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp5) (e := eMul (eV dvTmp5) (eV dvTmp5))
        (om := om') (rem := remC) (by decide)
        ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
        hwmC_lt ⟨trivial, trivial⟩ he_sq
        (show hExprCost w _ + 24 ≤ remC by
          simp only [hExprCost, j0ME] at hremA hremB hremC ⊢; omega)
    have hwmD_lt := (evalMemStmt_props w R A u Dc (by omega) remC _ wmC om' wmD om' remD hevD
      hwmC_lt).2
    have hkeepD : ∀ x, 32 ≤ x → x ∉ [dvTmp4, dvTmp5] → wmD x = wm' x := fun x hx hnot => by
      have hx5 : x ≠ dvTmp5 := fun h => hnot (by simp [h])
      have hx4 : x ≠ dvTmp4 := fun h => hnot (by simp [h])
      exact (hfrD x hx hx5).trans ((hfrC x hx hx5).trans (hkeepB x hx hx4))
    have hD_acc : wmD dvAcc1 = S.normSqNat a :=
      (hkeepD dvAcc1 (by decide) (by decide)).trans
        ((hoth' dvAcc1 (by decide) (by decide)).trans h2_acc1)
    have heUlt5 : evalHExpr w R A Dc wmD (eUlt (eV dvTmp5) (eV dvAcc1)) =
        some (if (mid * (E.T.j₀ * E.T.M_nat)) ^ 2 < S.normSqNat a then 1 else 0) :=
      evalHExpr_ult (evalHExpr_var_eq hvD) (evalHExpr_var_eq hD_acc)
    obtain ⟨wmE, remE, hevE, hremE, hwmE_lt, hfrE⟩ :=
      hRun_hIfZero (by omega) (e := eUlt (eV dvTmp5) (eV dvAcc1))
        (sThen := hAssign dvTmp2 (eV dvTmp4))
        (sElse := hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1))) (om := om') (rem := remD)
        (by decide) ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨by decide, h_lt _ (by decide)⟩⟩
        hwmD_lt ⟨trivial, trivial⟩ heUlt5
        (show hExprCost w (eUlt (eV dvTmp5) (eV dvAcc1)) + 24 ≤ remD by
          simp only [hExprCost, j0ME] at hremA hremB hremC hremD ⊢; omega)
    obtain ⟨wmF, remF, hevF, hremF, hloF, hhiF, hdivF, hloBF, hhiBF, hkeepF⟩ :
        ∃ wmF remF,
          evalMemStmt w R A u Dc
            (hIfZero (eUlt (eV dvTmp5) (eV dvAcc1))
              (hAssign dvTmp2 (eV dvTmp4))
              (hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1)))) wmD om' remD =
            some (wmF, om', remF) ∧
          remD - 222 ≤ remF ∧
          wmF dvTmp1 ≤ wmF dvTmp2 ∧ wmF dvTmp2 ≤ hi0 ∧
          wmF dvTmp2 - wmF dvTmp1 ≤ (hi - lo) / 2 ∧
          (wmF dvTmp1 = 0 ∨ ((wmF dvTmp1 - 1) * (E.T.j₀ * E.T.M_nat)) ^ 2 < S.normSqNat a) ∧
          S.normSqNat a ≤ (wmF dvTmp2 * (E.T.j₀ * E.T.M_nat)) ^ 2 ∧
          (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] → wmF x = wmD x) := by
      have hE_t4 : wmE dvTmp4 = mid := (hfrE dvTmp4 (by decide)).trans
        ((hfrD dvTmp4 (by decide) (by decide)).trans
          ((hfrC dvTmp4 (by decide) (by decide)).trans hvB))
      by_cases hsq_lt_n : (mid * (E.T.j₀ * E.T.M_nat)) ^ 2 < S.normSqNat a
      · rw [if_pos hsq_lt_n, if_neg (by decide)] at hevE
        have hmid1_w : mid + 1 < 2 ^ w := by
          have := hA.cd2_lt; dsimp only [mid] at *; omega
        have he_m1 : evalHExpr w R A Dc wmE (eAdd (eV dvTmp4) (eC 1)) = some (mid + 1) :=
          evalHExpr_add (evalHExpr_var_eq hE_t4)
            (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]) hmid1_w
        obtain ⟨wmF, remF, hevF', hremF', hvF, hfrF⟩ :=
          evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eAdd (eV dvTmp4) (eC 1))
            (om := om') (rem := remE) (by decide) ⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩
            hwmE_lt ⟨trivial, trivial⟩ he_m1
            (show hExprCost w (eAdd (eV dvTmp4) (eC 1)) + 24 ≤ remE by
              simp only [hExprCost, j0ME] at hremA hremB hremC hremD hremE ⊢; omega)
        have hF_t2 : wmF dvTmp2 = hi := (hfrF dvTmp2 (by decide) (by decide)).trans
          ((hfrE dvTmp2 (by decide)).trans (hkeepD dvTmp2 (by decide) (by decide)))
        refine ⟨wmF, remF, hevE.trans hevF',
          by simp only [hExprCost] at hremE hremF'; omega,
          by dsimp only [mid] at *; omega, by omega, by dsimp only [mid] at *; omega,
          Or.inr (by rw [hvF]; simpa using hsq_lt_n),
          by rw [hF_t2]; exact hhiB', fun x hx hnot => ?_⟩
        have hx1 : x ≠ dvTmp1 := fun h => hnot (by simp [h])
        exact (hfrF x hx hx1).trans (hfrE x hx)
      · rw [if_neg hsq_lt_n, if_pos rfl] at hevE
        obtain ⟨wmF, remF, hevF', hremF', hvF, hfrF⟩ :=
          evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eV dvTmp4)
            (om := om') (rem := remE) (by decide) ⟨by decide, h_lt _ (by decide)⟩ hwmE_lt
            trivial (evalHExpr_var_eq hE_t4)
            (show hExprCost w (eV dvTmp4) + 24 ≤ remE by
              simp only [hExprCost, j0ME] at hremA hremB hremC hremD hremE ⊢; omega)
        have hF_t1 : wmF dvTmp1 = lo := (hfrF dvTmp1 (by decide) (by decide)).trans
          ((hfrE dvTmp1 (by decide)).trans (hkeepD dvTmp1 (by decide) (by decide)))
        refine ⟨wmF, remF, hevE.trans hevF',
          by simp only [hExprCost] at hremE hremF'; omega,
          by dsimp only [mid] at *; omega, by dsimp only [mid] at *; omega,
          by dsimp only [mid] at *; omega,
          by rw [hF_t1]; exact hloB', by rw [hvF]; exact not_lt.mp hsq_lt_n, ?_⟩
        intro x hx hnot
        have hx2 : x ≠ dvTmp2 := fun h => hnot (by simp [h])
        exact (hfrF x hx hx2).trans (hfrE x hx)
    have hevDF := hMemStmt_seq_eq (by omega) hwmC_lt hevD hevF
    have hevCDF := hMemStmt_seq_eq (by omega) hwmB_lt hevC hevDF
    have hevBCDF := hMemStmt_seq_eq (by omega) hwmA_lt hevB hevCDF
    have hdiv_next : wmF dvTmp2 - wmF dvTmp1 ≤ hi0 / 2 ^ (w - (n - 1)) := by
      rw [hlo_hi_div]
      exact hdivF.trans (Nat.div_le_div_right hdiv')
    have hkeep_all : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp4, dvTmp5] → wmF x = wm' x := by
      intro x hx hnot
      have h12 : x ∉ [dvTmp1, dvTmp2] := fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [h])
      have h45 : x ∉ [dvTmp4, dvTmp5] := fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [h])
      exact (hkeepF x hx h12).trans (hkeepD x hx h45)
    refine ⟨wmF, om', remF, hevA.trans hevBCDF,
      by simp only [hExprCost, j0ME] at hremA hremB hremC hremD hremE hremF; omega,
      hkeep_all dvI (by decide) (by decide), hkeep_all dvIBnd (by decide) (by decide),
      ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)]
      exact (hkeep_all dvIBnd (by decide) (by decide)).trans hb'
    · rw [Function.update_self, hi']
      cases n with
      | zero => cases hn
      | succ m => exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hn_le)
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hloF
    · rw [Function.update_of_ne (by decide)]; exact hhiF
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hdiv_next
    · rw [Function.update_of_ne (by decide)]; exact hloBF
    · rw [Function.update_of_ne (by decide)]; exact hhiBF
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptL, h]))]
      exact (hkeep_all x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [keptL, h])).trans (hoth' x hx hnot)
  · rw [if_neg hlt_lh, if_pos rfl] at hevA
    have hnop : evalMemStmt w R A u Dc .nop wmA om' remA = some (wmA, om', remA) := by
      simp [evalMemStmt]
    have hlohi : lo = hi := by omega
    have hdiv0 : wmA dvTmp2 - wmA dvTmp1 ≤ hi0 / 2 ^ (w - (n - 1)) := by
      rw [hfrA dvTmp2 (by decide), hfrA dvTmp1 (by decide)]
      change hi - lo ≤ _
      rw [hlohi, Nat.sub_self]; exact Nat.zero_le _
    refine ⟨wmA, om', remA, hevA.trans hnop,
      by simp only [hExprCost] at hremA; omega,
      hfrA dvI (by decide), hfrA dvIBnd (by decide),
      ⟨by omega, ?_, ?_,
        by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            hfrA dvTmp1 (by decide), hfrA dvTmp2 (by decide)]; exact hle',
        by rw [Function.update_of_ne (by decide), hfrA dvTmp2 (by decide)]; exact hhi',
        by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hdiv0,
        by rw [Function.update_of_ne (by decide), hfrA dvTmp1 (by decide)]; exact hloB',
        by rw [Function.update_of_ne (by decide), hfrA dvTmp2 (by decide)]; exact hhiB',
        fun x hx hnot => ?_⟩⟩
    · rw [Function.update_of_ne (by decide), hfrA dvIBnd (by decide)]; exact hb'
    · rw [Function.update_self, hi']
      cases n with
      | zero => cases hn
      | succ m => exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hn_le)
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptL, h])), hfrA x hx]
      exact hoth' x hx hnot

lemma hS1DetKBlk_spec {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr maxA : ℕ} (hBase200 : 200 ≤ basePtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hW : wm dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (hAcc1 : wm dvAcc1 = S.normSqNat a) (hMax : wm dvTmp3 = maxDem N a) :
    let cdE := eLoad (eAdd (eV dvTblPtr) (eC s1OffCd))
    let j0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffJ0))
    let j0ME := eLoad (eAdd (eV dvTblPtr) (eC s1OffJ0M))
    let stmt : MemStmt := mSeqList
      [ hAssign dvTmp1 (eC 0),
        hAssign dvTmp2 (eMul cdE (eAdd (eV dvTmp3) (eC 1))),
        hForRange dvI dvIBnd (eC 0) (eV dvW)
          (hIfZero (eUlt (eV dvTmp1) (eV dvTmp2)) .nop
            (mSeqList
              [ hAssign dvTmp4 (eDiv (eAdd (eV dvTmp1) (eV dvTmp2)) (eC 2)),
                hAssign dvTmp5 (eMul (eV dvTmp4) j0ME),
                hAssign dvTmp5 (eMul (eV dvTmp5) (eV dvTmp5)),
                hIfZero (eUlt (eV dvTmp5) (eV dvAcc1))
                  (hAssign dvTmp2 (eV dvTmp4))
                  (hAssign dvTmp1 (eAdd (eV dvTmp4) (eC 1))) ])),
        hAssign dvS1Depth (eMul (eV dvTmp1) j0E) ]
    ∀ rem, 132 * w + w * (228 * w + 1098) + 700 ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc stmt wm om rem = some (wm', om, rem') ∧
        rem - (132 * w + w * (228 * w + 1098) + 700) ≤ rem' ∧
        wm' dvS1Depth = detDepth E.T a ∧
        (∀ x, 32 ≤ x →
          x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4, dvTmp5, dvS1Depth] → wm' x = wm x) := by
  intro cdE j0E j0ME stmt rem hrem
  have h_lt : ∀ (c : ℕ), c < 200 → c < 2 ^ w := fun _ hc => lt_of_lt_of_le hc h200
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  let hi0 := E.C_d * (maxDem N a + 1)
  have hhi0_le : hi0 ≤ E.C_d * (maxA + 1) := Nat.mul_le_mul_left _ (by omega)
  have hcd_w : basePtr + s1OffCd < 2 ^ w := by dsimp only [s1OffCd, s1HdrSize] at *; omega
  have hj0_w : basePtr + s1OffJ0 < 2 ^ w := by dsimp only [s1OffJ0, s1HdrSize] at *; omega
  have hj0M_w : basePtr + s1OffJ0M < 2 ^ w := by dsimp only [s1OffJ0M, s1HdrSize] at *; omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eC 0) (om := om) (rem := rem)
      (by decide) trivial hwm trivial
      (show evalHExpr w R A Dc wm (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem by simp only [hExprCost]; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hm1_tbl : wm1 dvTblPtr = basePtr := (hfr1 dvTblPtr (by decide) (by decide)).trans hTbl
  have hm1_cd : wm1 (basePtr + s1OffCd) = E.C_d :=
    (hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_Cd
  have hm1_t3 : wm1 dvTmp3 = maxDem N a := (hfr1 dvTmp3 (by decide) (by decide)).trans hMax
  have hcdE_in : evalHExpr w R A Dc wm1 (eAdd (eV dvTblPtr) (eC s1OffCd)) =
      some (basePtr + s1OffCd) := by
    have hcd_off : s1OffCd < 2 ^ w := by dsimp only [s1OffCd]; omega
    exact evalHExpr_add (evalHExpr_var_eq hm1_tbl)
      (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hcd_off]) hcd_w
  have hcdE_ev : evalHExpr w R A Dc wm1 cdE = some E.C_d := by
    dsimp only [cdE]; rw [evalHExpr, hcdE_in]; exact congrArg some hm1_cd
  have hm1_add : evalHExpr w R A Dc wm1 (eAdd (eV dvTmp3) (eC 1)) =
      some (maxDem N a + 1) :=
    evalHExpr_add (evalHExpr_var_eq hm1_t3)
      (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w])
      (lt_of_le_of_lt (by omega) (lt_of_lt_of_le hA.max1_lt h2w_half))
  have hhi0_ev : evalHExpr w R A Dc wm1 (eMul cdE (eAdd (eV dvTmp3) (eC 1))) = some hi0 :=
    evalHExpr_mul hcdE_ev hm1_add (by change hi0 < 2 ^ w; have := hA.cd2_lt; omega)
      (lt_of_le_of_lt (by omega) hA.max1_lt)
  have hcd_l : (eMul cdE (eAdd (eV dvTmp3) (eC 1))).LoadsGe 32 w R A Dc wm1 :=
    ⟨⟨⟨trivial, trivial⟩, basePtr + s1OffCd, hcdE_in, by omega⟩, ⟨trivial, trivial⟩⟩
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp2)
      (e := eMul cdE (eAdd (eV dvTmp3) (eC 1))) (om := om) (rem := rem1) (by decide)
      ⟨⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩,
       ⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩⟩
      hwm1_lt hcd_l hhi0_ev
      (show hExprCost w (eMul cdE (eAdd (eV dvTmp3) (eC 1))) + 24 ≤ rem1 by
        simp only [hExprCost, cdE] at hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hdetK_le_hi0 : detKBlk E.T a ≤ hi0 := by
    have hd : detKBlk E.T a * E.T.j₀ = detDepth E.T a := rfl
    have hj : 0 < E.T.j₀ := E.T.hj₀
    have h1 : detKBlk E.T a ≤ detDepth E.T a := by rw [← hd]; exact Nat.le_mul_of_pos_right _ hj
    exact h1.trans (E.hC_d a)
  have hnsq_le_hi0 : S.normSqNat a ≤ (hi0 * (E.T.j₀ * E.T.M_nat)) ^ 2 := by
    have hk := (detKBlk_eq_iff S E.T a (detKBlk E.T a)).mp rfl |>.1
    exact hk.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hdetK_le_hi0) 2)
  let keptL : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4, dvTmp5]
  have hnot_ge : ∀ m, 200 ≤ m → m ∉ keptL := fun m hm h => by
    simp only [keptL, List.mem_cons, List.not_mem_nil, or_false,
      dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp4, dvTmp5] at h
    omega
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ w ∧ wm' dvIBnd = w ∧ wm' dvI = w - n ∧
    wm' dvTmp1 ≤ wm' dvTmp2 ∧ wm' dvTmp2 ≤ hi0 ∧
    wm' dvTmp2 - wm' dvTmp1 ≤ hi0 / 2 ^ (w - n) ∧
    (wm' dvTmp1 = 0 ∨ ((wm' dvTmp1 - 1) * (E.T.j₀ * E.T.M_nat)) ^ 2 < S.normSqNat a) ∧
    S.normSqNat a ≤ (wm' dvTmp2 * (E.T.j₀ * E.T.M_nat)) ^ 2 ∧
    (∀ x, 32 ≤ x → x ∉ keptL → wm' x = wm2 x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv n w1 → Inv n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hle, hhi, hdiv, hloB, hhiB, hoth⟩
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hnL => ?_⟩
    · rw [← heq dvIBnd (by decide)]; exact hb
    · rw [← heq dvI (by decide)]; exact hi
    · rw [← heq dvTmp1 (by decide), ← heq dvTmp2 (by decide)]; exact hle
    · rw [← heq dvTmp2 (by decide)]; exact hhi
    · rw [← heq dvTmp2 (by decide), ← heq dvTmp1 (by decide)]; exact hdiv
    · rw [← heq dvTmp1 (by decide)]; exact hloB
    · rw [← heq dvTmp2 (by decide)]; exact hhiB
    · rw [← heq x hx]; exact hoth x hx hnL
  have hInv_init : ∀ wm3, (∀ x, 32 ≤ x → wm3 x =
      Function.update (Function.update wm2 dvI 0) dvIBnd w x) → Inv (w - 0) wm3 := by
    intro wm3 h3
    have hm3_1 : wm3 dvTmp1 = 0 := by
      rw [h3 dvTmp1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hfr2 dvTmp1 (by decide) (by decide), hv1]
    have hm3_2 : wm3 dvTmp2 = hi0 := by
      rw [h3 dvTmp2 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hv2]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, Or.inl hm3_1, ?_, fun x hx hnot => ?_⟩
    · rw [h3 dvIBnd (by decide), Function.update_self]
    · rw [h3 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · omega
    · omega
    · simp [hm3_1, hm3_2]
    · rw [hm3_2]; exact hnsq_le_hi0
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptL, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptL, h])
      rw [h3 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInv_lo : ∀ n wm', Inv n wm' → wm' dvIBnd = w ∧ wm' dvI = w - n ∧
      (0 < n → wm' dvI < w) := fun n wm' ⟨hn, hb, hi, _, _, _, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStep := hS1DetKBlk_step S E (R := R) (A := A) (u := u) (Dc := Dc) hw h200 hBase200
    hj0M_w hA a hi0 hhi0_le wm2
    ((hfr2 dvTblPtr (by decide) (by decide)).trans hm1_tbl)
    ((hfr2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
      ((hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_j0M))
    ((hfr2 dvAcc1 (by decide) (by decide)).trans
      ((hfr1 dvAcc1 (by decide) (by decide)).trans hAcc1))
  have hlo_ev : evalHExpr w R A Dc wm2 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi_ev : ∀ wm3, (∀ x, 32 ≤ x → x ≠ dvI → wm3 x = wm2 x) →
      (eV dvW).LoadsGe 32 w R A Dc wm3 ∧ evalHExpr w R A Dc wm3 (eV dvW) = some w := by
    intro wm3 h3
    have hw3 : wm3 dvW = w :=
      (h3 dvW (by decide) (by decide)).trans
        ((hfr2 dvW (by decide) (by decide)).trans ((hfr1 dvW (by decide) (by decide)).trans hW))
    exact ⟨trivial, by simp [evalHExpr, hw3]⟩
  obtain ⟨wm3, om3, rem3, hev3, hrem3, hIF⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by decide, h_lt _ (by decide)⟩
      ⟨by decide, h_lt _ (by decide)⟩ (by decide) (eC 0) (eV dvW) _ (228 * w + 924)
      (by decide) (by decide) trivial ⟨by decide, h_lt _ (by decide)⟩ wm2 om rem2 0 w
      hwm2_lt trivial hlo_ev hhi_ev (Nat.zero_le _)
      (by exact Nat.lt_pow_self (a := 2) (by decide)) Inv hInv_fr hInv_init hInv_lo hStep
      (by
        simp only [hExprCost, cdE, Nat.sub_zero] at hrem1 hrem2 ⊢
        have : w * (228 * w + 924 + 174) = w * (228 * w + 1098) := by ring
        omega)
  have hom3 : om3 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      refine hIfZero_noStoreOut _ rfl ?_
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      exact ⟨hAssign_noStoreOut _ _, hAssign_noStoreOut _ _, hAssign_noStoreOut _ _,
        hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)⟩) hev3
  rw [hom3] at hev3
  rcases hIF with ⟨_, _, _, hle3, _, hdiv3, hloB3, hhiB3, hoth3⟩
  rw [Nat.sub_zero] at hdiv3
  have hhi0_w : hi0 < 2 ^ w := by have := hA.cd2_lt; omega
  rw [Nat.div_eq_of_lt hhi0_w] at hdiv3
  have hlo_eq_hi : wm3 dvTmp1 = wm3 dvTmp2 := by omega
  have hdetK_eq : wm3 dvTmp1 = detKBlk E.T a :=
    ((detKBlk_eq_iff S E.T a (wm3 dvTmp1)).mpr ⟨hlo_eq_hi ▸ hhiB3, hloB3⟩).symm
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hm3_tbl : wm3 dvTblPtr = basePtr :=
    (hoth3 dvTblPtr (by decide) (by decide)).trans
      ((hfr2 dvTblPtr (by decide) (by decide)).trans hm1_tbl)
  have hnot_j0 : basePtr + s1OffJ0 ∉ keptL := hnot_ge _ (by omega)
  have hm3_j0 : wm3 (basePtr + s1OffJ0) = E.T.j₀ :=
    (hoth3 _ (by omega) hnot_j0).trans
      ((hfr2 _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
        ((hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_j0))
  have hj0E_in : evalHExpr w R A Dc wm3 (eAdd (eV dvTblPtr) (eC s1OffJ0)) =
      some (basePtr + s1OffJ0) := by
    have hj0_off : s1OffJ0 < 2 ^ w := by dsimp only [s1OffJ0]; omega
    exact evalHExpr_add (evalHExpr_var_eq hm3_tbl)
      (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt hj0_off]) hj0_w
  have hj0E_ev : evalHExpr w R A Dc wm3 j0E = some E.T.j₀ := by
    dsimp only [j0E]; rw [evalHExpr, hj0E_in]; exact congrArg some hm3_j0
  have hj0_half : E.T.j₀ < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ E.T.hM) hA.j0M_lt
  have hdep_w : detDepth E.T a < 2 ^ w := by
    have hd : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
      ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
    have hdm : E.C_d * (maxA + 1) * E.T.j₀ ≤ E.C_d * (maxA + 1) * (E.T.j₀ * E.T.M_nat) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ E.T.hM)
    exact lt_of_le_of_lt (hd.trans hdm) (lt_of_lt_of_le hA.binMul_lt h2w_half)
  have he4 : evalHExpr w R A Dc wm3 (eMul (eV dvTmp1) j0E) = some (detDepth E.T a) :=
    evalHExpr_mul (evalHExpr_var_eq hdetK_eq) hj0E_ev
      (by rw [show detKBlk E.T a * E.T.j₀ = detDepth E.T a from rfl]; exact hdep_w) hj0_half
  have hl4 : (eMul (eV dvTmp1) j0E).LoadsGe 32 w R A Dc wm3 :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, basePtr + s1OffJ0, hj0E_in, by omega⟩⟩
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvS1Depth) (e := eMul (eV dvTmp1) j0E)
      (om := om) (rem := rem3) (by decide)
      ⟨⟨by decide, h_lt _ (by decide)⟩, ⟨⟨by decide, h_lt _ (by decide)⟩, trivial⟩⟩
      hwm3_lt hl4 he4
      (show hExprCost w (eMul (eV dvTmp1) j0E) + 24 ≤ rem3 by
        simp only [hExprCost, cdE, j0E, Nat.sub_zero] at hrem1 hrem2 hrem3 ⊢
        have : w * (228 * w + 924 + 174) = w * (228 * w + 1098) := by ring
        omega)
  have hev34 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4
  have hev234 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev34
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 hev234
  simp only [hExprCost, cdE, j0E, Nat.sub_zero] at hrem1 hrem2 hrem3 hrem4
  have hw_mul : w * (228 * w + 924 + 174) = w * (228 * w + 1098) := by ring
  refine ⟨wm4, rem4, hevAll, by omega, hv4, fun x hx hnot => ?_⟩
  have h12 : x ≠ dvTmp1 ∧ x ≠ dvTmp2 :=
    ⟨fun h => hnot (by simp [h]), fun h => hnot (by simp [h])⟩
  have hx_s1 : x ≠ dvS1Depth := fun h => hnot (by simp [h])
  have hx_k : x ∉ keptL := fun h => by
    simp only [keptL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> exact hnot (by simp [h])
  exact (hfr4 x hx hx_s1).trans ((hoth3 x hx hx_k).trans
    ((hfr2 x hx h12.2).trans (hfr1 x hx h12.1)))

lemma hAllSlotsLt_mSeqList_append {B : ℕ}
    (xs ys : List MemStmt) (hxs : xs ≠ []) (hys : ys ≠ []) :
    (mSeqList (xs ++ ys)).AllSlotsLt B ↔
      (mSeqList xs).AllSlotsLt B ∧ (mSeqList ys).AllSlotsLt B := by
  match xs, hxs with
  | [], h => exact absurd rfl h
  | [x1], _ =>
    cases ys with
    | nil => exact absurd rfl hys
    | cons _ _ => rfl
  | x1 :: x2 :: xs', _ =>
    have hsub := hAllSlotsLt_mSeqList_append (B := B) (x2 :: xs') ys (List.cons_ne_nil _ _) hys
    change x1.AllSlotsLt B ∧ (mSeqList (x2 :: (xs' ++ ys))).AllSlotsLt B ↔
      (x1.AllSlotsLt B ∧ (mSeqList (x2 :: xs')).AllSlotsLt B) ∧ (mSeqList ys).AllSlotsLt B
    rw [← List.cons_append, hsub, and_assoc]

lemma exists_first_fin {n : ℕ} (P : ℕ → Prop)
    (hex : ∃ k < n, P k) : ∃ k₀ < n, P k₀ ∧ ∀ j < k₀, ¬ P j := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hp => ?_⟩
  exact Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, hp⟩

lemma list_find?_eq_getElem_of_exists {α : Type*} (p : α → Bool) :
    ∀ (xs : List α), (∃ x ∈ xs, p x = true) →
      ∃ j : Fin xs.length, xs.find? p = some xs[j.val] ∧
        p xs[j.val] = true ∧ ∀ k < j.val, ∃ hk : k < xs.length, p xs[k] = false
  | [], ⟨_, hx, _⟩ => by cases hx
  | x :: xs, hex => by
    by_cases hp : p x = true
    · exact ⟨⟨0, by simp⟩, by simp [List.find?, hp], hp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    · have hpF : p x = false := Bool.eq_false_iff.mpr hp
      obtain ⟨y, hy, hpy⟩ := hex
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hpy hp
      · obtain ⟨j, hfj, hpj, hmin⟩ := list_find?_eq_getElem_of_exists p xs ⟨y, hy', hpy⟩
        refine ⟨⟨j.val + 1, by simp⟩, ?_, hpj, fun k hk => ?_⟩
        · simpa [List.find?, hpF] using hfj
        · rcases k with _ | k'
          · exact ⟨by simp, hpF⟩
          · obtain ⟨hk', hpf⟩ := hmin k' (by dsimp only at hk; omega)
            exact ⟨by simp only [List.length_cons]; omega, hpf⟩

lemma not_mem_of_200 {xs : List ℕ} {x : ℕ} (hxs : ∀ y ∈ xs, y < 200) (hx : 200 ≤ x) :
    x ∉ xs := fun hm => by have := hxs x hm; omega

noncomputable def s1BoxQTerm (N : WireNetworkSpec) {H' : ℝ}
    (S : ExactRatNormSpec N H') (valS : ℕ) (valSep : N.E → ℕ) (k : ℕ) : ℕ :=
  let nE := Fintype.card N.E
  if h : k < nE then
    S.qMul ((eIdx N).symm ⟨k, h⟩) * (valS + valSep ((eIdx N).symm ⟨k, h⟩)) ^ 2
  else 0

noncomputable def s1BoxQSum (N : WireNetworkSpec) {H' : ℝ}
    (S : ExactRatNormSpec N H') (valS : ℕ) (valSep : N.E → ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map (s1BoxQTerm N S valS valSep)).sum

lemma s1BoxQSum_sub (N : WireNetworkSpec) {H' : ℝ}
    (S : ExactRatNormSpec N H') (valS : ℕ) (valSep : N.E → ℕ) :
    ∀ k, s1BoxQSum N S valS valSep k =
      ∑ j ∈ (Finset.univ : Finset (Fin (Fintype.card N.E))).filter (fun j => j.val < k),
        s1BoxQTerm N S valS valSep j.val
  | 0 => by simp [s1BoxQSum]
  | k + 1 => by
    let nE := Fintype.card N.E
    dsimp only [s1BoxQSum]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change s1BoxQSum N S valS valSep k + s1BoxQTerm N S valS valSep k = _
    rw [s1BoxQSum_sub N S valS valSep k]
    by_cases hkn : k < nE
    · have hf : (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k + 1) =
          insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hf, Finset.sum_insert (by simp)]; ring
    · have hf : (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k + 1) =
          (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf, show s1BoxQTerm N S valS valSep k = 0 from by
          dsimp only [s1BoxQTerm]; exact dif_neg hkn, add_zero]

lemma s1BoxQSum_all (N : WireNetworkSpec) {H' : ℝ}
    (S : ExactRatNormSpec N H') (valS : ℕ) (valSep : N.E → ℕ) :
    s1BoxQSum N S valS valSep (Fintype.card N.E) =
      ∑ e : N.E, S.qMul e * (valS + valSep e) ^ 2 := by
  let nE := Fintype.card N.E
  have hfilt : (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < nE) = Finset.univ := by
    ext j; simp
  rw [s1BoxQSum_sub N S valS valSep nE, hfilt, ← (eIdx N).symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by simp [s1BoxQTerm]

lemma s1BoxQSum_le_cap (N : WireNetworkSpec) {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {maxA : ℕ} (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hS : valS ≤ detDepth E.T a * E.P.W.sm)
    (k : ℕ) (hk : k ≤ Fintype.card N.E)
    (hSep : ∀ j (hj : j < k), valSep ((eIdx N).symm ⟨j, lt_of_lt_of_le hj hk⟩) ≤
      detDepth E.T a * E.P.W.Sm) :
    s1BoxQSum N S valS valSep k ≤
      (∑ e : N.E, S.qMul e) *
        (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) ^ 2 := by
  let nE := Fintype.card N.E
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  rw [s1BoxQSum_sub N S valS valSep k]
  have hle : ∑ j ∈ (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k),
      s1BoxQTerm N S valS valSep j.val ≤
      ∑ j ∈ (Finset.univ : Finset (Fin nE)).filter (fun j => j.val < k),
        S.qMul ((eIdx N).symm j) *
          (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) ^ 2 := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j.val < k := (Finset.mem_filter.mp hj).2
    dsimp only [s1BoxQTerm]
    rw [dif_pos j.isLt]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
    have h2 := hSep j.val hjk
    have hjeq : ((eIdx N).symm ⟨j.val, lt_of_lt_of_le hjk hk⟩) = (eIdx N).symm j := rfl
    rw [hjeq] at h2
    calc valS + valSep ((eIdx N).symm j) ≤ detDepth E.T a * (E.P.W.sm + E.P.W.Sm) := by
          rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hDepCap
  refine hle.trans ?_
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← (eIdx N).symm.sum_comp]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma hLoadHdr_eval {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} {libOff basePtr : ℕ}
    (_h200 : 200 ≤ 2 ^ w) (hBase200 : 200 ≤ basePtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (wm' : ℕ → ℕ) (off val : ℕ) (hoff : off < s1HdrSize)
    (htbl : wm' dvTblPtr = basePtr) (hval : wm' (basePtr + off) = val) :
    let _ := u
    (eLoad (eAdd (eV dvTblPtr) (eC off))).LoadsGe 32 w R A Dc wm' ∧
    evalHExpr w R A Dc wm' (eLoad (eAdd (eV dvTblPtr) (eC off))) = some val := by
  have hHdrLen : s1HdrSize ≤ (s1StaticWords S E libOff basePtr).length := by
    dsimp only [s1StaticWords]; rw [List.length_append, s1StaticHdr_length]; omega
  have hbw : basePtr + off < 2 ^ w := by omega
  have he_in : evalHExpr w R A Dc wm' (eAdd (eV dvTblPtr) (eC off)) = some (basePtr + off) :=
    evalHExpr_add (evalHExpr_var_eq htbl)
      (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt (show off < 2 ^ w by
        have : off < 200 := by dsimp only [s1HdrSize] at hoff; omega
        omega)]) hbw
  exact ⟨⟨⟨trivial, trivial⟩, basePtr + off, he_in, by omega⟩,
    by rw [evalHExpr, he_in]; exact congrArg some hval⟩

lemma hS1BoxLoop_forStep {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr sPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm0 om : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm0)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valS : ℕ) (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm0 (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hS : valS ≤ detDepth E.T a * E.P.W.sm)
    {wm' : ℕ → ℕ} {rem' k : ℕ} (hk_lt : k < Fintype.card N.E)
    (hwm' : ∀ x, wm' x < 2 ^ w)
    (hm_eq : ∀ x, 200 ≤ x → wm' x = wm0 x)
    (hTbl : wm' dvTblPtr = basePtr) (hSP : wm' dvS1SPtr = sPtr)
    (hVS : wm' dvS1ValS = valS) (hT2 : wm' dvTmp2 = detDepth E.T a * E.P.W.Sm)
    (hE : wm' dvE = k) (hAcc2 : wm' dvAcc2 = s1BoxQSum N S valS valSep k)
    (hSep : ∀ j (hj : j ≤ k), valSep ((eIdx N).symm ⟨j, lt_of_le_of_lt hj hk_lt⟩) ≤
      detDepth E.T a * E.P.W.Sm)
    (hrem : 132 * w + 1020 ≤ rem') :
    let qMulP := eLoad (eAdd (eV dvTblPtr) (eC s1OffQMulPtr))
    let body := mSeqList
      [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
        hAssertLe (eV dvTmp3) (eV dvTmp2),
        hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
        hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
        hAssign dvAcc2
          (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]
    ∃ wmA remA,
      evalMemStmt w R A u Dc body wm' om rem' = some (wmA, om, remA) ∧
      rem' - (132 * w + 1020) ≤ remA ∧
      wmA dvAcc2 = s1BoxQSum N S valS valSep (k + 1) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvTmp5, dvAcc2] → wmA x = wm' x) := by
  intro qMulP body
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have h_sk : wm' (sPtr + k) = valSep ((eIdx N).symm ⟨k, hk_lt⟩) :=
    (hm_eq (sPtr + k) (by omega)).trans (hs ⟨k, hk_lt⟩)
  have hsk_w : sPtr + k < 2 ^ w := by omega
  have he_sadd : evalHExpr w R A Dc wm' (eAdd (eV dvS1SPtr) (eV dvE)) = some (sPtr + k) :=
    evalHExpr_add (evalHExpr_var_eq hSP) (evalHExpr_var_eq hE) hsk_w
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  obtain ⟨wmA1, remA1, hevA1, hremA1, hvA1, hfrA1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eLoad (eAdd (eV dvS1SPtr) (eV dvE)))
      (om := om) (rem := rem') (val := valSep ((eIdx N).symm ⟨k, hk_lt⟩)) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
      hwm' ⟨⟨trivial, trivial⟩, sPtr + k, he_sadd, by omega⟩
      (by rw [evalHExpr, he_sadd]; exact congrArg some h_sk)
      (show hExprCost w (eLoad (eAdd (eV dvS1SPtr) (eV dvE))) + 24 ≤ rem' by
        simp only [hExprCost]; omega)
  have hwmA1_lt := (evalMemStmt_props w R A u Dc (by omega) rem' _ wm' om wmA1 om remA1 hevA1
    hwm').2
  have hA1_t2 : wmA1 dvTmp2 = detDepth E.T a * E.P.W.Sm :=
    (hfrA1 dvTmp2 (by decide) (by decide)).trans hT2
  obtain ⟨wmA2, remA2, hevA2, hremA2, hfrA2⟩ :=
    hRun_hAssertLe (by omega) (e₁ := eV dvTmp3) (e₂ := eV dvTmp2) (om := om) (rem := remA1)
      (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwmA1_lt
      ⟨trivial, trivial⟩ (evalHExpr_var_eq hvA1) (evalHExpr_var_eq hA1_t2)
      (hSep k le_rfl) (show hExprCost w (eV dvTmp3) + hExprCost w (eV dvTmp2) + 108 ≤ remA1 by
        simp only [hExprCost] at hremA1 ⊢; omega)
  have hwmA2_lt := (evalMemStmt_props w R A u Dc (by omega) remA1 _ wmA1 om wmA2 om remA2
    hevA2 hwmA1_lt).2
  have hkeepA2 : ∀ x, 32 ≤ x → x ≠ dvTmp3 → wmA2 x = wm' x := fun x hx hne =>
    (hfrA2 x hx).trans (hfrA1 x hx hne)
  have hA2_vs : wmA2 dvS1ValS = valS := (hkeepA2 dvS1ValS (by decide) (by decide)).trans hVS
  have hA2_t3 : wmA2 dvTmp3 = valSep ((eIdx N).symm ⟨k, hk_lt⟩) :=
    (hfrA2 dvTmp3 (by decide)).trans hvA1
  have hsum_half : valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩) < 2 ^ (w - 1) := by
    have h2 := hSep k le_rfl
    have h3 : valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩) ≤
        E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm) := by
      calc valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩) ≤ detDepth E.T a * (E.P.W.sm + E.P.W.Sm) := by
            rw [Nat.mul_add]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hDepCap
    exact lt_of_le_of_lt h3 hA.smSM_lt
  have he_add4 : evalHExpr w R A Dc wmA2 (eAdd (eV dvS1ValS) (eV dvTmp3)) =
      some (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) :=
    evalHExpr_add (evalHExpr_var_eq hA2_vs) (evalHExpr_var_eq hA2_t3)
      (lt_of_lt_of_le hsum_half h2w_half)
  obtain ⟨wmA3, remA3, hevA3, hremA3, hvA3, hfrA3⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp4) (e := eAdd (eV dvS1ValS) (eV dvTmp3))
      (om := om) (rem := remA2) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
      hwmA2_lt ⟨trivial, trivial⟩ he_add4
      (show hExprCost w (eAdd (eV dvS1ValS) (eV dvTmp3)) + 24 ≤ remA2 by
        simp only [hExprCost] at hremA1 hremA2 ⊢; omega)
  have hwmA3_lt := (evalMemStmt_props w R A u Dc (by omega) remA2 _ wmA2 om wmA3 om remA3
    hevA3 hwmA2_lt).2
  have hkeepA3 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4] → wmA3 x = wm' x := fun x hx hnot =>
    (hfrA3 x hx (fun h => hnot (by simp [h]))).trans (hkeepA2 x hx (fun h => hnot (by simp [h])))
  have hA3_tbl : wmA3 dvTblPtr = basePtr :=
    (hkeepA3 dvTblPtr (by decide) (by decide)).trans hTbl
  have hA3_e : wmA3 dvE = k := (hkeepA3 dvE (by decide) (by decide)).trans hE
  have hA3_qp : wmA3 (basePtr + s1OffQMulPtr) = wm0 (basePtr + s1OffQMulPtr) :=
    (hkeepA3 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans (hm_eq _ (by omega))
  have hA3_qk : wmA3 (wm0 (basePtr + s1OffQMulPtr) + k) =
      S.qMul ((eIdx N).symm ⟨k, hk_lt⟩) :=
    (hkeepA3 _ (by have := hS1.qMulPtr_ge; omega)
      (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans
      ((hm_eq _ (by have := hS1.qMulPtr_ge; omega)).trans (hS1.qMul_eq ⟨k, hk_lt⟩))
  have hq_lt_w : wm0 (basePtr + s1OffQMulPtr) + k < 2 ^ w := by have := hS1.qMulPtr_lt; omega
  obtain ⟨hl_qp, he_qp⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wmA3
    s1OffQMulPtr (wm0 (basePtr + s1OffQMulPtr)) (by decide) hA3_tbl hA3_qp
  have he_qadd : evalHExpr w R A Dc wmA3 (eAdd qMulP (eV dvE)) =
      some (wm0 (basePtr + s1OffQMulPtr) + k) :=
    evalHExpr_add he_qp (evalHExpr_var_eq hA3_e) hq_lt_w
  obtain ⟨wmA4, remA4, hevA4, hremA4, hvA4, hfrA4⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp5) (e := eLoad (eAdd qMulP (eV dvE)))
      (om := om) (rem := remA3) (val := S.qMul ((eIdx N).symm ⟨k, hk_lt⟩)) (by decide)
      ⟨⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwmA3_lt
      ⟨⟨hl_qp, trivial⟩, wm0 (basePtr + s1OffQMulPtr) + k, he_qadd,
        by have := hS1.qMulPtr_ge; omega⟩
      (by rw [evalHExpr, he_qadd]; exact congrArg some hA3_qk)
      (show hExprCost w (eLoad (eAdd qMulP (eV dvE))) + 24 ≤ remA3 by
        simp only [hExprCost, qMulP] at hremA1 hremA2 hremA3 ⊢; omega)
  have hwmA4_lt := (evalMemStmt_props w R A u Dc (by omega) remA3 _ wmA3 om wmA4 om remA4
    hevA4 hwmA3_lt).2
  have hkeepA4 : ∀ x, 32 ≤ x → x ∉ [dvTmp3, dvTmp4, dvTmp5] → wmA4 x = wm' x := fun x hx hnot =>
    (hfrA4 x hx (fun h => hnot (by simp [h]))).trans (hkeepA3 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact hnot (by simp [h]))
  have hA4_acc : wmA4 dvAcc2 = s1BoxQSum N S valS valSep k :=
    (hkeepA4 dvAcc2 (by decide) (by decide)).trans hAcc2
  have hA4_t4 : wmA4 dvTmp4 = valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩) :=
    (hfrA4 dvTmp4 (by decide) (by decide)).trans hvA3
  have hsq_half : (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) *
      (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) < 2 ^ (w - 1) := by
    have h2 := hSep k le_rfl
    have h3 : (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) ^ 2 ≤
        (E.C_d * (maxA + 1) * E.T.j₀ * (E.P.W.sm + E.P.W.Sm)) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      calc valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩) ≤ detDepth E.T a * (E.P.W.sm + E.P.W.Sm) := by
            rw [Nat.mul_add]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hDepCap
    rw [← Nat.pow_two]; exact lt_of_le_of_lt h3 hA.ssSq_lt
  have hqSum_next : s1BoxQSum N S valS valSep k + s1BoxQTerm N S valS valSep k =
      s1BoxQSum N S valS valSep (k + 1) := by
    dsimp only [s1BoxQSum]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hqT_eq : s1BoxQTerm N S valS valSep k = S.qMul ((eIdx N).symm ⟨k, hk_lt⟩) *
      ((valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) *
        (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩))) := by
    simp [s1BoxQTerm, hk_lt, Nat.pow_two]
  have hsum_w : s1BoxQSum N S valS valSep k + s1BoxQTerm N S valS valSep k < 2 ^ w := by
    rw [hqSum_next]
    exact lt_of_le_of_lt (s1BoxQSum_le_cap N S E a haLe valS valSep hS (k + 1) hk_lt
      fun j hj => hSep j (by omega)) hA.enQ_lt
  have hqT_w : s1BoxQTerm N S valS valSep k < 2 ^ w := by omega
  have he_mul1 : evalHExpr w R A Dc wmA4 (eMul (eV dvTmp4) (eV dvTmp4)) =
      some ((valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩)) *
        (valS + valSep ((eIdx N).symm ⟨k, hk_lt⟩))) :=
    evalHExpr_mul (evalHExpr_var_eq hA4_t4) (evalHExpr_var_eq hA4_t4)
      (lt_of_lt_of_le hsq_half h2w_half) hsum_half
  have he_mul2 : evalHExpr w R A Dc wmA4
      (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4))) = some (s1BoxQTerm N S valS valSep k) := by
    rw [hqT_eq]
    exact evalHExpr_mul (evalHExpr_var_eq hvA4) he_mul1 (by rw [← hqT_eq]; exact hqT_w) hsq_half
  have he_acc : evalHExpr w R A Dc wmA4
      (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) =
      some (s1BoxQSum N S valS valSep (k + 1)) := by
    rw [← hqSum_next]
    exact evalHExpr_add (evalHExpr_var_eq hA4_acc) he_mul2 hsum_w
  obtain ⟨wmA5, remA5, hevA5, hremA5, hvA5, hfrA5⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvAcc2)
      (e := eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4))))
      (om := om) (rem := remA4) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩,
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩⟩⟩
      hwmA4_lt ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ he_acc
      (show hExprCost w (eAdd (eV dvAcc2) (eMul (eV dvTmp5)
          (eMul (eV dvTmp4) (eV dvTmp4)))) + 24 ≤ remA4 by
        simp only [hExprCost, qMulP] at hremA1 hremA2 hremA3 hremA4 ⊢; omega)
  have hevA45 := hMemStmt_seq_eq (by omega) hwmA3_lt hevA4 hevA5
  have hevA35 := hMemStmt_seq_eq (by omega) hwmA2_lt hevA3 hevA45
  have hevA25 := hMemStmt_seq_eq (by omega) hwmA1_lt hevA2 hevA35
  have hevAll := hMemStmt_seq_eq (by omega) hwm' hevA1 hevA25
  simp only [hExprCost, qMulP] at hremA1 hremA2 hremA3 hremA4 hremA5
  refine ⟨wmA5, remA5, hevAll, by omega, hvA5, fun x hx hnot => ?_⟩
  exact (hfrA5 x hx (fun h => hnot (by simp [h]))).trans
    (hkeepA4 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact hnot (by simp [h]))

lemma hS1BoxLoop_preEnergy {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr sPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hSP : wm dvS1SPtr = sPtr) (valS : ℕ) (hVS : wm dvS1ValS = valS)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAcc1 : wm dvAcc1 = S.normSqNat a) (hDep : wm dvS1Depth = detDepth E.T a)
    (hPre : valS ≤ detDepth E.T a * E.P.W.sm ∧ ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) :
    let nE := Fintype.card N.E
    let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))
    let SME := eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))
    let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
    let qMulP := eLoad (eAdd (eV dvTblPtr) (eC s1OffQMulPtr))
    let hScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffHScale))
    let qScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffQScale))
    let c0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffC0))
    let preStmt : MemStmt := mSeqList
      [ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
        hAssertLe (eV dvS1ValS) (eV dvTmp1),
        hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
        hAssign dvAcc2 (eC 0),
        hForRange dvE dvEBnd (eC 0) nE_E
          (mSeqList
            [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
        hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) ]
    ∀ rem, 264 * w + 1490 + nE * (132 * w + 1200) ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc preStmt wm om rem = some (wm', om, rem') ∧
        rem - (264 * w + 1490 + nE * (132 * w + 1200)) ≤ rem' ∧
        wm' dvAcc2 = ∑ e : N.E, S.qMul e * (valS + valSep e) ^ 2 ∧
        wm' dvTmp1 = S.hScale * S.normSqNat a + S.qScale * E.C0_nat ∧
        (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc2] →
          wm' x = wm x) := by
  intro nE smE SME nE_E qMulP hScE qScE c0E preStmt rem hrem
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have hNormCap : S.normSqNat a ≤ (∑ i : N.I, S.pInv i) * maxA ^ 2 := s1NormSq_le_cap S haLe
  obtain ⟨hl_sm, he_sm⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm
    s1OffSm E.P.W.sm (by decide) hTbl hS1.hdr_sm
  have hsm_mul_w : detDepth E.T a * E.P.W.sm < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.smMul_lt
  have hSM_mul_w : detDepth E.T a * E.P.W.Sm < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.SmMul_lt
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  have he1 : evalHExpr w R A Dc wm (eMul (eV dvS1Depth) smE) =
      some (detDepth E.T a * E.P.W.sm) :=
    evalHExpr_mul (evalHExpr_var_eq hDep) he_sm hsm_mul_w hA.sm_lt
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eMul (eV dvS1Depth) smE)
      (om := om) (rem := rem) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
      hwm ⟨trivial, hl_sm⟩ he1
      (show hExprCost w (eMul (eV dvS1Depth) smE) + 24 ≤ rem by
        simp only [hExprCost, smE]; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hm1_vs : wm1 dvS1ValS = valS := (hfr1 dvS1ValS (by decide) (by decide)).trans hVS
  obtain ⟨wm2, rem2, hev2, hrem2, hfr2⟩ :=
    hRun_hAssertLe (by omega) (e₁ := eV dvS1ValS) (e₂ := eV dvTmp1) (om := om) (rem := rem1)
      (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwm1_lt
      ⟨trivial, trivial⟩ (evalHExpr_var_eq hm1_vs) (evalHExpr_var_eq hv1) hPre.1
      (show hExprCost w (eV dvS1ValS) + hExprCost w (eV dvTmp1) + 108 ≤ rem1 by
        simp only [hExprCost, smE] at hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ≠ dvTmp1 → wm2 x = wm x := fun x hx hne =>
    (hfr2 x hx).trans (hfr1 x hx hne)
  obtain ⟨hl_SM, he_SM⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm2
    s1OffSM E.P.W.Sm (by decide) ((hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl)
    ((hkeep2 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_SM)
  have hm2_dep : wm2 dvS1Depth = detDepth E.T a :=
    (hkeep2 dvS1Depth (by decide) (by decide)).trans hDep
  have he3 : evalHExpr w R A Dc wm2 (eMul (eV dvS1Depth) SME) =
      some (detDepth E.T a * E.P.W.Sm) :=
    evalHExpr_mul (evalHExpr_var_eq hm2_dep) he_SM hSM_mul_w hA.Sm_lt
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eMul (eV dvS1Depth) SME)
      (om := om) (rem := rem2) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
      hwm2_lt ⟨trivial, hl_SM⟩ he3
      (show hExprCost w (eMul (eV dvS1Depth) SME) + 24 ≤ rem2 by
        simp only [hExprCost, smE, SME] at hrem1 hrem2 ⊢; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvAcc2) (e := eC 0) (om := om) (rem := rem3)
      (by decide) trivial hwm3_lt trivial
      (show evalHExpr w R A Dc wm3 (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem3 by
        simp only [hExprCost, smE, SME] at hrem1 hrem2 hrem3 ⊢; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvAcc2] → wm4 x = wm x := fun x hx hnot =>
    (hfr4 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr3 x hx (fun h => hnot (by simp [h]))).trans
        (hkeep2 x hx (fun h => hnot (by simp [h]))))
  have hnE_w : nE < 2 ^ w := by dsimp only [nE]; rw [← hS1.hdr_nE]; exact hwm _
  let keptE : List ℕ := [dvE, dvEBnd, dvTmp3, dvTmp4, dvTmp5, dvAcc2]
  let InvE : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nE ∧ wm' dvEBnd = nE ∧ wm' dvE = nE - n ∧
    wm' dvAcc2 = s1BoxQSum N S valS valSep (nE - n) ∧
    (∀ x, 32 ≤ x → x ∉ keptE → wm' x = wm4 x)
  have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvE n w1 → InvE n w2 := by
    intro n w1 w2 heq ⟨hn, hb, he, ha2, hoth⟩
    refine ⟨hn, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [← heq dvEBnd (by decide)]; exact hb
    · rw [← heq dvE (by decide)]; exact he
    · rw [← heq dvAcc2 (by decide)]; exact ha2
    · rw [← heq x hx]; exact hoth x hx hnot
  have hInv_init : ∀ wm5, (∀ x, 32 ≤ x → wm5 x =
      Function.update (Function.update wm4 dvE 0) dvEBnd nE x) → InvE (nE - 0) wm5 := by
    intro wm5 h5
    refine ⟨le_rfl, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [h5 dvEBnd (by decide), Function.update_self]
    · rw [h5 dvE (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h5 dvAcc2 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hv4, Nat.sub_zero, Nat.sub_self]; rfl
    · have hnb : x ≠ dvEBnd := fun h => hnot (by simp [keptE, h])
      have hne : x ≠ dvE := fun h => hnot (by simp [keptE, h])
      rw [h5 x hx, Function.update_of_ne hnb, Function.update_of_ne hne]
  have hInv_lo : ∀ n wm', InvE n wm' → wm' dvEBnd = nE ∧ wm' dvE = nE - n ∧
      (0 < n → wm' dvE < nE) := fun n wm' ⟨hn, hb, he, _, _⟩ =>
    ⟨hb, he, fun h0 => by omega⟩
  have hStep : ∀ n wm' om' rem', 0 < n → InvE n wm' → (∀ x, wm' x < 2 ^ w) →
      132 * w + 1020 ≤ rem' →
      ∃ wmA omA remA,
        evalMemStmt w R A u Dc
          (mSeqList
            [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ])
          wm' om' rem' = some (wmA, omA, remA) ∧
        rem' - (132 * w + 1020) ≤ remA ∧
        wmA dvE = wm' dvE ∧ wmA dvEBnd = wm' dvEBnd ∧
        InvE (n - 1) (Function.update wmA dvE (wm' dvE + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', he', ha2', hoth'⟩ hwm' hrem'
    let k := nE - n
    have hk_lt : k < nE := by omega
    have hm_eq : ∀ x, 200 ≤ x → wm' x = wm x := fun x hx =>
      (hoth' x (by omega) (not_mem_of_200 (by decide) hx)).trans
        (hkeep4 x (by omega) (not_mem_of_200 (by decide) hx))
    have h_tbl' := (hoth' dvTblPtr (by decide) (by decide)).trans
      ((hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl)
    have h_sp' := (hoth' dvS1SPtr (by decide) (by decide)).trans
      ((hkeep4 dvS1SPtr (by decide) (by decide)).trans hSP)
    have h_vs' := (hoth' dvS1ValS (by decide) (by decide)).trans
      ((hkeep4 dvS1ValS (by decide) (by decide)).trans hVS)
    have h_t2' := (hoth' dvTmp2 (by decide) (by decide)).trans
      ((hfr4 dvTmp2 (by decide) (by decide)).trans hv3)
    obtain ⟨wmA, remA, hevA, hremA, hvA, hkeepA⟩ :=
      hS1BoxLoop_forStep S E hw h200 hBase200 hs200 hBase hsW hA hS1 a haLe valS valSep hs
        hPre.1 hk_lt hwm' hm_eq h_tbl' h_sp' h_vs' h_t2' he' ha2' (fun _ _ => hPre.2 _) hrem'
    refine ⟨wmA, om', remA, hevA, hremA, hkeepA dvE (by decide) (by decide),
      hkeepA dvEBnd (by decide) (by decide), ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
    · rw [Function.update_of_ne (by decide)];
      exact (hkeepA dvEBnd (by decide) (by decide)).trans hb'
    · rw [Function.update_self, he']; omega
    · rw [Function.update_of_ne (by decide), hvA, show nE - (n - 1) = k + 1 by omega]
    · rw [Function.update_of_ne (fun h => hnot (by simp [keptE, h]))]
      exact (hkeepA x hx (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [keptE, h]))).trans (hoth' x hx hnot)
  have hlo_ev : evalHExpr w R A Dc wm4 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi_ev : ∀ wm5, (∀ x, 32 ≤ x → x ≠ dvE → wm5 x = wm4 x) →
      nE_E.LoadsGe 32 w R A Dc wm5 ∧ evalHExpr w R A Dc wm5 nE_E = some nE := by
    intro wm5 h5
    exact hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm5 s1OffNE nE (by decide)
      ((h5 dvTblPtr (by decide) (by decide)).trans ((hkeep4 dvTblPtr (by decide) (by decide)).trans
        hTbl))
      ((h5 _ (by omega) (by dsimp only [dvE]; omega)).trans
        ((hkeep4 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_nE))
  obtain ⟨wm5, om5, rem5, hev5, hrem5, hIF5⟩ :=
    evalMemStmt_hForRange_run (by omega) dvE dvEBnd ⟨by decide, hlt _ (by decide)⟩
      ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0) nE_E _ (132 * w + 1020)
      (by decide) (by decide) trivial ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩
      wm4 om rem4 0 nE hwm4_lt trivial hlo_ev hhi_ev (Nat.zero_le _) hnE_w
      InvE hInv_fr hInv_init hInv_lo hStep (by
        simp only [hExprCost, smE, SME, nE_E, Nat.sub_zero] at hrem1 hrem2 hrem3 hrem4 ⊢
        have : nE * (132 * w + 1020 + 174) ≤ nE * (132 * w + 1200) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
  have hom5 : om5 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
      exact ⟨hAssign_noStoreOut _ _, hAssertLe_noStoreOut _ _, hAssign_noStoreOut _ _,
        hAssign_noStoreOut _ _, hAssign_noStoreOut _ _⟩) hev5
  rw [hom5] at hev5
  rcases hIF5 with ⟨_, _, _, ha2_5, hoth5⟩
  rw [Nat.sub_zero, s1BoxQSum_all] at ha2_5
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  have hkeep5 : ∀ x, 32 ≤ x → x ∉ keptE ++ [dvTmp1, dvTmp2] → wm5 x = wm x := fun x hx hnot => by
    have hkE : x ∉ keptE := fun h => hnot (by simp [h])
    have hk4 : x ∉ [dvTmp1, dvTmp2, dvAcc2] := fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact hnot (by simp [keptE, h])
    exact (hoth5 x hx hkE).trans (hkeep4 x hx hk4)
  have htbl5 : wm5 dvTblPtr = basePtr := (hkeep5 dvTblPtr (by decide) (by decide)).trans hTbl
  obtain ⟨hl_hSc, he_hSc⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm5
    s1OffHScale S.hScale (by decide) htbl5
    ((hkeep5 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_hScale)
  obtain ⟨hl_qSc, he_qSc⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm5
    s1OffQScale S.qScale (by decide) htbl5
    ((hkeep5 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_qScale)
  obtain ⟨hl_c0, he_c0⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm5
    s1OffC0 E.C0_nat (by decide) htbl5
    ((hkeep5 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_C0)
  have hm5_acc1 : wm5 dvAcc1 = S.normSqNat a :=
    (hkeep5 dvAcc1 (by decide) (by decide)).trans hAcc1
  have hnorm_half : S.normSqNat a < 2 ^ (w - 1) := lt_of_le_of_lt hNormCap hA.normCap_lt
  have hmulH_w : S.hScale * S.normSqNat a < 2 ^ w := by
    have : S.hScale * S.normSqNat a ≤ S.hScale * ((∑ i : N.I, S.pInv i) * maxA ^ 2) :=
      Nat.mul_le_mul_left _ hNormCap
    have := hA.enH_lt; omega
  have hmulQ_w : S.qScale * E.C0_nat < 2 ^ w := by have := hA.enH_lt; omega
  have he_rhs_sum_w : S.hScale * S.normSqNat a + S.qScale * E.C0_nat < 2 ^ w := by
    have : S.hScale * S.normSqNat a ≤ S.hScale * ((∑ i : N.I, S.pInv i) * maxA ^ 2) :=
      Nat.mul_le_mul_left _ hNormCap
    have := hA.enH_lt; omega
  have he6_1 : evalHExpr w R A Dc wm5 (eMul hScE (eV dvAcc1)) =
      some (S.hScale * S.normSqNat a) :=
    evalHExpr_mul he_hSc (evalHExpr_var_eq hm5_acc1) hmulH_w hnorm_half
  have he6_2 : evalHExpr w R A Dc wm5 (eMul qScE c0E) = some (S.qScale * E.C0_nat) :=
    evalHExpr_mul he_qSc he_c0 hmulQ_w hA.c0_lt
  have he6 : evalHExpr w R A Dc wm5 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) =
      some (S.hScale * S.normSqNat a + S.qScale * E.C0_nat) :=
    evalHExpr_add he6_1 he6_2 he_rhs_sum_w
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp1)
      (e := eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) (om := om) (rem := rem5) (by decide)
      ⟨⟨⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩, ⟨by decide, hlt _ (by decide)⟩⟩,
        ⟨⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩⟩
      hwm5_lt ⟨⟨hl_hSc, trivial⟩, ⟨hl_qSc, hl_c0⟩⟩ he6
      (show hExprCost w (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) + 24 ≤ rem5 by
        simp only [hExprCost, smE, SME, nE_E, hScE, qScE, c0E, Nat.sub_zero]
          at hrem1 hrem2 hrem3 hrem4 hrem5 ⊢
        have : nE * (132 * w + 1020 + 174) ≤ nE * (132 * w + 1200) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
  have hev56 := hMemStmt_seq_eq (by omega) hwm4_lt hev5 hev6
  have hev46 := hMemStmt_seq_eq (by omega) hwm3_lt hev4 hev56
  have hev36 := hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev46
  have hev26 := hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev36
  have hevAll := hMemStmt_seq_eq (by omega) hwm hev1 hev26
  simp only [hExprCost, smE, SME, nE_E, hScE, qScE, c0E, Nat.sub_zero]
    at hrem1 hrem2 hrem3 hrem4 hrem5 hrem6
  have hne_mul : nE * (132 * w + 1020 + 174) ≤ nE * (132 * w + 1200) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨wm6, rem6, hevAll, by omega, (hfr6 dvAcc2 (by decide) (by decide)).trans ha2_5, hv6,
    fun x hx hnot => ?_⟩
  have h1 : x ≠ dvTmp1 := fun h => hnot (by simp [h])
  have hnot' : x ∉ keptE ++ [dvTmp1, dvTmp2] := fun h => by
    simp only [keptE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h | h | h | h | h) | (h | h) <;> exact hnot (by simp [h])
  exact (hfr6 x hx h1).trans (hkeep5 x hx hnot')

lemma hS1BoxLoop_spec {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr sPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hSP : wm dvS1SPtr = sPtr) (valS : ℕ) (hVS : wm dvS1ValS = valS)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAcc1 : wm dvAcc1 = S.normSqNat a)
    (hDep : wm dvS1Depth = detDepth E.T a)
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ (∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S.natEnergyOK E.C0_nat a (valS, valSep) = true) :
    let nE := Fintype.card N.E
    let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))
    let SME := eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))
    let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
    let qMulP := eLoad (eAdd (eV dvTblPtr) (eC s1OffQMulPtr))
    let hScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffHScale))
    let qScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffQScale))
    let c0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffC0))
    let boxStmt : MemStmt := mSeqList
      [ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
        hAssertLe (eV dvS1ValS) (eV dvTmp1),
        hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
        hAssign dvAcc2 (eC 0),
        hForRange dvE dvEBnd (eC 0) nE_E
          (mSeqList
            [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
        hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)),
        hAssertLe (eV dvAcc2) (eV dvTmp1) ]
    ∀ rem, 264 * w + 1650 + nE * (132 * w + 1200) ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc boxStmt wm om rem = some (wm', om, rem') ∧
        rem - (264 * w + 1650 + nE * (132 * w + 1200)) ≤ rem' ∧
        (∀ x, 32 ≤ x → x ∉ [dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvAcc2] →
          wm' x = wm x) := by
  intro nE smE SME nE_E qMulP hScE qScE c0E boxStmt rem hrem
  obtain ⟨wm6, rem6, hev6, hrem6, hm6_acc2, hm6_t1, hkeep6⟩ :=
    hS1BoxLoop_preEnergy S E hw h200 hBase200 hs200 hBase hsW hA hwm hS1 hTbl hSP valS hVS a haLe
      valSep hs hAcc1 hDep ⟨hAdm.1, hAdm.2.1⟩ rem (by dsimp only [nE] at hrem ⊢; omega)
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm6 om rem6 hev6 hwm).2
  have hEnLe : ∑ e : N.E, S.qMul e * (valS + valSep e) ^ 2 ≤
      S.hScale * S.normSqNat a + S.qScale * E.C0_nat := by
    simpa [ExactRatNormSpec.natEnergyOK] using hAdm.2.2
  obtain ⟨wm7, rem7, hev7, hrem7, hfr7⟩ :=
    hRun_hAssertLe (by omega) (e₁ := eV dvAcc2) (e₂ := eV dvTmp1) (om := om) (rem := rem6)
      (by decide) ⟨⟨by decide, by dsimp only [dvAcc2]; omega⟩,
        ⟨by decide, by dsimp only [dvTmp1]; omega⟩⟩ hwm6_lt
      ⟨trivial, trivial⟩ (by simp [evalHExpr, hm6_acc2]) (by simp [evalHExpr, hm6_t1]) hEnLe
      (show hExprCost w (eV dvAcc2) + hExprCost w (eV dvTmp1) + 108 ≤ rem6 by
        simp only [hExprCost, nE] at hrem hrem6 ⊢; omega)
  have hevAll := evalMemStmt_mSeqList_append (by omega)
    [ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
      hAssertLe (eV dvS1ValS) (eV dvTmp1),
      hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
      hAssign dvAcc2 (eC 0),
      hForRange dvE dvEBnd (eC 0) nE_E
        (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hAssertLe (eV dvTmp3) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
            hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
            hAssign dvAcc2
              (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
      hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) ]
    [ hAssertLe (eV dvAcc2) (eV dvTmp1) ] (by decide) (by decide) wm om wm6 om wm7 om rem rem6 rem7
    hwm hev6 hev7
  simp only [hExprCost, nE] at hrem hrem6 hrem7 ⊢
  exact ⟨wm7, rem7, hevAll, by omega, fun x hx hnot => (hfr7 x hx).trans (hkeep6 x hx hnot)⟩

private lemma box_reject_rem_for {w nE k0 rem rem1 rem2 rem3 rem4a rem4 c1 c2 c3 c4 a b : ℕ}
    (hk0 : k0 < nE)
    (hrem : 264 * w + 1650 + nE * (132 * w + 1200) ≤ rem)
    (h1 : rem - c1 ≤ rem1) (h2 : rem1 - c2 ≤ rem2) (h3 : rem2 - c3 ≤ rem3)
    (h4 : rem3 - c4 ≤ rem4a) (h4' : rem4a ≤ rem4)
    (hc : c1 + c2 + c3 + c4 + (a + b + 356) ≤ 264 * w + 1650) :
    a + b + (k0 * (132 * w + 1020 + 150) + (24 + 12 + 320)) ≤ rem4 := by
  have hm1 : k0 * (132 * w + 1020 + 150) ≤ k0 * (132 * w + 1200) := by
    apply Nat.mul_le_mul_left
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by decide) _
  have hm2 : k0 * (132 * w + 1200) ≤ nE * (132 * w + 1200) :=
    Nat.mul_le_mul_right _ hk0.le
  have hsum : (a + b + (k0 * (132 * w + 1020 + 150) + (24 + 12 + 320))) +
      (c1 + c2 + c3 + c4) ≤ rem := by
    have hstep := Nat.add_le_add hc (hm1.trans hm2)
    have hrew : (a + b + (k0 * (132 * w + 1020 + 150) + (24 + 12 + 320))) +
        (c1 + c2 + c3 + c4) =
        c1 + c2 + c3 + c4 + (a + b + 356) + k0 * (132 * w + 1020 + 150) := by ring
    exact hrew.trans_le (hstep.trans hrem)
  have hs1 : rem - (c1 + c2 + c3 + c4) ≤ rem4a := by
    rw [Nat.sub_add_eq, Nat.sub_add_eq, Nat.sub_add_eq]
    have h12 := (Nat.sub_le_sub_right h1 c2).trans h2
    have h13 := (Nat.sub_le_sub_right h12 c3).trans h3
    exact (Nat.sub_le_sub_right h13 c4).trans h4
  exact (Nat.le_sub_of_add_le hsum).trans (hs1.trans h4')

lemma hS1BoxLoop_reject {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr sPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {m : SeqMachine} {r rem : ℕ}
    (hwm : ∀ x, m.workMem x < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hS1 : S1MemOK S E libOff basePtr m.workMem) (hTbl : m.workMem dvTblPtr = basePtr)
    (hSP : m.workMem dvS1SPtr = sPtr) (valS : ℕ) (hVS : m.workMem dvS1ValS = valS)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), m.workMem (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAcc1 : m.workMem dvAcc1 = S.normSqNat a)
    (hDep : m.workMem dvS1Depth = detDepth E.T a)
    (hBad : ¬ (valS ≤ detDepth E.T a * E.P.W.sm ∧ (∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S.natEnergyOK E.C0_nat a (valS, valSep) = true)) :
    let nE := Fintype.card N.E
    let smE := eLoad (eAdd (eV dvTblPtr) (eC s1OffSm))
    let SME := eLoad (eAdd (eV dvTblPtr) (eC s1OffSM))
    let nE_E := eLoad (eAdd (eV dvTblPtr) (eC s1OffNE))
    let qMulP := eLoad (eAdd (eV dvTblPtr) (eC s1OffQMulPtr))
    let hScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffHScale))
    let qScE := eLoad (eAdd (eV dvTblPtr) (eC s1OffQScale))
    let c0E := eLoad (eAdd (eV dvTblPtr) (eC s1OffC0))
    let boxStmt : MemStmt := mSeqList
      [ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
        hAssertLe (eV dvS1ValS) (eV dvTmp1),
        hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
        hAssign dvAcc2 (eC 0),
        hForRange dvE dvEBnd (eC 0) nE_E
          (mSeqList
            [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
        hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)),
        hAssertLe (eV dvAcc2) (eV dvTmp1) ]
    (boxStmt.AllSlotsLt (2 ^ w)) →
    264 * w + 1650 + nE * (132 * w + 1200) ≤ rem →
    m.pc + 5 * (compileMemStmt w boxStmt).instrCount < 2 ^ w →
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w boxStmt) m r rem = none := by
  intro nE smE SME nE_E qMulP hScE qScE c0E boxStmt hsBox hrem hpc
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  by_cases hS_le : valS ≤ detDepth E.T a * E.P.W.sm
  · by_cases hSep_le : ∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm
    · have hEnF : S.natEnergyOK E.C0_nat a (valS, valSep) = false :=
        Bool.eq_false_iff.mpr fun h => hBad ⟨hS_le, hSep_le, h⟩
      have hEnGt : S.hScale * S.normSqNat a + S.qScale * E.C0_nat <
          ∑ e : N.E, S.qMul e * (valS + valSep e) ^ 2 := by
        have := congrArg (· = true) hEnF
        simpa [ExactRatNormSpec.natEnergyOK] using hEnF
      obtain ⟨wm6, rem6, hev6, hrem6, hm6_acc2, hm6_t1, _⟩ :=
        hS1BoxLoop_preEnergy S E hw h200 hBase200 hs200 hBase hsW hA hwm hS1 hTbl hSP valS hVS
          a haLe valSep hs hAcc1 hDep ⟨hS_le, hSep_le⟩ rem (by dsimp only [nE] at hrem ⊢; omega)
      have hpre_slots : (mSeqList
          [ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
            hAssertLe (eV dvS1ValS) (eV dvTmp1),
            hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
            hAssign dvAcc2 (eC 0),
            hForRange dvE dvEBnd (eC 0) nE_E
              (mSeqList
                [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
                  hAssertLe (eV dvTmp3) (eV dvTmp2),
                  hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
                  hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
                  hAssign dvAcc2
                    (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
            hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)) ]).AllSlotsLt
          (2 ^ w) :=
        ((hAllSlotsLt_mSeqList_append _ _ (by decide) (by decide)).mp hsBox).1
      refine hReject_mSeqList_append_right (by omega) _ [hAssertLe (eV dvAcc2) (eV dvTmp1)]
        (by decide) (by decide) hpre_slots m r rem hwm hp hh hz hpc hev6
        (fun m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 _ hrem1 _ => ?_)
      refine hReject_hAssertLe (by omega) (e₁ := eV dvAcc2) (e₂ := eV dvTmp1) (by decide)
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ m1 r1 rem1
        (by rw [hwm1]; exact (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem
          wm6 m.outMem rem6 hev6 hwm).2) hp1 hh1 hz1 ⟨trivial, trivial⟩
        (evalHExpr_var_eq (by rw [hwm1, hm6_acc2])) (evalHExpr_var_eq (by rw [hwm1, hm6_t1])) hEnGt
        (by simp only [hExprCost, nE] at hrem hrem6 hrem1 ⊢; omega) ?_
      rw [hpc1]
      simp only [boxStmt, mSeqList, compileMemStmt, RStmt.instrCount, Nat.mul_add,
        Nat.add_assoc] at hpc ⊢
      omega
    · have hex : ∃ k, ∃ h : k < nE,
          ¬ (valSep ((eIdx N).symm ⟨k, h⟩) ≤ detDepth E.T a * E.P.W.Sm) := by
        rw [not_forall] at hSep_le
        obtain ⟨e, he⟩ := hSep_le
        exact ⟨(eIdx N e).val, (eIdx N e).isLt, by simpa using he⟩
      obtain ⟨k0, hk0, hbad_k0, hgood_lt⟩ := exists_first_fin (fun k =>
        if h : k < nE then ¬ (valSep ((eIdx N).symm ⟨k, h⟩) ≤ detDepth E.T a * E.P.W.Sm)
        else False) (by obtain ⟨k, hk, hnk⟩ := hex; exact ⟨k, hk, by simp [hk, hnk]⟩)
      have hbad_k0' : detDepth E.T a * E.P.W.Sm < valSep ((eIdx N).symm ⟨k0, hk0⟩) := by
        simp only [hk0, ↓reduceDIte] at hbad_k0; exact lt_of_not_ge hbad_k0
      have hgood_le : ∀ j (hj : j < k0),
          valSep ((eIdx N).symm ⟨j, lt_trans hj hk0⟩) ≤ detDepth E.T a * E.P.W.Sm := by
        intro j hj
        have := hgood_lt j hj
        simp only [lt_trans hj hk0, ↓reduceDIte] at this
        exact not_not.mp this
      obtain ⟨hl_sm, he_sm⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase
        m.workMem s1OffSm E.P.W.sm (by decide) hTbl hS1.hdr_sm
      have he1 : evalHExpr w R A Dc m.workMem (eMul (eV dvS1Depth) smE) =
          some (detDepth E.T a * E.P.W.sm) :=
        evalHExpr_mul (evalHExpr_var_eq hDep) he_sm
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.smMul_lt) hA.sm_lt
      obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eMul (eV dvS1Depth) smE)
          (om := m.outMem) (rem := rem) (by decide)
          ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
          hwm ⟨trivial, hl_sm⟩ he1
          (show hExprCost w (eMul (eV dvS1Depth) smE) + 24 ≤ rem by
            simp only [hExprCost, smE]; omega)
      have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1
        m.outMem rem1 hev1 hwm).2
      have hm1_vs : wm1 dvS1ValS = valS := (hfr1 dvS1ValS (by decide) (by decide)).trans hVS
      obtain ⟨wm2, rem2, hev2, hrem2, hfr2⟩ :=
        hRun_hAssertLe (by omega) (e₁ := eV dvS1ValS) (e₂ := eV dvTmp1)
          (om := m.outMem) (rem := rem1) (by decide)
          ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
          hwm1_lt ⟨trivial, trivial⟩ (evalHExpr_var_eq hm1_vs) (evalHExpr_var_eq hv1)
          hS_le (show hExprCost w (eV dvS1ValS) + hExprCost w (eV dvTmp1) + 108 ≤ rem1 by
            simp only [hExprCost, smE] at hrem1 ⊢; omega)
      have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 m.outMem wm2 m.outMem
        rem2 hev2 hwm1_lt).2
      have hkeep2 : ∀ x, 32 ≤ x → x ≠ dvTmp1 → wm2 x = m.workMem x := fun x hx hne =>
        (hfr2 x hx).trans (hfr1 x hx hne)
      obtain ⟨hl_SM, he_SM⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm2
        s1OffSM E.P.W.Sm (by decide) ((hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl)
        ((hkeep2 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_SM)
      have hm2_dep : wm2 dvS1Depth = detDepth E.T a :=
        (hkeep2 dvS1Depth (by decide) (by decide)).trans hDep
      have he3 : evalHExpr w R A Dc wm2 (eMul (eV dvS1Depth) SME) =
          some (detDepth E.T a * E.P.W.Sm) :=
        evalHExpr_mul (evalHExpr_var_eq hm2_dep) he_SM
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.SmMul_lt) hA.Sm_lt
      obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eMul (eV dvS1Depth) SME)
          (om := m.outMem) (rem := rem2) (by decide)
          ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
          hwm2_lt ⟨trivial, hl_SM⟩ he3
          (show hExprCost w (eMul (eV dvS1Depth) SME) + 24 ≤ rem2 by
            simp only [hExprCost, smE, SME] at hrem1 hrem2 ⊢; omega)
      have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 m.outMem wm3 m.outMem
        rem3 hev3 hwm2_lt).2
      obtain ⟨wm4, rem4, hev4, hrem4a, hv4, hfr4⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvAcc2) (e := eC 0) (om := m.outMem) (rem := rem3)
          (by decide) trivial hwm3_lt trivial
          (show evalHExpr w R A Dc wm3 (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
          (show hExprCost w (eC 0) + 24 ≤ rem3 by
            simp only [hExprCost, smE, SME] at hrem1 hrem2 hrem3 ⊢; omega)
      have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 m.outMem wm4 m.outMem
        rem4 hev4 hwm3_lt).2
      have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvAcc2] → wm4 x = m.workMem x :=
        fun x hx hnot => (hfr4 x hx (fun h => hnot (by simp [h]))).trans
          ((hfr3 x hx (fun h => hnot (by simp [h]))).trans
            (hkeep2 x hx (fun h => hnot (by simp [h]))))
      have hev14 := hMemStmt_seq_eq (by omega) hwm hev1
        (hMemStmt_seq_eq (by omega) hwm1_lt hev2
          (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4))
      let sFor := hForRange dvE dvEBnd (eC 0) nE_E
        (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hAssertLe (eV dvTmp3) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
            hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
            hAssign dvAcc2
              (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ])
      have hsplitBox : boxStmt = mSeqList
          ([ hAssign dvTmp1 (eMul (eV dvS1Depth) smE),
             hAssertLe (eV dvS1ValS) (eV dvTmp1),
             hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
             hAssign dvAcc2 (eC 0) ] ++
           [ sFor,
             hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)),
             hAssertLe (eV dvAcc2) (eV dvTmp1) ]) := rfl
      have hsParts := (hAllSlotsLt_mSeqList_append (B := 2 ^ w) [_, _, _, _] [_, _, _]
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp (hsplitBox ▸ hsBox)
      have hsFor : sFor.AllSlotsLt (2 ^ w) := hsParts.2.1
      have hsBody : (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hAssertLe (eV dvTmp3) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
            hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
            hAssign dvAcc2
              (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]).AllSlotsLt
          (2 ^ w) := hsFor.2.2.2.2.1
      refine hReject_mSeqList_append_right (by omega) _ _ (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) hsParts.1 m r rem
        hwm hp hh hz (by rw [← hsplitBox]; exact hpc) hev14
        (fun m4 r4 rem4 hp4 hh4 hz4 hpc4 hwm4 _ hrem4 _ => ?_)
      have hpc4_for : m4.pc + 5 * (compileMemStmt w sFor).instrCount < 2 ^ w := by
        rw [hpc4]
        simp only [hsplitBox, List.cons_append, List.nil_append, compileMemStmt, mSeqList,
          RStmt.instrCount, Nat.mul_add, Nat.add_assoc] at hpc ⊢
        omega
      refine hEvalRStmt_compileMemStmt_seq_left w R A u Dc sFor _ m4 r4 rem4 ?_
      let keptE : List ℕ := [dvE, dvEBnd, dvTmp3, dvTmp4, dvTmp5, dvAcc2]
      let InvE : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
        n ≤ nE ∧ wm' dvEBnd = nE ∧ wm' dvE = nE - n ∧
        wm' dvAcc2 = s1BoxQSum N S valS valSep (nE - n) ∧
        (∀ x, 32 ≤ x → x ∉ keptE → wm' x = wm4 x)
      have hInv_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvE n w1 → InvE n w2 := by
        intro n w1 w2 heq ⟨hn, hb, he, ha2, hoth⟩
        refine ⟨hn, ?_, ?_, ?_, fun x hx hnot => ?_⟩
        · rw [← heq dvEBnd (by decide)]; exact hb
        · rw [← heq dvE (by decide)]; exact he
        · rw [← heq dvAcc2 (by decide)]; exact ha2
        · rw [← heq x hx]; exact hoth x hx hnot
      have hInv_init : ∀ wm5, (∀ x, 32 ≤ x → wm5 x =
          Function.update (Function.update wm4 dvE 0) dvEBnd nE x) → InvE (nE - 0) wm5 := by
        intro wm5 h5
        refine ⟨le_rfl, ?_, ?_, ?_, fun x hx hnot => ?_⟩
        · rw [h5 dvEBnd (by decide), Function.update_self]
        · rw [h5 dvE (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · rw [h5 dvAcc2 (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hv4, Nat.sub_zero, Nat.sub_self]; rfl
        · have hnb : x ≠ dvEBnd := fun h => hnot (by simp [keptE, h])
          have hne : x ≠ dvE := fun h => hnot (by simp [keptE, h])
          rw [h5 x hx, Function.update_of_ne hnb, Function.update_of_ne hne]
      have hInv_lo : ∀ n wm', InvE n wm' → wm' dvEBnd = nE ∧ wm' dvE = nE - n ∧
          (0 < n → wm' dvE < nE) := fun n wm' ⟨hn, hb, he, _, _⟩ =>
        ⟨hb, he, fun h0 => by omega⟩
      have hStep : ∀ n wm' om' rem', nE - 0 - k0 < n → InvE n wm' → (∀ x, wm' x < 2 ^ w) →
          132 * w + 1020 ≤ rem' →
          ∃ wmA omA remA,
            evalMemStmt w R A u Dc
              (mSeqList
                [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
                  hAssertLe (eV dvTmp3) (eV dvTmp2),
                  hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
                  hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
                  hAssign dvAcc2
                    (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ])
              wm' om' rem' = some (wmA, omA, remA) ∧
            rem' - (132 * w + 1020) ≤ remA ∧
            wmA dvE = wm' dvE ∧ wmA dvEBnd = wm' dvEBnd ∧
            InvE (n - 1) (Function.update wmA dvE (wm' dvE + 1)) := by
        intro n wm' om' rem' hn_gt ⟨hn_le, hb', he', ha2', hoth'⟩ hwm' hrem'
        let k := nE - n
        have hk_lt_k0 : k < k0 := by omega
        have hk_lt : k < nE := lt_trans hk_lt_k0 hk0
        have hm_eq : ∀ x, 200 ≤ x → wm' x = m.workMem x := fun x hx =>
          (hoth' x (by omega) (not_mem_of_200 (by decide) hx)).trans
            (hkeep4 x (by omega) (not_mem_of_200 (by decide) hx))
        obtain ⟨wmA, remA, hevA, hremA, hvA, hkeepA⟩ :=
          hS1BoxLoop_forStep S E hw h200 hBase200 hs200 hBase hsW hA hS1 a haLe valS valSep hs
            hS_le hk_lt hwm' hm_eq
            ((hoth' dvTblPtr (by decide) (by decide)).trans
              ((hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl))
            ((hoth' dvS1SPtr (by decide) (by decide)).trans
              ((hkeep4 dvS1SPtr (by decide) (by decide)).trans hSP))
            ((hoth' dvS1ValS (by decide) (by decide)).trans
              ((hkeep4 dvS1ValS (by decide) (by decide)).trans hVS))
            ((hoth' dvTmp2 (by decide) (by decide)).trans
              ((hfr4 dvTmp2 (by decide) (by decide)).trans hv3))
            he' ha2' (fun j hj => hgood_le j (by omega)) hrem'
        refine ⟨wmA, om', remA, hevA, hremA, hkeepA dvE (by decide) (by decide),
          hkeepA dvEBnd (by decide) (by decide), ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hkeepA dvEBnd (by decide) (by decide)).trans hb'
        · rw [Function.update_self, he']; omega
        · rw [Function.update_of_ne (by decide), hvA, show nE - (n - 1) = k + 1 by omega]
        · rw [Function.update_of_ne (fun h => hnot (by simp [keptE, h]))]
          exact (hkeepA x hx (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h <;> exact hnot (by simp [keptE, h]))).trans
            (hoth' x hx hnot)
      have hnE_w : nE < 2 ^ w := by dsimp only [nE]; rw [← hS1.hdr_nE]; exact hwm _
      have hlo_ev : evalHExpr w R A Dc m4.workMem (eC 0) = some 0 :=
        by simp [evalHExpr, ramWordMask]
      have hhi_ev : ∀ wm5, (∀ x, 32 ≤ x → x ≠ dvE → wm5 x = m4.workMem x) →
          nE_E.LoadsGe 32 w R A Dc wm5 ∧ evalHExpr w R A Dc wm5 nE_E = some nE := by
        intro wm5 h5
        exact hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm5 s1OffNE nE (by decide)
          ((h5 dvTblPtr (by decide) (by decide)).trans (by
            rw [hwm4]; exact (hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl))
          ((h5 _ (by omega) (by dsimp only [dvE]; omega)).trans (by
            rw [hwm4]; exact (hkeep4 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
              hS1.hdr_nE))
      have hrem_for : (hExprCost w (eC 0) + 24) + (hExprCost w nE_E + 24) +
          (k0 * (132 * w + 1020 + 150) + (24 + 12 + 320)) ≤ rem4 :=
        box_reject_rem_for hk0 hrem hrem1 hrem2 hrem3 hrem4a hrem4
          (by simp only [hExprCost, smE, SME, nE_E]; omega)
      refine hReject_hForRange_at (by omega) (by omega) dvE dvEBnd ⟨by decide, hlt _ (by decide)⟩
        ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0) nE_E _ hsBody (132 * w + 1020) 320
        (by decide) (by decide) trivial ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩ m4 r4 rem4 k0 0 nE
        (by rw [hwm4]; exact hwm4_lt) hp4 hh4 hz4 trivial hlo_ev hhi_ev hk0 hnE_w InvE hInv_fr
        (by intro wm5 h5; rw [hwm4] at h5; exact hInv_init wm5 h5) hInv_lo hStep
        (fun m5 r5 rem5 hp5 hh5 hz5 hwm5 hI5 hrem5 hpc5 => ?_) hrem_for hpc4_for
      have hk5_e : m5.workMem dvE = k0 := by
        rw [hI5.2.2.1, Nat.sub_zero, Nat.sub_sub_self hk0.le]
      have h5_sp : m5.workMem dvS1SPtr = sPtr :=
        (hI5.2.2.2.2 dvS1SPtr (by decide) (by decide)).trans
          ((hkeep4 dvS1SPtr (by decide) (by decide)).trans hSP)
      have h5_sk : m5.workMem (sPtr + k0) = valSep ((eIdx N).symm ⟨k0, hk0⟩) :=
        (hI5.2.2.2.2 (sPtr + k0) (by omega) (not_mem_of_200 (by decide) (by omega))).trans
          ((hkeep4 (sPtr + k0) (by omega) (not_mem_of_200 (by decide) (by omega))).trans
            (hs ⟨k0, hk0⟩))
      have hk0_w : sPtr + k0 < 2 ^ w := by omega
      have he_sadd5 : evalHExpr w R A Dc m5.workMem (eAdd (eV dvS1SPtr) (eV dvE)) =
          some (sPtr + k0) :=
        evalHExpr_add (evalHExpr_var_eq h5_sp) (evalHExpr_var_eq hk5_e) hk0_w
      obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eLoad (eAdd (eV dvS1SPtr) (eV dvE)))
          (om := m5.outMem) (rem := rem5) (val := valSep ((eIdx N).symm ⟨k0, hk0⟩)) (by decide)
          ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
          hwm5 ⟨⟨trivial, trivial⟩, sPtr + k0, he_sadd5, by omega⟩
          (by rw [evalHExpr, he_sadd5]; exact congrArg some h5_sk)
          (show hExprCost w (eLoad (eAdd (eV dvS1SPtr) (eV dvE))) + 24 ≤ rem5 by
            simp only [hExprCost]; omega)
      have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ m5.workMem m5.outMem wm6
        m5.outMem rem6 hev6 hwm5).2
      have h6_t2 : wm6 dvTmp2 = detDepth E.T a * E.P.W.Sm :=
        (hfr6 dvTmp2 (by decide) (by decide)).trans
          ((hI5.2.2.2.2 dvTmp2 (by decide) (by decide)).trans
            ((hfr4 dvTmp2 (by decide) (by decide)).trans hv3))
      have hbody_split : mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
            hAssertLe (eV dvTmp3) (eV dvTmp2),
            hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
            hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
            hAssign dvAcc2
              (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ] =
          mSeqList ([hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE)))] ++
            [ hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]) := rfl
      rw [hbody_split] at hpc5 ⊢
      refine hReject_mSeqList_append_right (by omega) _ _ (by decide) (by decide) hsBody.1
        m5 r5 rem5 hwm5 hp5 hh5 hz5 hpc5 hev6
        (fun m6 r6 rem6 hp6 hh6 hz6 hpc6 hwm6 _ hrem6' _ => ?_)
      refine hEvalRStmt_compileMemStmt_seq_left w R A u Dc (hAssertLe (eV dvTmp3) (eV dvTmp2)) _
        m6 r6 rem6 ?_
      have hpc6_le :
          m6.pc + 5 * (compileMemStmt w (hAssertLe (eV dvTmp3) (eV dvTmp2))).instrCount <
            2 ^ w := by
        rw [hpc6]
        simp only [List.cons_append, List.nil_append, mSeqList, compileMemStmt, RStmt.instrCount,
          Nat.mul_add, Nat.add_assoc] at hpc5 ⊢
        omega
      refine hReject_hAssertLe (by omega) (e₁ := eV dvTmp3) (e₂ := eV dvTmp2) (by decide)
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ m6 r6 rem6
        (by rw [hwm6]; exact hwm6_lt) hp6 hh6 hz6 ⟨trivial, trivial⟩
        (evalHExpr_var_eq (by rw [hwm6, hv6])) (evalHExpr_var_eq (by rw [hwm6, h6_t2])) hbad_k0'
        (by simp only [hExprCost] at hrem6 ⊢; omega) hpc6_le
  · have hS_gt : detDepth E.T a * E.P.W.sm < valS := lt_of_not_ge hS_le
    obtain ⟨hl_sm, he_sm⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase
      m.workMem s1OffSm E.P.W.sm (by decide) hTbl hS1.hdr_sm
    have he1 : evalHExpr w R A Dc m.workMem (eMul (eV dvS1Depth) smE) =
        some (detDepth E.T a * E.P.W.sm) :=
      evalHExpr_mul (evalHExpr_var_eq hDep) he_sm
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.smMul_lt) hA.sm_lt
    obtain ⟨wm1, rem1, hev1, hrem1a, hv1, hfr1⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eMul (eV dvS1Depth) smE)
        (om := m.outMem) (rem := rem) (by decide)
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
        hwm ⟨trivial, hl_sm⟩ he1
        (show hExprCost w (eMul (eV dvS1Depth) smE) + 24 ≤ rem by
          simp only [hExprCost, smE]; omega)
    have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1
      m.outMem rem1 hev1 hwm).2
    have hm1_vs : wm1 dvS1ValS = valS := (hfr1 dvS1ValS (by decide) (by decide)).trans hVS
    have hsParts := (hAllSlotsLt_mSeqList_append [hAssign dvTmp1 (eMul (eV dvS1Depth) smE)]
      [ hAssertLe (eV dvS1ValS) (eV dvTmp1),
        hAssign dvTmp2 (eMul (eV dvS1Depth) SME),
        hAssign dvAcc2 (eC 0),
        hForRange dvE dvEBnd (eC 0) nE_E
          (mSeqList
            [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1SPtr) (eV dvE))),
              hAssertLe (eV dvTmp3) (eV dvTmp2),
              hAssign dvTmp4 (eAdd (eV dvS1ValS) (eV dvTmp3)),
              hAssign dvTmp5 (eLoad (eAdd qMulP (eV dvE))),
              hAssign dvAcc2
                (eAdd (eV dvAcc2) (eMul (eV dvTmp5) (eMul (eV dvTmp4) (eV dvTmp4)))) ]),
        hAssign dvTmp1 (eAdd (eMul hScE (eV dvAcc1)) (eMul qScE c0E)),
        hAssertLe (eV dvAcc2) (eV dvTmp1) ] (by decide) (by decide)).mp hsBox
    refine hReject_mSeqList_append_right (by omega) _ _ (by decide) (by decide) hsParts.1 m r rem
      hwm hp hh hz hpc hev1 (fun m1 r1 rem1 hp1 hh1 hz1 hpc1 hwm1 _ hrem1 _ => ?_)
    refine hEvalRStmt_compileMemStmt_seq_left w R A u Dc (hAssertLe (eV dvS1ValS) (eV dvTmp1)) _
      m1 r1 rem1 ?_
    have hpc1_le :
        m1.pc + 5 * (compileMemStmt w (hAssertLe (eV dvS1ValS) (eV dvTmp1))).instrCount <
          2 ^ w := by
      rw [hpc1]
      simp only [boxStmt, compileMemStmt, mSeqList, RStmt.instrCount, Nat.mul_add,
        Nat.add_assoc] at hpc ⊢
      omega
    refine hReject_hAssertLe (by omega) (e₁ := eV dvS1ValS) (e₂ := eV dvTmp1) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ m1 r1 rem1
      (by rw [hwm1]; exact hwm1_lt) hp1 hh1 hz1 ⟨trivial, trivial⟩
      (evalHExpr_var_eq (by rw [hwm1, hm1_vs])) (evalHExpr_var_eq (by rw [hwm1, hv1])) hS_gt
      (by simp only [hExprCost, smE] at hrem hrem1a hrem1 ⊢; omega) hpc1_le

def s1CheckCost (nI nE w : ℕ) : ℕ :=
  3000 + 450 * w + w * (240 * w + 1150) + nI * (1600 + 420 * w) + nE * (132 * w + 1200)

lemma evalMemStmt_hS1CheckBoxAdmitted {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr aPtr sPtr maxA : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hAP : wm dvS1APtr = aPtr) (hSP : wm dvS1SPtr = sPtr) (valS : ℕ) (hVS : wm dvS1ValS = valS)
    (hW : wm dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), wm (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hAdm : valS ≤ detDepth E.T a * E.P.W.sm ∧ (∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S.natEnergyOK E.C0_nat a (valS, valSep) = true)
    {rem : ℕ} (hrem : s1CheckCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1CheckBoxAdmitted wm om rem = some (wm', om, rem') ∧
      rem - s1CheckCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem' ∧
      wm' dvS1Depth = detDepth E.T a ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvE, dvEBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
        dvAcc1, dvAcc2, dvS1Depth] → wm' x = wm x) := by
  have hBound : S.normSqNat a < 2 ^ (w - 1) ∧ (maxDem N a) ^ 2 < 2 ^ (w - 1) := by
    have hMax : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
    exact ⟨lt_of_le_of_lt (s1NormSq_le_cap S haLe) hA.normCap_lt,
      lt_of_le_of_lt (Nat.pow_le_pow_left hMax 2) hA.maxSq_lt⟩
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvAcc1) (e := eC 0) (by decide) trivial hwm trivial
      (show evalHExpr w R A Dc wm (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem by simp [hExprCost, s1CheckCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eC 0) (by decide) trivial hwm1_lt trivial
      (show evalHExpr w R A Dc wm1 (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem1 by simp [hExprCost, s1CheckCost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvAcc1, dvTmp3] → wm2 x = wm x := fun x hx hnot =>
    (hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h])))
  have hS1_2 : S1MemOK S E libOff basePtr wm2 := by
    have heq2 : ∀ off, 200 ≤ basePtr + off → wm2 (basePtr + off) = wm (basePtr + off) :=
      fun _ ho => hkeep2 _ (by omega) (not_mem_of_200 (by decide) ho)
    refine
      { hdr_nI := (heq2 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq2 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq2 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq2 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq2 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq2 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq2 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq2 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq2 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq2 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq2 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq2 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq2 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq2 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq2 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq2 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq2 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq2 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq2 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq2 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq2 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq2 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq2 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq2 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq2 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq2 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq2 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq2 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq2 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq2 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq2 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  obtain ⟨wm3, rem3, hev3, hrem3, hAcc3, hMx3, hfr3⟩ :=
    hS1NormSq_spec S E hw h200 hBase200 ha200 hBase haW hwm2_lt hS1_2
      ((hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkeep2 dvS1APtr (by decide) (by decide)).trans hAP) a
      (fun i => (hkeep2 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans (ha i))
      hBound rem2 ((hfr2 dvAcc1 (by decide) (by decide)).trans hv1) hv2
      (by dsimp only [hExprCost, s1CheckCost] at *; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1] →
      wm3 x = wm x := fun x hx hnot =>
    (hfr3 x hx hnot).trans (hkeep2 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact hnot (by simp [h]))
  have hS1_3 : S1MemOK S E libOff basePtr wm3 := by
    have heq3 : ∀ off, 200 ≤ basePtr + off → wm3 (basePtr + off) = wm (basePtr + off) :=
      fun _ ho => hkeep3 _ (by omega) (not_mem_of_200 (by decide) ho)
    exact
      { hdr_nI := (heq3 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq3 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq3 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq3 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq3 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq3 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq3 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq3 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq3 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq3 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq3 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq3 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq3 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq3 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq3 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq3 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq3 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq3 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq3 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq3 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq3 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq3 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq3 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq3 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq3 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq3 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq3 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq3 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq3 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq3 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq3 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  obtain ⟨wm4, rem4, hev4, hrem4, hDep4, hfr4⟩ :=
    hS1DetKBlk_spec S E hw h200 hBase200 hBase hA hwm3_lt hS1_3
      ((hkeep3 dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkeep3 dvW (by decide) (by decide)).trans hW) a haLe hAcc3 hMx3 rem3
      (by have : w * (228 * w + 1098) ≤ w * (240 * w + 1150) := Nat.mul_le_mul_left _ (by omega)
          simp only [hExprCost, s1CheckCost] at hrem hrem1 hrem2 hrem3 ⊢; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
      dvAcc1, dvS1Depth] → wm4 x = wm x := fun x hx hnot =>
    (hfr4 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> exact hnot (by simp [h])).trans
      (hkeep3 x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> exact hnot (by simp [h]))
  have hS1_4 : S1MemOK S E libOff basePtr wm4 := by
    have heq4 : ∀ off, 200 ≤ basePtr + off → wm4 (basePtr + off) = wm (basePtr + off) :=
      fun _ ho => hkeep4 _ (by omega) (not_mem_of_200 (by decide) ho)
    exact
      { hdr_nI := (heq4 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq4 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq4 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq4 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq4 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq4 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq4 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq4 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq4 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq4 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq4 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq4 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq4 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq4 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq4 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq4 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq4 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq4 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq4 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq4 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq4 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq4 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq4 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq4 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq4 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq4 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq4 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq4 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq4 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq4 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq4 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  have hm4_acc1 : wm4 dvAcc1 = S.normSqNat a :=
    (hfr4 dvAcc1 (by decide) (by decide)).trans hAcc3
  obtain ⟨wm5, rem5, hev5, hrem5, hfr5⟩ :=
    hS1BoxLoop_spec S E hw h200 hBase200 hs200 hBase hsW hA hwm4_lt hS1_4
      ((hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkeep4 dvS1SPtr (by decide) (by decide)).trans hSP)
      valS ((hkeep4 dvS1ValS (by decide) (by decide)).trans hVS) a haLe valSep
      (fun e => (hkeep4 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans (hs e))
      hm4_acc1 hDep4 hAdm rem4 (by
        have : w * (228 * w + 1098) ≤ w * (240 * w + 1150) := Nat.mul_le_mul_left _ (by omega)
        simp only [hExprCost, s1CheckCost] at hrem hrem1 hrem2 hrem3 hrem4 ⊢; omega)
  have hev13 := evalMemStmt_mSeqList_append (by omega) [hAssign dvAcc1 (eC 0),
      hAssign dvTmp3 (eC 0)] [_] (by decide) (by decide) wm om wm2 om wm3 om rem rem2 rem3
    hwm (hMemStmt_seq_eq (by omega) hwm hev1 hev2) hev3
  have hev14 := evalMemStmt_mSeqList_append (by omega) _ _ (by decide) (by decide) wm om wm3 om
    wm4 om rem rem3 rem4 hwm hev13 hev4
  have hevAll := evalMemStmt_mSeqList_append (by omega) _ _ (by decide) (by decide) wm om wm4 om
    wm5 om rem rem4 rem5 hwm hev14 hev5
  refine ⟨wm5, rem5, hevAll, by
    have : w * (228 * w + 1098) ≤ w * (240 * w + 1150) := Nat.mul_le_mul_left _ (by omega)
    simp only [hExprCost, s1CheckCost] at hrem hrem1 hrem2 hrem3 hrem4 hrem5 ⊢; omega,
    (hfr5 dvS1Depth (by decide) (by decide)).trans hDep4, fun x hx hnot => ?_⟩
  exact (hfr5 x hx fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> exact hnot (by simp [h])).trans
    (hkeep4 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> exact hnot (by simp [h]))

lemma evalRStmt_hS1CheckBoxAdmitted_reject {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr aPtr sPtr maxA : ℕ}
    (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr) (hs200 : 200 ≤ sPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hsW : sPtr + Fintype.card N.E < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {m : SeqMachine} {r rem : ℕ}
    (hwm : ∀ x, m.workMem x < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hS1 : S1MemOK S E libOff basePtr m.workMem) (hTbl : m.workMem dvTblPtr = basePtr)
    (hAP : m.workMem dvS1APtr = aPtr) (hSP : m.workMem dvS1SPtr = sPtr)
    (valS : ℕ) (hVS : m.workMem dvS1ValS = valS) (hW : m.workMem dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), m.workMem (aPtr + i.val) = a ((iIdx N).symm i))
    (valSep : N.E → ℕ)
    (hs : ∀ e : Fin (Fintype.card N.E), m.workMem (sPtr + e.val) = valSep ((eIdx N).symm e))
    (hBad : ¬ (valS ≤ detDepth E.T a * E.P.W.sm ∧ (∀ e, valSep e ≤ detDepth E.T a * E.P.W.Sm) ∧
      S.natEnergyOK E.C0_nat a (valS, valSep) = true))
    (hrem : s1CheckCost (Fintype.card N.I) (Fintype.card N.E) w ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w hS1CheckBoxAdmitted).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w hS1CheckBoxAdmitted) m r rem =
      none := by
  have hBound : S.normSqNat a < 2 ^ (w - 1) ∧ (maxDem N a) ^ 2 < 2 ^ (w - 1) := by
    have hMax : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
    exact ⟨lt_of_le_of_lt (s1NormSq_le_cap S haLe) hA.normCap_lt,
      lt_of_le_of_lt (Nat.pow_le_pow_left hMax 2) hA.maxSq_lt⟩
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvAcc1) (e := eC 0) (by decide) trivial hwm trivial
      (show evalHExpr w R A Dc m.workMem (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem by simp [hExprCost, s1CheckCost] at *; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1
    m.outMem rem1 hev1 hwm).2
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eC 0) (by decide) trivial hwm1_lt trivial
      (show evalHExpr w R A Dc wm1 (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem1 by simp [hExprCost, s1CheckCost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 m.outMem wm2 m.outMem
    rem2 hev2 hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvAcc1, dvTmp3] → wm2 x = m.workMem x := fun x hx hnot =>
    (hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h])))
  have hS1_2 : S1MemOK S E libOff basePtr wm2 := by
    have heq2 : ∀ off, 200 ≤ basePtr + off → wm2 (basePtr + off) = m.workMem (basePtr + off) :=
      fun _ ho => hkeep2 _ (by omega) (not_mem_of_200 (by decide) ho)
    exact
      { hdr_nI := (heq2 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq2 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq2 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq2 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq2 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq2 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq2 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq2 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq2 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq2 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq2 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq2 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq2 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq2 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq2 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq2 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq2 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq2 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq2 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq2 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq2 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq2 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq2 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq2 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq2 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq2 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq2 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq2 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq2 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq2 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq2 _ (by omega)]
          exact (hkeep2 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq2 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq2 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq2 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  obtain ⟨wm3, rem3, hev3, hrem3, hAcc3, hMx3, hfr3⟩ :=
    hS1NormSq_spec S E hw h200 hBase200 ha200 hBase haW hwm2_lt hS1_2
      ((hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkeep2 dvS1APtr (by decide) (by decide)).trans hAP) a
      (fun i => (hkeep2 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans (ha i))
      hBound rem2 ((hfr2 dvAcc1 (by decide) (by decide)).trans hv1) hv2
      (by dsimp only [hExprCost, s1CheckCost] at *; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 m.outMem wm3 m.outMem
    rem3 hev3 hwm2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvAcc1] →
      wm3 x = m.workMem x := fun x hx hnot =>
    (hfr3 x hx hnot).trans (hkeep2 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact hnot (by simp [h]))
  have hS1_3 : S1MemOK S E libOff basePtr wm3 := by
    have heq3 : ∀ off, 200 ≤ basePtr + off → wm3 (basePtr + off) = m.workMem (basePtr + off) :=
      fun _ ho => hkeep3 _ (by omega) (not_mem_of_200 (by decide) ho)
    exact
      { hdr_nI := (heq3 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq3 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq3 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq3 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq3 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq3 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq3 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq3 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq3 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq3 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq3 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq3 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq3 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq3 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq3 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq3 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq3 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq3 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq3 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq3 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq3 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq3 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq3 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq3 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq3 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq3 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq3 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq3 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq3 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq3 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq3 _ (by omega)]
          exact (hkeep3 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq3 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq3 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq3 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  obtain ⟨wm4, rem4, hev4, hrem4, hDep4, hfr4⟩ :=
    hS1DetKBlk_spec S E hw h200 hBase200 hBase hA hwm3_lt hS1_3
      ((hkeep3 dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkeep3 dvW (by decide) (by decide)).trans hW) a haLe hAcc3 hMx3 rem3
      (by have : w * (228 * w + 1098) ≤ w * (240 * w + 1150) := Nat.mul_le_mul_left _ (by omega)
          simp only [hExprCost, s1CheckCost] at hrem hrem1 hrem2 hrem3 ⊢; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 m.outMem wm4 m.outMem
    rem4 hev4 hwm3_lt).2
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5,
      dvAcc1, dvS1Depth] → wm4 x = m.workMem x := fun x hx hnot =>
    (hfr4 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> exact hnot (by simp [h])).trans
      (hkeep3 x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h <;> exact hnot (by simp [h]))
  have hS1_4 : S1MemOK S E libOff basePtr wm4 := by
    have heq4 : ∀ off, 200 ≤ basePtr + off → wm4 (basePtr + off) = m.workMem (basePtr + off) :=
      fun _ ho => hkeep4 _ (by omega) (not_mem_of_200 (by decide) ho)
    exact
      { hdr_nI := (heq4 _ (by omega)).trans hS1.hdr_nI
        hdr_nE := (heq4 _ (by omega)).trans hS1.hdr_nE
        hdr_nV := (heq4 _ (by omega)).trans hS1.hdr_nV
        hdr_j0 := (heq4 _ (by omega)).trans hS1.hdr_j0
        hdr_Mnat := (heq4 _ (by omega)).trans hS1.hdr_Mnat
        hdr_j0M := (heq4 _ (by omega)).trans hS1.hdr_j0M
        hdr_sm := (heq4 _ (by omega)).trans hS1.hdr_sm
        hdr_SM := (heq4 _ (by omega)).trans hS1.hdr_SM
        hdr_dm := (heq4 _ (by omega)).trans hS1.hdr_dm
        hdr_ib := (heq4 _ (by omega)).trans hS1.hdr_ib
        hdr_bj := (heq4 _ (by omega)).trans hS1.hdr_bj
        hdr_bs := (heq4 _ (by omega)).trans hS1.hdr_bs
        hdr_bS := (heq4 _ (by omega)).trans hS1.hdr_bS
        hdr_kb := (heq4 _ (by omega)).trans hS1.hdr_kb
        hdr_CS := (heq4 _ (by omega)).trans hS1.hdr_CS
        hdr_recSize := (heq4 _ (by omega)).trans hS1.hdr_recSize
        hdr_C0 := (heq4 _ (by omega)).trans hS1.hdr_C0
        hdr_hScale := (heq4 _ (by omega)).trans hS1.hdr_hScale
        hdr_qScale := (heq4 _ (by omega)).trans hS1.hdr_qScale
        hdr_pwbC := (heq4 _ (by omega)).trans hS1.hdr_pwbC
        hdr_tagSel := (heq4 _ (by omega)).trans hS1.hdr_tagSel
        hdr_tagPay := (heq4 _ (by omega)).trans hS1.hdr_tagPay
        hdr_tagCnt := (heq4 _ (by omega)).trans hS1.hdr_tagCnt
        hdr_tagRec := (heq4 _ (by omega)).trans hS1.hdr_tagRec
        hdr_gICnt := (heq4 _ (by omega)).trans hS1.hdr_gICnt
        hdr_Cd := (heq4 _ (by omega)).trans hS1.hdr_Cd
        hdr_libOff := (heq4 _ (by omega)).trans hS1.hdr_libOff
        hdr_arity := (heq4 _ (by omega)).trans hS1.hdr_arity
        hdr_oJ := (heq4 _ (by omega)).trans hS1.hdr_oJ
        hdr_recInStart := (heq4 _ (by omega)).trans hS1.hdr_recInStart
        pInv_eq := fun i => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.pInvPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.pInvPtr_ge; omega))).trans (hS1.pInv_eq i)
        qMul_eq := fun e => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.qMulPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.qMulPtr_ge; omega))).trans (hS1.qMul_eq e)
        dVec_eq := fun g i => by
          rw [heq4 _ (by omega)]
          exact (hkeep4 _ (by have := hS1.dVecPtr_ge; omega)
            (not_mem_of_200 (by decide) (by have := hS1.dVecPtr_ge; omega))).trans
            (hS1.dVec_eq g i)
        pInvPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.pInvPtr_ge
        qMulPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.qMulPtr_ge
        dVecPtr_ge := by rw [heq4 _ (by omega)]; exact hS1.dVecPtr_ge
        pInvPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.pInvPtr_lt
        qMulPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.qMulPtr_lt
        dVecPtr_lt := by rw [heq4 _ (by omega)]; exact hS1.dVecPtr_lt
        mem_range_ge32 := fun off h => (heq4 off (by omega)).trans (hS1.mem_range_ge32 off h) }
  have hev13 := evalMemStmt_mSeqList_append (by omega) [hAssign dvAcc1 (eC 0),
      hAssign dvTmp3 (eC 0)] [_] (by decide) (by decide) m.workMem m.outMem wm2 m.outMem wm3
    m.outMem rem rem2 rem3 hwm (hMemStmt_seq_eq (by omega) hwm hev1 hev2) hev3
  have hev14 := evalMemStmt_mSeqList_append (by omega) _ _ (by decide) (by decide) m.workMem
    m.outMem wm3 m.outMem wm4 m.outMem rem rem3 rem4 hwm hev13 hev4
  have hsAll := hS1CheckBoxAdmitted_allSlotsLt w (by omega) h200
  have hsParts := (hAllSlotsLt_mSeqList_append (B := 2 ^ w)
    [_, _, _, _, _, _, _] [_, _, _, _, _, _, _]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp hsAll
  refine hReject_mSeqList_append_right (by omega) _ _ (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _) hsParts.1 m r rem
    hwm hp hh hz hpc hev14 (fun m4 r4 rem4 hp4 hh4 hz4 hpc4 hwm4 _ hrem4 _ => ?_)
  refine hS1BoxLoop_reject S E hw h200 hBase200 hs200 hBase hsW hA
    (by rw [hwm4]; exact hwm4_lt) hp4 hh4 hz4 (by rw [hwm4]; exact hS1_4)
    (by rw [hwm4]; exact (hkeep4 dvTblPtr (by decide) (by decide)).trans hTbl)
    (by rw [hwm4]; exact (hkeep4 dvS1SPtr (by decide) (by decide)).trans hSP)
    valS (by rw [hwm4]; exact (hkeep4 dvS1ValS (by decide) (by decide)).trans hVS) a haLe valSep
    (fun e => by rw [hwm4]; exact (hkeep4 _ (by omega)
      (not_mem_of_200 (by decide) (by omega))).trans (hs e))
    (by rw [hwm4]; exact (hfr4 dvAcc1 (by decide) (by decide)).trans hAcc3)
    (by rw [hwm4]; exact hDep4) hBad hsParts.2
    (by have : w * (228 * w + 1098) ≤ w * (240 * w + 1150) := Nat.mul_le_mul_left _ (by omega)
        simp only [hExprCost, s1CheckCost] at hrem hrem1 hrem2 hrem3 hrem4 ⊢; omega) ?_
  rw [hpc4]
  simp only [hS1CheckBoxAdmitted, mSeqList, compileMemStmt, RStmt.instrCount, Nat.mul_add,
    Nat.add_assoc] at hpc ⊢
  omega

def s1FindGICost (nI gICnt w : ℕ) : ℕ :=
  700 + nI * 400 + gICnt * (850 + nI * (132 * w + 1110))

private def s1AnyNZ (N : WireNetworkSpec) (a : N.I → ℕ) (k : ℕ) : Prop :=
  ∃ r < k, ∃ hr : r < Fintype.card N.I, a ((iIdx N).symm ⟨r, hr⟩) ≠ 0

private lemma hS1FindDetGI_stepI {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr aPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w) (hA : S1ArithOK S E w maxA)
    {wm wmB : ℕ → ℕ} (hS1 : S1MemOK S E libOff basePtr wm)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    {j : ℕ} (hj_lt : j < (gIList N E.T.KI).length)
    (hwmB_eq : ∀ x, 200 ≤ x → wmB x = wm x)
    (hB_tbl : wmB dvTblPtr = basePtr) (hB_ap : wmB dvS1APtr = aPtr)
    (hB_j : wmB dvJ = j) (hB_dep : wmB dvS1Depth = detDepth E.T a)
    (ni : ℕ) (wi omi : ℕ → ℕ) (remi : ℕ) (hni : 0 < ni)
    (hInv : ni ≤ Fintype.card N.I ∧ wi dvIBnd = Fintype.card N.I ∧
      wi dvI = Fintype.card N.I - ni ∧
      (wi dvTmp2 = if ∀ r < Fintype.card N.I - ni, ∃ hr : r < Fintype.card N.I,
          a ((iIdx N).symm ⟨r, hr⟩) ≤
            detDepth E.T a * E.T.d_vec ((gIList N E.T.KI)[j]'hj_lt) ((iIdx N).symm ⟨r, hr⟩)
        then 1 else 0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvTmp3, dvTmp4] → wi x = wmB x))
    (hwi : ∀ x, wi x < 2 ^ w) (hremi : 132 * w + 930 ≤ remi) :
    ∃ wi' omi' remi',
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
            hAssign dvTmp4 (eMul (eV dvS1Depth)
              (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
                (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
                  (eV dvI))))),
            hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop (hAssign dvTmp2 (eC 0)) ])
        wi omi remi = some (wi', omi', remi') ∧
      remi - (132 * w + 930) ≤ remi' ∧ wi' dvI = wi dvI ∧ wi' dvIBnd = wi dvIBnd ∧
      (ni - 1 ≤ Fintype.card N.I ∧
        Function.update wi' dvI (wi dvI + 1) dvIBnd = Fintype.card N.I ∧
        Function.update wi' dvI (wi dvI + 1) dvI = Fintype.card N.I - (ni - 1) ∧
        (Function.update wi' dvI (wi dvI + 1) dvTmp2 =
          if ∀ r < Fintype.card N.I - (ni - 1), ∃ hr : r < Fintype.card N.I,
              a ((iIdx N).symm ⟨r, hr⟩) ≤
                detDepth E.T a * E.T.d_vec ((gIList N E.T.KI)[j]'hj_lt) ((iIdx N).symm ⟨r, hr⟩)
          then 1 else 0) ∧
        (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvTmp3, dvTmp4] →
          Function.update wi' dvI (wi dvI + 1) x = wmB x)) := by
  let nI := Fintype.card N.I
  let gIs := gIList N E.T.KI
  let allOK : ℕ → Prop := fun k => ∀ r < k, ∃ hr : r < nI,
    a ((iIdx N).symm ⟨r, hr⟩) ≤
      detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨r, hr⟩)
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  rcases hInv with ⟨hni_le, hbi, hii, ht2i, hothi⟩
  let i := nI - ni
  have hi_lt : i < nI := by omega
  have hwi_eq : ∀ x, 200 ≤ x → wi x = wm x := fun x hx =>
    (hothi x (by omega) (not_mem_of_200 (by decide) hx)).trans (hwmB_eq x hx)
  have hi_ap : wi dvS1APtr = aPtr := (hothi dvS1APtr (by decide) (by decide)).trans hB_ap
  have hi_ak : wi (aPtr + i) = a ((iIdx N).symm ⟨i, hi_lt⟩) :=
    (hwi_eq _ (by omega)).trans (ha ⟨i, hi_lt⟩)
  have hak_w : aPtr + i < 2 ^ w := by omega
  have he1_add : evalHExpr w R A Dc wi (eAdd (eV dvS1APtr) (eV dvI)) = some (aPtr + i) :=
    evalHExpr_add (evalHExpr_var_eq hi_ap) (evalHExpr_var_eq hii) hak_w
  obtain ⟨wi1, remi1, hevi1, hremi1, hvi1, hfri1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp3)
      (e := eLoad (eAdd (eV dvS1APtr) (eV dvI))) (om := omi) (rem := remi)
      (val := a ((iIdx N).symm ⟨i, hi_lt⟩)) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwi
      ⟨⟨trivial, trivial⟩, aPtr + i, he1_add, by omega⟩
      (by rw [evalHExpr, he1_add]; exact congrArg some hi_ak)
      (show hExprCost w (eLoad (eAdd (eV dvS1APtr) (eV dvI))) + 24 ≤ remi by
        simp only [hExprCost]; omega)
  have hwi1_lt := (evalMemStmt_props w R A u Dc (by omega) remi _ wi omi wi1 omi remi1
    hevi1 hwi).2
  have h1_tbl : wi1 dvTblPtr = basePtr := (hfri1 dvTblPtr (by decide) (by decide)).trans
    ((hothi dvTblPtr (by decide) (by decide)).trans hB_tbl)
  have h1_nI : wi1 (basePtr + s1OffNI) = nI :=
    (hfri1 _ (by omega) (by dsimp only [dvTmp3]; omega)).trans
      ((hwi_eq _ (by omega)).trans hS1.hdr_nI)
  have h1_dvp : wi1 (basePtr + s1OffDVecPtr) = wm (basePtr + s1OffDVecPtr) :=
    (hfri1 _ (by omega) (by dsimp only [dvTmp3]; omega)).trans (hwi_eq _ (by omega))
  have h1_dvk : wi1 (wm (basePtr + s1OffDVecPtr) + (j * nI + i)) =
      E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩) :=
    (hfri1 _ (by have := hS1.dVecPtr_ge; omega)
      (by have := hS1.dVecPtr_ge; dsimp only [dvTmp3]; omega)).trans
      ((hwi_eq _ (by have := hS1.dVecPtr_ge; omega)).trans (by
        rw [← Nat.add_assoc]; exact hS1.dVec_eq ⟨j, hj_lt⟩ ⟨i, hi_lt⟩))
  obtain ⟨hl1_dvp, he1_dvp⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase
    wi1 s1OffDVecPtr (wm (basePtr + s1OffDVecPtr)) (by decide) h1_tbl h1_dvp
  obtain ⟨hl1_nI, he1_nI⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase
    wi1 s1OffNI nI (by decide) h1_tbl h1_nI
  have h1_j : wi1 dvJ = j := (hfri1 dvJ (by decide) (by decide)).trans
    ((hothi dvJ (by decide) (by decide)).trans hB_j)
  have h1_i : wi1 dvI = i := (hfri1 dvI (by decide) (by decide)).trans hii
  have h1_dep : wi1 dvS1Depth = detDepth E.T a :=
    (hfri1 dvS1Depth (by decide) (by decide)).trans
      ((hothi dvS1Depth (by decide) (by decide)).trans hB_dep)
  have hjni_lt : j * nI + i < gIs.length * nI := by
    have : (j + 1) * nI ≤ gIs.length * nI := Nat.mul_le_mul_right _ hj_lt
    rw [Nat.add_one_mul] at this; omega
  have hjni_w : j * nI < 2 ^ w :=
    (lt_of_le_of_lt (Nat.le_add_right _ i) hjni_lt).trans hA.gINI_lt
  have hjnii_w : j * nI + i < 2 ^ w := lt_trans hjni_lt hA.gINI_lt
  have hdv_adr_w : wm (basePtr + s1OffDVecPtr) + (j * nI + i) < 2 ^ w := by
    have hdv := hS1.dVecPtr_lt; dsimp only [gIs, nI] at hjni_lt ⊢; omega
  have hdvec_lt := hA.dVec_lt (gIs[j]'hj_lt) (List.getElem_mem hj_lt)
    ((iIdx N).symm ⟨i, hi_lt⟩)
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i0 _ => haLe i0
  have hDepCap : detDepth E.T a ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
      (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have hdep_dv_w :
      detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hdvec_lt.2
  have he2_mulJ : evalHExpr w R A Dc wi1
      (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) = some (j * nI) :=
    evalHExpr_mul (evalHExpr_var_eq h1_j) he1_nI hjni_w hA.nI_lt
  have he2_addJ : evalHExpr w R A Dc wi1
      (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvI)) =
      some (j * nI + i) :=
    evalHExpr_add he2_mulJ (evalHExpr_var_eq h1_i) hjnii_w
  have he2_adr : evalHExpr w R A Dc wi1
      (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
        (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvI))) =
      some (wm (basePtr + s1OffDVecPtr) + (j * nI + i)) :=
    evalHExpr_add he1_dvp he2_addJ hdv_adr_w
  have he2_dv : evalHExpr w R A Dc wi1
      (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
        (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvI)))) =
      some (E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩)) := by
    rw [evalHExpr, he2_adr]; exact congrArg some h1_dvk
  have he2_prod : evalHExpr w R A Dc wi1
      (eMul (eV dvS1Depth)
        (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
          (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvI))))) =
      some (detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩)) :=
    evalHExpr_mul (evalHExpr_var_eq h1_dep) he2_dv hdep_dv_w hdvec_lt.1
  have hl2_prod : (eMul (eV dvS1Depth)
      (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
        (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
          (eV dvI))))).LoadsGe 32 w R A Dc wi1 :=
    ⟨trivial, ⟨⟨hl1_dvp, ⟨⟨trivial, hl1_nI⟩, trivial⟩⟩, _, he2_adr,
      by have := hS1.dVecPtr_ge; omega⟩⟩
  obtain ⟨wi2, remi2, hevi2, hremi2, hvi2, hfri2⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp4)
      (e := eMul (eV dvS1Depth)
        (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
          (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))) (eV dvI)))))
      (om := omi) (rem := remi1) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩,
        ⟨⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩,
          ⟨by decide, hlt _ (by decide)⟩⟩⟩⟩
      hwi1_lt hl2_prod he2_prod
      (show hExprCost w _ + 24 ≤ remi1 by simp only [hExprCost] at hremi1 ⊢; omega)
  have hwi2_lt := (evalMemStmt_props w R A u Dc (by omega) remi1 _ wi1 omi wi2 omi remi2
    hevi2 hwi1_lt).2
  have hi2_t3 : wi2 dvTmp3 = a ((iIdx N).symm ⟨i, hi_lt⟩) :=
    (hfri2 dvTmp3 (by decide) (by decide)).trans hvi1
  have hi2_t2 : wi2 dvTmp2 = if allOK i then 1 else 0 :=
    (hfri2 dvTmp2 (by decide) (by decide)).trans
      ((hfri1 dvTmp2 (by decide) (by decide)).trans ht2i)
  have he3_ult : evalHExpr w R A Dc wi2 (eUlt (eV dvTmp4) (eV dvTmp3)) =
      some (if detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩) <
          a ((iIdx N).symm ⟨i, hi_lt⟩) then 1 else 0) := by
    rw [evalHExpr_ult (evalHExpr_var _) (evalHExpr_var _), hvi2, hi2_t3]
  obtain ⟨wi3a, remi3a, hevi3a, hremi3a, hwi3a_lt, hfri3a⟩ :=
    hRun_hIfZero (by omega) (e := eUlt (eV dvTmp4) (eV dvTmp3))
      (sThen := .nop) (sElse := hAssign dvTmp2 (eC 0))
      (om := omi) (rem := remi2) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
      hwi2_lt ⟨trivial, trivial⟩ he3_ult
      (show hExprCost w (eUlt (eV dvTmp4) (eV dvTmp3)) + 24 ≤ remi2 by
        simp only [hExprCost] at hremi1 hremi2 ⊢; omega)
  have hall_next : allOK (i + 1) ↔
      allOK i ∧ a ((iIdx N).symm ⟨i, hi_lt⟩) ≤
        detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩) := by
    constructor
    · intro h
      obtain ⟨_, hle⟩ := h i (by omega)
      exact ⟨fun r hr => h r (by omega), hle⟩
    · rintro ⟨hpre, hle⟩ r hr
      by_cases hri : r < i
      · exact hpre r hri
      · have req : r = i := by omega
        subst req; exact ⟨hi_lt, hle⟩
  obtain ⟨wi3, remi3, hevi3, hremi3, hvi3_t2, hfri3⟩ :
      ∃ wi3 remi3,
        evalMemStmt w R A u Dc
          (hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop (hAssign dvTmp2 (eC 0)))
          wi2 omi remi2 = some (wi3, omi, remi3) ∧
        remi2 - 160 ≤ remi3 ∧
        wi3 dvTmp2 = (if allOK (i + 1) then 1 else 0) ∧
        (∀ x, 32 ≤ x → x ≠ dvTmp2 → wi3 x = wi2 x) := by
    by_cases hlt_dv :
        detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨i, hi_lt⟩) <
        a ((iIdx N).symm ⟨i, hi_lt⟩)
    · rw [if_pos hlt_dv, if_neg (by decide)] at hevi3a
      obtain ⟨wi3, remi3, hevi3', hremi3', hv3', hfr3'⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eC 0)
          (om := omi) (rem := remi3a) (by decide) trivial hwi3a_lt trivial
          (show evalHExpr w R A Dc wi3a (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
          (show hExprCost w (eC 0) + 24 ≤ remi3a by
            simp only [hExprCost] at hremi1 hremi2 hremi3a ⊢; omega)
      have hnot_all : ¬ allOK (i + 1) := fun h =>
        absurd (hall_next.mp h).2 (not_le.mpr hlt_dv)
      refine ⟨wi3, remi3, hevi3a.trans hevi3',
        by simp only [hExprCost] at hremi3a hremi3' ⊢; omega,
        by rw [hv3', if_neg hnot_all], fun x hx hne => (hfr3' x hx hne).trans (hfri3a x hx)⟩
    · rw [if_neg hlt_dv, if_pos rfl] at hevi3a
      have hnop : evalMemStmt w R A u Dc .nop wi3a omi remi3a =
          some (wi3a, omi, remi3a) := by
        simp [evalMemStmt]
      have hle_dv := not_lt.mp hlt_dv
      refine ⟨wi3a, remi3a, hevi3a.trans hnop,
        by simp only [hExprCost] at hremi3a ⊢; omega, ?_, fun x hx _ => hfri3a x hx⟩
      rw [hfri3a dvTmp2 (by decide), hi2_t2]
      by_cases hpre : allOK i
      · rw [if_pos hpre, if_pos (hall_next.mpr ⟨hpre, hle_dv⟩)]
      · rw [if_neg hpre, if_neg (fun h => hpre (hall_next.mp h).1)]
  have hevI23 := hMemStmt_seq_eq (by omega) hwi1_lt hevi2 hevi3
  have hevIAll := hMemStmt_seq_eq (by omega) hwi hevi1 hevI23
  have hkeepI3 : ∀ x, 32 ≤ x → x ∉ [dvTmp2, dvTmp3, dvTmp4] → wi3 x = wi x :=
    fun x hx hnot => (hfri3 x hx (fun h => hnot (by simp [h]))).trans
      ((hfri2 x hx (fun h => hnot (by simp [h]))).trans
        (hfri1 x hx (fun h => hnot (by simp [h]))))
  simp only [hExprCost] at hremi1 hremi2 hremi3
  refine ⟨wi3, omi, remi3, hevIAll, by omega, hkeepI3 dvI (by decide) (by decide),
    hkeepI3 dvIBnd (by decide) (by decide), ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
  · rw [Function.update_of_ne (by decide)]
    exact (hkeepI3 dvIBnd (by decide) (by decide)).trans hbi
  · rw [Function.update_self, hii]; omega
  · rw [Function.update_of_ne (by decide), hvi3_t2, show nI - (ni - 1) = i + 1 by omega]
  · rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
    exact (hkeepI3 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> exact hnot (by simp [h])).trans (hothi x hx hnot)

lemma evalMemStmt_hS1FindDetGI {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr aPtr maxA : ℕ} (hBase200 : 200 ≤ basePtr) (ha200 : 200 ≤ aPtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (haW : aPtr + Fintype.card N.I < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hAP : wm dvS1APtr = aPtr) (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA)
    (ha : ∀ i : Fin (Fintype.card N.I), wm (aPtr + i.val) = a ((iIdx N).symm i))
    (hDep : wm dvS1Depth = detDepth E.T a)
    {rem : ℕ}
    (hrem : s1FindGICost (Fintype.card N.I) (gIList N E.T.KI).length w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1FindDetGI wm om rem = some (wm', om, rem') ∧
      rem - s1FindGICost (Fintype.card N.I) (gIList N E.T.KI).length w ≤ rem' ∧
      (a = 0 → wm' dvS1GI = 0) ∧
      (a ≠ 0 → ∃ j : Fin (gIList N E.T.KI).length,
        wm' dvS1GI = j.val ∧ (gIList N E.T.KI)[j.val] = detGI E.T a) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvJ, dvJBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1GI] →
        wm' x = wm x) := by
  let nI := Fintype.card N.I
  let gIs := gIList N E.T.KI
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hnI_w : nI < 2 ^ w := by dsimp only [nI]; rw [← hS1.hdr_nI]; exact hwm _
  have hgICnt_w : gIs.length < 2 ^ w := by dsimp only [gIs]; rw [← hS1.hdr_gICnt]; exact hwm _
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eC 0) (om := om) (rem := rem)
      (by decide) trivial hwm trivial
      (show evalHExpr w R A Dc wm (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
      (show hExprCost w (eC 0) + 24 ≤ rem by simp only [hExprCost, s1FindGICost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have : ∀ k, Decidable (s1AnyNZ N a k) := fun _ => Classical.propDecidable _
  let kept1 : List ℕ := [dvI, dvIBnd, dvTmp1]
  let Inv1 : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ nI ∧ wm' dvIBnd = nI ∧ wm' dvI = nI - n ∧
    (wm' dvTmp1 = if s1AnyNZ N a (nI - n) then 1 else 0) ∧
    (∀ x, 32 ≤ x → x ∉ kept1 → wm' x = wm1 x)
  have hInv1_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → Inv1 n w1 → Inv1 n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, ht1, hoth⟩
    refine ⟨hn, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [← heq dvIBnd (by decide)]; exact hb
    · rw [← heq dvI (by decide)]; exact hi
    · rw [← heq dvTmp1 (by decide)]; exact ht1
    · rw [← heq x hx]; exact hoth x hx hnot
  have hInv1_init : ∀ wm2, (∀ x, 32 ≤ x → wm2 x =
      Function.update (Function.update wm1 dvI 0) dvIBnd nI x) → Inv1 (nI - 0) wm2 := by
    intro wm2 h2
    refine ⟨le_rfl, ?_, ?_, ?_, fun x hx hnot => ?_⟩
    · rw [h2 dvIBnd (by decide), Function.update_self]
    · rw [h2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · rw [h2 dvTmp1 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hv1]
      simp only [Nat.sub_zero, Nat.sub_self, s1AnyNZ, Nat.not_lt_zero, false_and,
        exists_false, ↓reduceIte]
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [kept1, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [kept1, h])
      rw [h2 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInv1_lo : ∀ n wm', Inv1 n wm' → wm' dvIBnd = nI ∧ wm' dvI = nI - n ∧
      (0 < n → wm' dvI < nI) := fun n wm' ⟨hn, hb, hi, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hStep1 : ∀ n wm' om' rem', 0 < n → Inv1 n wm' → (∀ x, wm' x < 2 ^ w) →
      186 ≤ rem' →
      ∃ wmA omA remA,
        evalMemStmt w R A u Dc
          (hIfZero (eLoad (eAdd (eV dvS1APtr) (eV dvI))) .nop (hAssign dvTmp1 (eC 1)))
          wm' om' rem' = some (wmA, omA, remA) ∧
        rem' - 186 ≤ remA ∧ wmA dvI = wm' dvI ∧ wmA dvIBnd = wm' dvIBnd ∧
        Inv1 (n - 1) (Function.update wmA dvI (wm' dvI + 1)) := by
    intro n wm' om' rem' hn ⟨hn_le, hb', hi', ht1', hoth'⟩ hwm' hrem'
    let k := nI - n
    have hk_lt : k < nI := by omega
    have hk_succ : nI - (n - 1) = k + 1 := by omega
    have h_ap : wm' dvS1APtr = aPtr := (hoth' dvS1APtr (by decide) (by decide)).trans
      ((hfr1 dvS1APtr (by decide) (by decide)).trans hAP)
    have h_ak : wm' (aPtr + k) = a ((iIdx N).symm ⟨k, hk_lt⟩) :=
      (hoth' _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans
        ((hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans (ha ⟨k, hk_lt⟩))
    have hak_w : aPtr + k < 2 ^ w := by omega
    have he_add : evalHExpr w R A Dc wm' (eAdd (eV dvS1APtr) (eV dvI)) = some (aPtr + k) :=
      evalHExpr_add (evalHExpr_var_eq h_ap) (evalHExpr_var_eq hi') hak_w
    obtain ⟨wmA, remA, hevA, hremA, hwmA_lt, hfrA⟩ :=
      hRun_hIfZero (by omega) (e := eLoad (eAdd (eV dvS1APtr) (eV dvI)))
        (sThen := .nop) (sElse := hAssign dvTmp1 (eC 1))
        (val := a ((iIdx N).symm ⟨k, hk_lt⟩)) (om := om') (rem := rem') (by decide)
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwm'
        ⟨⟨trivial, trivial⟩, aPtr + k, he_add, by omega⟩
        (by rw [evalHExpr, he_add]; exact congrArg some h_ak)
        (show hExprCost w (eLoad (eAdd (eV dvS1APtr) (eV dvI))) + 24 ≤ rem' by
          simp [hExprCost]; omega)
    have hany_next : s1AnyNZ N a (k + 1) ↔ s1AnyNZ N a k ∨ a ((iIdx N).symm ⟨k, hk_lt⟩) ≠ 0 := by
      simp only [s1AnyNZ]
      constructor
      · rintro ⟨r, hr, hrl, hnz⟩
        by_cases hrk : r < k
        · exact Or.inl ⟨r, hrk, hrl, hnz⟩
        · have r_eq : r = k := by omega
          subst r_eq; exact Or.inr hnz
      · rintro (⟨r, hr, hrl, hnz⟩ | hnz)
        · exact ⟨r, by omega, hrl, hnz⟩
        · exact ⟨k, by omega, hk_lt, hnz⟩
    by_cases hak0 : a ((iIdx N).symm ⟨k, hk_lt⟩) = 0
    · rw [if_pos hak0] at hevA
      have hnop : evalMemStmt w R A u Dc .nop wmA om' remA = some (wmA, om', remA) := by
        simp [evalMemStmt]
      refine ⟨wmA, om', remA, hevA.trans hnop,
        by simp only [hExprCost] at hrem' hremA ⊢; omega,
        hfrA dvI (by decide), hfrA dvIBnd (by decide),
        ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
      · rw [Function.update_of_ne (by decide), hfrA dvIBnd (by decide)]; exact hb'
      · rw [Function.update_self, hi']; omega
      · rw [Function.update_of_ne (by decide), hfrA dvTmp1 (by decide), ht1', hk_succ]
        change (if s1AnyNZ N a k then 1 else 0) = if s1AnyNZ N a (k + 1) then 1 else 0
        simp only [hany_next, hak0, ne_eq, not_true_eq_false, or_false]
      · rw [Function.update_of_ne (fun h => hnot (by simp [kept1, h])), hfrA x hx]
        exact hoth' x hx hnot
    · rw [if_neg hak0] at hevA
      obtain ⟨wmB, remB, hevB, hremB, hvB, hfrB⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp1) (e := eC 1) (om := om') (rem := remA)
          (by decide) trivial hwmA_lt trivial
          (show evalHExpr w R A Dc wmA (eC 1) = some 1 by
            simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w])
          (show hExprCost w (eC 1) + 24 ≤ remA by
            simp only [hExprCost] at hrem' hremA ⊢; omega)
      refine ⟨wmB, om', remB, hevA.trans hevB,
        by simp only [hExprCost] at hrem' hremA hremB ⊢; omega,
        (hfrB dvI (by decide) (by decide)).trans (hfrA dvI (by decide)),
        (hfrB dvIBnd (by decide) (by decide)).trans (hfrA dvIBnd (by decide)),
        ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
      · rw [Function.update_of_ne (by decide), hfrB dvIBnd (by decide) (by decide),
          hfrA dvIBnd (by decide)]; exact hb'
      · rw [Function.update_self, hi']
        omega
      · rw [Function.update_of_ne (by decide), hvB, show nI - (n - 1) = k + 1 by omega,
          if_pos (hany_next.mpr (Or.inr hak0))]
      · rw [Function.update_of_ne (fun h => hnot (by simp [kept1, h]))]
        exact (hfrB x hx (fun h => hnot (by simp [kept1, h]))).trans
          ((hfrA x hx).trans (hoth' x hx hnot))
  have hlo1_ev : evalHExpr w R A Dc wm1 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhi1_ev : ∀ wm2, (∀ x, 32 ≤ x → x ≠ dvI → wm2 x = wm1 x) →
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))).LoadsGe 32 w R A Dc wm2 ∧
      evalHExpr w R A Dc wm2 (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) = some nI := by
    intro wm2 h2
    exact hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm2 s1OffNI nI (by decide)
      ((h2 dvTblPtr (by decide) (by decide)).trans ((hfr1 dvTblPtr (by decide) (by decide)).trans
        hTbl))
      ((h2 _ (by omega) (by dsimp only [dvI]; omega)).trans
        ((hfr1 _ (by omega) (by dsimp only [dvTmp1]; omega)).trans hS1.hdr_nI))
  obtain ⟨wm2, om2, rem2, hev2, hrem2, hIF2⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by decide, hlt _ (by decide)⟩
      ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0)
      (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) _ 186 (by decide) (by decide) trivial
      ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩ wm1 om rem1 0 nI hwm1_lt
      trivial hlo1_ev hhi1_ev (Nat.zero_le _) hnI_w Inv1 hInv1_fr hInv1_init hInv1_lo hStep1
      (by simp only [hExprCost, s1FindGICost, nI, Nat.sub_zero] at hrem hrem1 ⊢
          have : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
  have hom2 : om2 = om :=
    evalMemStmt_hForRange_om_eq (by omega) (by
      exact hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _)) hev2
  rw [hom2] at hev2
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  rcases hIF2 with ⟨_, _, _, ht1_2, hoth2⟩
  rw [Nat.sub_zero] at ht1_2
  have hkeep2 : ∀ x, 32 ≤ x → x ∉ kept1 → wm2 x = wm x := fun x hx hnot =>
    (hoth2 x hx hnot).trans (hfr1 x hx (fun h => hnot (by simp [kept1, h])))
  have hany_iff : s1AnyNZ N a nI ↔ a ≠ 0 := by
    simp only [s1AnyNZ]
    constructor
    · rintro ⟨r, hr, hrl, hnz⟩ heq
      subst heq; exact hnz rfl
    · intro hne
      have hex : ∃ i, a i ≠ 0 := by
        by_contra hall
        apply hne; funext i; exact not_not.mp fun hi => hall ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      exact ⟨(iIdx N i).val, (iIdx N i).isLt, (iIdx N i).isLt, by simpa using hi⟩
  let sJBody := mSeqList
    [ hAssign dvTmp2 (eC 1),
      hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))
        (mSeqList
          [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
            hAssign dvTmp4 (eMul (eV dvS1Depth)
              (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
                (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
                  (eV dvI))))),
            hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop (hAssign dvTmp2 (eC 0)) ]),
      hIfZero (eXor (eV dvTmp2) (eC 1)) (hAssign dvS1GI (eV dvJ)) .nop ]
  obtain ⟨wm3a, rem3a, hev3a, hrem3a, hwm3a_lt, hfr3a⟩ :=
    hRun_hIfZero (by omega) (e := eV dvTmp1)
      (sThen := hAssign dvS1GI (eC 0))
      (sElse := mSeqList
        [ hAssign dvS1GI (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))),
          hForRange dvJ dvJBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt)))
            (hIfZero (eXor (eV dvS1GI) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
              sJBody .nop) ])
      (val := if s1AnyNZ N a nI then 1 else 0)
      (om := om) (rem := rem2) (by decide) ⟨by decide, hlt _ (by decide)⟩ hwm2_lt trivial
      (evalHExpr_var_eq ht1_2)
      (by simp only [hExprCost, s1FindGICost, nI, Nat.sub_zero] at hrem hrem1 hrem2 ⊢
          have : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
  by_cases ha0 : a = 0
  · have hno : ¬ s1AnyNZ N a nI := fun h => absurd (hany_iff.mp h) (not_not.mpr ha0)
    rw [if_neg hno, if_pos rfl] at hev3a
    obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvS1GI) (e := eC 0) (om := om) (rem := rem3a)
        (by decide) trivial hwm3a_lt trivial
        (show evalHExpr w R A Dc wm3a (eC 0) = some 0 by simp [evalHExpr, ramWordMask])
        (show hExprCost w (eC 0) + 24 ≤ rem3a by
          simp only [hExprCost, s1FindGICost, nI, Nat.sub_zero] at hrem hrem1 hrem2 hrem3a ⊢
          have : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
    have hevAll := evalMemStmt_mSeqList_append (by omega) [hAssign dvTmp1 (eC 0), _] [_]
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) wm om wm2 om wm3 om rem rem2 rem3 hwm
      (hMemStmt_seq_eq (by omega) hwm hev1 hev2) (hev3a.trans hev3)
    simp only [hExprCost, s1FindGICost, nI, Nat.sub_zero] at hrem hrem1 hrem2 hrem3a hrem3 ⊢
    have hni_mul : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
      Nat.mul_le_mul_left _ (by omega)
    refine ⟨wm3, rem3, hevAll, by omega, fun _ => hv3, fun hne => absurd ha0 hne,
      fun x hx hnot => ?_⟩
    exact (hfr3 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr3a x hx).trans (hkeep2 x hx fun h => by
        simp only [kept1, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> exact hnot (by simp [h])))
  · have hyes : s1AnyNZ N a nI := hany_iff.mpr ha0
    rw [if_pos hyes, if_neg (by decide)] at hev3a
    have hkept3a : ∀ x, 32 ≤ x → x ∉ kept1 → wm3a x = wm x := fun x hx hnot =>
      (hfr3a x hx).trans (hkeep2 x hx hnot)
    obtain ⟨hl_gi, he_gi⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm3a
      s1OffGICnt gIs.length (by decide) ((hkept3a dvTblPtr (by decide) (by decide)).trans hTbl)
      ((hkept3a _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_gICnt)
    obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
      evalMemStmt_hAssign (by omega) (dst := dvS1GI)
        (e := eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))) (om := om) (rem := rem3a) (by decide)
        ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩ hwm3a_lt hl_gi he_gi
        (show hExprCost w (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))) + 24 ≤ rem3a by
          simp only [hExprCost, s1FindGICost, nI, Nat.sub_zero] at hrem hrem1 hrem2 hrem3a ⊢
          have : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
    have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem3a _ wm3a om wm3 om rem3 hev3
      hwm3a_lt).2
    have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvS1GI] → wm3 x = wm x :=
      fun x hx hnot => (hfr3 x hx (fun h => hnot (by simp [h]))).trans
        (hkept3a x hx fun h => by
          simp only [kept1, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> exact hnot (by simp [h]))
    let p : (N.I → Fin E.T.KI) → Bool := fun gI =>
      decide (∀ i : N.I, a i ≤ detDepth E.T a * E.T.d_vec gI i)
    have hex_gI : ∃ gI ∈ gIs, p gI = true :=
      ⟨detGI E.T a, by simp [gIs, gIList],
        decide_eq_true (detGI_spec E.T a)⟩
    obtain ⟨j0, hfind0, hp0, hmin0⟩ := list_find?_eq_getElem_of_exists p gIs hex_gI
    have hdetGI_eq : gIs[j0.val]'j0.isLt = detGI E.T a := by
      have hdg : detGI E.T a = (gIs.find? p).getD (fun _ => ⟨0, E.T.hKI⟩) := by
        unfold detGI; rw [if_neg ha0]
      rw [hdg, hfind0]; rfl
    let keptJ : List ℕ := [dvI, dvIBnd, dvJ, dvJBnd, dvTmp2, dvTmp3, dvTmp4, dvS1GI]
    let InvJ : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
      n ≤ gIs.length ∧ wm' dvJBnd = gIs.length ∧ wm' dvJ = gIs.length - n ∧
      (wm' dvS1GI = if gIs.length - n ≤ j0.val then gIs.length else j0.val) ∧
      (∀ x, 32 ≤ x → x ∉ keptJ → wm' x = wm3 x)
    have hInvJ_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvJ n w1 → InvJ n w2 := by
      intro n w1 w2 heq ⟨hn, hb, hj, hg, hoth⟩
      refine ⟨hn, ?_, ?_, ?_, fun x hx hnot => ?_⟩
      · rw [← heq dvJBnd (by decide)]; exact hb
      · rw [← heq dvJ (by decide)]; exact hj
      · rw [← heq dvS1GI (by decide)]; exact hg
      · rw [← heq x hx]; exact hoth x hx hnot
    have hInvJ_init : ∀ wm4, (∀ x, 32 ≤ x → wm4 x =
        Function.update (Function.update wm3 dvJ 0) dvJBnd gIs.length x) →
        InvJ (gIs.length - 0) wm4 := by
      intro wm4 h4
      refine ⟨le_rfl, ?_, ?_, ?_, fun x hx hnot => ?_⟩
      · rw [h4 dvJBnd (by decide), Function.update_self]
      · rw [h4 dvJ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
      · rw [h4 dvS1GI (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hv3]
        simp
      · have hnb : x ≠ dvJBnd := fun h => hnot (by simp [keptJ, h])
        have hnj : x ≠ dvJ := fun h => hnot (by simp [keptJ, h])
        rw [h4 x hx, Function.update_of_ne hnb, Function.update_of_ne hnj]
    have hInvJ_lo : ∀ n wm', InvJ n wm' → wm' dvJBnd = gIs.length ∧ wm' dvJ = gIs.length - n ∧
        (0 < n → wm' dvJ < gIs.length) := fun n wm' ⟨hn, hb, hj, _, _⟩ =>
      ⟨hb, hj, fun h0 => by omega⟩
    let jStepCost := 670 + nI * (132 * w + 1110)
    have hStepJ : ∀ n wm' om' rem', 0 < n → InvJ n wm' → (∀ x, wm' x < 2 ^ w) →
        jStepCost ≤ rem' →
        ∃ wmA omA remA,
          evalMemStmt w R A u Dc
            (hIfZero (eXor (eV dvS1GI) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
              (mSeqList
                [ hAssign dvTmp2 (eC 1),
                  hForRange dvI dvIBnd (eC 0) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI)))
                    (mSeqList
                      [ hAssign dvTmp3 (eLoad (eAdd (eV dvS1APtr) (eV dvI))),
                        hAssign dvTmp4 (eMul (eV dvS1Depth)
                          (eLoad (eAdd (eLoad (eAdd (eV dvTblPtr) (eC s1OffDVecPtr)))
                            (eAdd (eMul (eV dvJ) (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))))
                              (eV dvI))))),
                        hIfZero (eUlt (eV dvTmp4) (eV dvTmp3)) .nop (hAssign dvTmp2 (eC 0)) ]),
                  hIfZero (eXor (eV dvTmp2) (eC 1)) (hAssign dvS1GI (eV dvJ)) .nop ])
              .nop) wm' om' rem' = some (wmA, omA, remA) ∧
          rem' - jStepCost ≤ remA ∧ wmA dvJ = wm' dvJ ∧ wmA dvJBnd = wm' dvJBnd ∧
          InvJ (n - 1) (Function.update wmA dvJ (wm' dvJ + 1)) := by
      intro n wm' om' rem' hn ⟨hn_le, hb', hj', hg', hoth'⟩ hwm' hrem'
      let j := gIs.length - n
      have hj_lt : j < gIs.length := by omega
      have hm_eq : ∀ x, 200 ≤ x → wm' x = wm x := fun x hx =>
        (hoth' x (by omega) (not_mem_of_200 (by decide) hx)).trans
          (hkeep3 x (by omega) (not_mem_of_200 (by decide) hx))
      have h_tbl' := (hoth' dvTblPtr (by decide) (by decide)).trans
        ((hkeep3 dvTblPtr (by decide) (by decide)).trans hTbl)
      obtain ⟨hl_gic, he_gic⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm'
        s1OffGICnt gIs.length (by decide) h_tbl' (hm_eq _ (by omega) |>.trans hS1.hdr_gICnt)
      obtain ⟨wmA, remA, hevA, hremA, hwmA_lt, hfrA⟩ :=
        hRun_hIfZero (by omega)
          (e := eXor (eV dvS1GI) (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))))
          (sThen := sJBody) (sElse := .nop)
          (om := om') (rem := rem') (by decide)
          ⟨⟨by decide, hlt _ (by decide)⟩, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩
          hwm' ⟨trivial, hl_gic⟩ (evalHExpr_xor (evalHExpr_var _) he_gic)
          (show hExprCost w (eXor (eV dvS1GI)
              (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt)))) + 24 ≤ rem' by
            simp only [hExprCost, jStepCost] at hrem' ⊢; omega)
      by_cases hj_le_j0 : j ≤ j0.val
      · have hgi_eq : wm' dvS1GI = gIs.length := by rw [hg', if_pos hj_le_j0]
        rw [hgi_eq, Nat.xor_self, if_pos rfl] at hevA
        obtain ⟨wmB, remB, hevB, hremB, hvB, hfrB⟩ :=
          evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eC 1) (om := om') (rem := remA)
            (by decide) trivial hwmA_lt trivial
            (show evalHExpr w R A Dc wmA (eC 1) = some 1 by
              simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w])
            (show hExprCost w (eC 1) + 24 ≤ remA by
              simp only [hExprCost, jStepCost] at hrem' hremA ⊢; omega)
        have hwmB_lt := (evalMemStmt_props w R A u Dc (by omega) remA _ wmA om' wmB om' remB
          hevB hwmA_lt).2
        let allOK : ℕ → Prop := fun k => ∀ r < k, ∃ hr : r < nI,
          a ((iIdx N).symm ⟨r, hr⟩) ≤
            detDepth E.T a * E.T.d_vec (gIs[j]'hj_lt) ((iIdx N).symm ⟨r, hr⟩)
        let keptI : List ℕ := [dvI, dvIBnd, dvTmp2, dvTmp3, dvTmp4]
        let InvI : ℕ → (ℕ → ℕ) → Prop := fun ni wi =>
          ni ≤ nI ∧ wi dvIBnd = nI ∧ wi dvI = nI - ni ∧
          (wi dvTmp2 = if allOK (nI - ni) then 1 else 0) ∧
          (∀ x, 32 ≤ x → x ∉ keptI → wi x = wmB x)
        have hInvI_fr : ∀ ni w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvI ni w1 → InvI ni w2 := by
          intro ni w1 w2 heq ⟨hni, hbi, hii, ht2i, hothi⟩
          refine ⟨hni, ?_, ?_, ?_, fun x hx hnot => ?_⟩
          · rw [← heq dvIBnd (by decide)]; exact hbi
          · rw [← heq dvI (by decide)]; exact hii
          · rw [← heq dvTmp2 (by decide)]; exact ht2i
          · rw [← heq x hx]; exact hothi x hx hnot
        have hInvI_init : ∀ wmC, (∀ x, 32 ≤ x → wmC x =
            Function.update (Function.update wmB dvI 0) dvIBnd nI x) → InvI (nI - 0) wmC := by
          intro wmC hC
          refine ⟨le_rfl, ?_, ?_, ?_, fun x hx hnot => ?_⟩
          · rw [hC dvIBnd (by decide), Function.update_self]
          · rw [hC dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
          · rw [hC dvTmp2 (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hvB]
            simp [allOK]
          · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptI, h])
            have hni : x ≠ dvI := fun h => hnot (by simp [keptI, h])
            rw [hC x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
        have hInvI_lo : ∀ ni wi, InvI ni wi → wi dvIBnd = nI ∧ wi dvI = nI - ni ∧
            (0 < ni → wi dvI < nI) := fun ni wi ⟨hni, hbi, hii, _, _⟩ =>
          ⟨hbi, hii, fun h0 => by omega⟩
        have hkeepB : ∀ x, 32 ≤ x → x ≠ dvTmp2 → wmB x = wm' x := fun x hx hne =>
          (hfrB x hx hne).trans (hfrA x hx)
        have hStepI := hS1FindDetGI_stepI (R := R) (A := A) (u := u) (Dc := Dc)
          S E hw h200 hBase200 ha200 hBase haW hA hS1 a haLe ha hj_lt
          (fun x hx => (hkeepB x (by omega) (by dsimp only [dvTmp2]; omega)).trans (hm_eq x hx))
          ((hkeepB dvTblPtr (by decide) (by decide)).trans h_tbl')
          ((hkeepB dvS1APtr (by decide) (by decide)).trans
            ((hoth' dvS1APtr (by decide) (by decide)).trans
              ((hkeep3 dvS1APtr (by decide) (by decide)).trans hAP)))
          ((hkeepB dvJ (by decide) (by decide)).trans hj')
          ((hkeepB dvS1Depth (by decide) (by decide)).trans
            ((hoth' dvS1Depth (by decide) (by decide)).trans
              ((hkeep3 dvS1Depth (by decide) (by decide)).trans hDep)))
        have hloI_ev : evalHExpr w R A Dc wmB (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
        have hhiI_ev : ∀ wi, (∀ x, 32 ≤ x → x ≠ dvI → wi x = wmB x) →
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))).LoadsGe 32 w R A Dc wi ∧
            evalHExpr w R A Dc wi (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) = some nI := by
          intro wi hi
          exact hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wi s1OffNI nI
            (by decide) ((hi dvTblPtr (by decide) (by decide)).trans
              ((hkeepB dvTblPtr (by decide) (by decide)).trans h_tbl'))
            ((hi _ (by omega) (by dsimp only [dvI]; omega)).trans
              ((hkeepB _ (by omega) (by dsimp only [dvTmp2]; omega)).trans
                ((hm_eq _ (by omega)).trans hS1.hdr_nI)))
        obtain ⟨wmC, omC, remC, hevC, hremC, hIFC⟩ :=
          evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by decide, hlt _ (by decide)⟩
            ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0)
            (eLoad (eAdd (eV dvTblPtr) (eC s1OffNI))) _
            (132 * w + 930) (by decide) (by decide) trivial
            ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩
            wmB om' remB 0 nI hwmB_lt trivial hloI_ev hhiI_ev (Nat.zero_le _) hnI_w InvI
            hInvI_fr hInvI_init hInvI_lo hStepI
            (by simp only [hExprCost, jStepCost, Nat.sub_zero] at hrem' hremA hremB ⊢
                have : nI * (132 * w + 930 + 174) ≤ nI * (132 * w + 1110) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega)
        have homC : omC = om' :=
          evalMemStmt_hForRange_om_eq (by omega) (by
            simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
            exact ⟨hAssign_noStoreOut _ _, hAssign_noStoreOut _ _,
              hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _)⟩) hevC
        rw [homC] at hevC
        have hwmC_lt := (evalMemStmt_props w R A u Dc (by omega) remB _ wmB om' wmC om' remC
          hevC hwmB_lt).2
        rcases hIFC with ⟨_, _, _, ht2C, hothC⟩
        rw [Nat.sub_zero] at ht2C
        have hall_iff : allOK nI ↔ p (gIs[j]'hj_lt) = true := by
          simp only [allOK, p, decide_eq_true_eq]
          constructor
          · intro h i
            obtain ⟨_, hle⟩ := h (iIdx N i).val (iIdx N i).isLt
            simpa using hle
          · intro h r hr
            exact ⟨hr, h ((iIdx N).symm ⟨r, hr⟩)⟩
        have he_xor2 : evalHExpr w R A Dc wmC (eXor (eV dvTmp2) (eC 1)) =
            some ((if allOK nI then 1 else 0) ^^^ 1) := by
          have hc1 : evalHExpr w R A Dc wmC (eC 1) = some 1 := by
            simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]
          rw [evalHExpr_xor (evalHExpr_var _) hc1, ht2C]
        have hnI_j : nI * (132 * w + 930 + 174) ≤ nI * (132 * w + 1110) :=
          Nat.mul_le_mul_left _ (by omega)
        obtain ⟨wmDa, remDa, hevDa, hremDa, hwmDa_lt, hfrDa⟩ :=
          hRun_hIfZero (by omega) (e := eXor (eV dvTmp2) (eC 1))
            (sThen := hAssign dvS1GI (eV dvJ)) (sElse := .nop) (om := om') (rem := remC)
            (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩ hwmC_lt
              ⟨trivial, trivial⟩ he_xor2
            (show hExprCost w (eXor (eV dvTmp2) (eC 1)) + 24 ≤ remC by
              simp only [hExprCost, jStepCost, Nat.sub_zero] at hrem' hremA hremB hremC ⊢; omega)
        have hkeepC : ∀ x, 32 ≤ x → x ∉ keptI → wmC x = wm' x := fun x hx hnot =>
          (hothC x hx hnot).trans (hkeepB x hx fun h => hnot (by simp [keptI, h]))
        obtain ⟨wmD, remD, hevD, hremD, hgiD, hkeepD⟩ :
            ∃ wmD remD,
              evalMemStmt w R A u Dc
                (hIfZero (eXor (eV dvTmp2) (eC 1)) (hAssign dvS1GI (eV dvJ)) .nop)
                wmC om' remC = some (wmD, om', remD) ∧
              remC - 156 ≤ remD ∧
              (wmD dvS1GI = if j + 1 ≤ j0.val then gIs.length else j0.val) ∧
              (∀ x, 32 ≤ x → x ≠ dvS1GI → wmD x = wmC x) := by
          by_cases hj_eq : j = j0.val
          · have hp_t : p (gIs[j]'hj_lt) = true := by simp only [hj_eq]; exact hp0
            have hxor0 : (if allOK nI then 1 else 0) ^^^ 1 = 0 := by
              rw [if_pos (hall_iff.mpr hp_t)]; decide
            rw [hxor0, if_pos rfl] at hevDa
            have hDa_j : wmDa dvJ = j :=
              (hfrDa dvJ (by decide)).trans ((hkeepC dvJ (by decide) (by decide)).trans hj')
            obtain ⟨wmD, remD, hevD', hremD', hvD, hfrD'⟩ :=
              evalMemStmt_hAssign (by omega) (dst := dvS1GI) (e := eV dvJ)
                (om := om') (rem := remDa) (by decide) ⟨by decide, hlt _ (by decide)⟩
                hwmDa_lt trivial (evalHExpr_var_eq hDa_j)
                (show hExprCost w (eV dvJ) + 24 ≤ remDa by
                  simp only [hExprCost, jStepCost, Nat.sub_zero]
                    at hrem' hremA hremB hremC hremDa ⊢; omega)
            refine ⟨wmD, remD, hevDa.trans hevD', by dsimp only [hExprCost] at *; omega,
              by rw [hvD, hj_eq, if_neg (by omega)],
              fun x hx hne => (hfrD' x hx hne).trans (hfrDa x hx)⟩
          · have hlt_j0 : j < j0.val := lt_of_le_of_ne hj_le_j0 hj_eq
            obtain ⟨_, hp_f⟩ := hmin0 j hlt_j0
            have hnot_all : ¬ allOK nI := fun h => by
              have := hall_iff.mp h; rw [this] at hp_f; cases hp_f
            have hxor1 : (if allOK nI then 1 else 0) ^^^ 1 = 1 := by
              rw [if_neg hnot_all]; decide
            rw [hxor1, if_neg (by decide)] at hevDa
            have hnop : evalMemStmt w R A u Dc .nop wmDa om' remDa =
                some (wmDa, om', remDa) := by
              simp [evalMemStmt]
            refine ⟨wmDa, remDa, hevDa.trans hnop,
              by dsimp only [hExprCost] at *; omega, ?_, fun x hx _ => hfrDa x hx⟩
            rw [hfrDa dvS1GI (by decide), hkeepC dvS1GI (by decide) (by decide), hgi_eq,
              if_pos (Nat.succ_le_of_lt hlt_j0)]
        have hevCD := hMemStmt_seq_eq (by omega) hwmB_lt hevC hevD
        have hevBCD := hMemStmt_seq_eq (by omega) hwmA_lt hevB hevCD
        have hkeepBD : ∀ x, 32 ≤ x → x ∉ keptI ++ [dvS1GI] → wmD x = wm' x := fun x hx hnot => by
          have hx_gi : x ≠ dvS1GI := fun h => hnot (by simp [h])
          have hx_kI : x ∉ keptI := fun h => hnot (by simp [h])
          exact (hkeepD x hx hx_gi).trans (hkeepC x hx hx_kI)
        simp only [hExprCost, jStepCost, Nat.sub_zero] at hrem' hremA hremB hremC hremD ⊢
        refine ⟨wmD, om', remD, hevA.trans hevBCD, by omega,
          hkeepBD dvJ (by decide) (by decide), hkeepBD dvJBnd (by decide) (by decide),
          ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hkeepBD dvJBnd (by decide) (by decide)).trans hb'
        · rw [Function.update_self, hj']; omega
        · rw [Function.update_of_ne (by decide), hgiD, show gIs.length - (n - 1) = j + 1 by omega]
        · rw [Function.update_of_ne (fun h => hnot (by simp [keptJ, h]))]
          exact (hkeepBD x hx fun h => by
            simp only [keptI, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with (h | h | h | h | h) | h <;> exact hnot (by simp [keptJ, h])).trans
            (hoth' x hx hnot)
      · have hj0_lt : j0.val < j := lt_of_not_ge hj_le_j0
        have hgi_eq : wm' dvS1GI = j0.val := by rw [hg', if_neg hj_le_j0]
        have hxor_nz : j0.val ^^^ gIs.length ≠ 0 := by
          intro h; have heq := nat_eq_of_xor_eq_zero h; have := j0.isLt; omega
        rw [hgi_eq, if_neg hxor_nz] at hevA
        have hnop : evalMemStmt w R A u Dc .nop wmA om' remA =
            some (wmA, om', remA) := by
          simp [evalMemStmt]
        refine ⟨wmA, om', remA, hevA.trans hnop,
          by simp only [hExprCost, jStepCost] at hrem' hremA ⊢; omega,
          hfrA dvJ (by decide), hfrA dvJBnd (by decide),
          ⟨by omega, ?_, ?_, ?_, fun x hx hnot => ?_⟩⟩
        · rw [Function.update_of_ne (by decide), hfrA dvJBnd (by decide)]; exact hb'
        · rw [Function.update_self, hj']; omega
        · rw [Function.update_of_ne (by decide), hfrA dvS1GI (by decide), hgi_eq,
            show gIs.length - (n - 1) = j + 1 by omega, if_neg (by omega)]
        · rw [Function.update_of_ne (fun h => hnot (by simp [keptJ, h])), hfrA x hx]
          exact hoth' x hx hnot
    have hloJ_ev : evalHExpr w R A Dc wm3 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
    have hhiJ_ev : ∀ wm4, (∀ x, 32 ≤ x → x ≠ dvJ → wm4 x = wm3 x) →
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))).LoadsGe 32 w R A Dc wm4 ∧
        evalHExpr w R A Dc wm4 (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))) = some gIs.length := by
      intro wm4 h4
      exact hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm4 s1OffGICnt
        gIs.length (by decide) ((h4 dvTblPtr (by decide) (by decide)).trans
          ((hkeep3 dvTblPtr (by decide) (by decide)).trans hTbl))
        ((h4 _ (by omega) (by dsimp only [dvJ]; omega)).trans
          ((hkeep3 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_gICnt))
    obtain ⟨wm4, om4, rem4, hev4, hrem4, hIFJ⟩ :=
      evalMemStmt_hForRange_run (by omega) dvJ dvJBnd ⟨by decide, hlt _ (by decide)⟩
        ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0)
        (eLoad (eAdd (eV dvTblPtr) (eC s1OffGICnt))) _
        jStepCost (by decide) (by decide) trivial ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩
        wm3 om rem3 0 gIs.length hwm3_lt trivial hloJ_ev hhiJ_ev (Nat.zero_le _) hgICnt_w
        InvJ hInvJ_fr hInvJ_init hInvJ_lo hStepJ
        (by simp only [hExprCost, s1FindGICost, nI, gIs, Nat.sub_zero]
              at hrem hrem1 hrem2 hrem3a hrem3 ⊢
            have : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
              Nat.mul_le_mul_left _ (by omega)
            have : (gIList N E.T.KI).length * (jStepCost + 174) ≤
                (gIList N E.T.KI).length * (850 + Fintype.card N.I * (132 * w + 1110)) :=
              Nat.mul_le_mul_left _ (by dsimp only [jStepCost, nI]; omega)
            omega)
    have hom4 : om4 = om :=
      evalMemStmt_hForRange_om_eq (by omega) (by
        exact hIfZero_noStoreOut _ (by
          simp only [mSeqList, MemStmt.NoStoreOut, Bool.and_eq_true]
          exact ⟨hAssign_noStoreOut _ _, hForRange_noStoreOut _ _ _ _ (by
            simp only [MemStmt.NoStoreOut, Bool.and_eq_true]
            exact ⟨hAssign_noStoreOut _ _, hAssign_noStoreOut _ _,
              hIfZero_noStoreOut _ rfl (hAssign_noStoreOut _ _)⟩),
            hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) rfl⟩) rfl) hev4
    rw [hom4] at hev4
    rcases hIFJ with ⟨_, _, _, hgi4, hoth4⟩
    rw [Nat.sub_zero, if_neg (not_le_of_gt j0.isLt)] at hgi4
    have hev34 := hMemStmt_seq_eq (by omega) hwm3a_lt hev3 hev4
    have hevAll := evalMemStmt_mSeqList_append (by omega) [hAssign dvTmp1 (eC 0), _] [_]
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) wm om wm2 om wm4 om rem rem2 rem4 hwm
      (hMemStmt_seq_eq (by omega) hwm hev1 hev2) (hev3a.trans hev34)
    simp only [hExprCost, s1FindGICost, nI, gIs, Nat.sub_zero]
      at hrem hrem1 hrem2 hrem3a hrem3 hrem4 ⊢
    have hni_m : Fintype.card N.I * (186 + 174) ≤ Fintype.card N.I * 400 :=
      Nat.mul_le_mul_left _ (by omega)
    have hgi_m : (gIList N E.T.KI).length * (jStepCost + 174) ≤
        (gIList N E.T.KI).length * (850 + Fintype.card N.I * (132 * w + 1110)) :=
      Nat.mul_le_mul_left _ (by dsimp only [jStepCost, nI]; omega)
    refine ⟨wm4, rem4, hevAll, by omega, fun ha => absurd ha ha0,
      fun _ => ⟨j0, hgi4, hdetGI_eq⟩, fun x hx hnot => ?_⟩
    exact (hoth4 x hx fun h => by
      simp only [keptJ, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;> exact hnot (by simp [h])).trans
      (hkeep3 x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> exact hnot (by simp [h]))

def s1CntWidthCost (w : ℕ) : ℕ :=
  1600 + 350 * w + w * (66 * w + 550)

private lemma hS1ComputeCntWidth_step {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w) {B i0 : ℕ}
    (hB_half : B < 2 ^ (w - 1)) (hB_lt_i0 : B < 2 ^ i0)
    (hle_B_of_lt : ∀ j < i0, 2 ^ j ≤ B) {wm7 : ℕ → ℕ}
    (hm7_t3 : wm7 dvTmp3 = B) (hm7_w : wm7 dvW = w)
    (n : ℕ) (wm' om' : ℕ → ℕ) (rem' : ℕ) (hn : 0 < n)
    (hInv : n ≤ w ∧ wm' dvIBnd = w ∧ wm' dvI = w - n ∧
      (w - n ≤ i0 → wm' dvS1Wc = w ∧ wm' dvTmp2 = 2 ^ (w - n)) ∧
      (i0 < w - n → wm' dvS1Wc = i0 + 1 ∧ wm' dvTmp2 = 2 ^ i0) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvS1Wc] → wm' x = wm7 x))
    (hwm' : ∀ x, wm' x < 2 ^ w) (hrem' : 66 * w + 366 ≤ rem') :
    ∃ wmA omA remA,
      evalMemStmt w R A u Dc
        (hIfZero (eXor (eV dvS1Wc) (eV dvW))
          (hIfZero (eUlt (eV dvTmp3) (eV dvTmp2))
            (hAssign dvTmp2 (eMul (eV dvTmp2) (eC 2)))
            (hAssign dvS1Wc (eAdd (eV dvI) (eC 1))))
          .nop) wm' om' rem' = some (wmA, omA, remA) ∧
      rem' - (66 * w + 366) ≤ remA ∧ wmA dvI = wm' dvI ∧ wmA dvIBnd = wm' dvIBnd ∧
      (n - 1 ≤ w ∧ Function.update wmA dvI (wm' dvI + 1) dvIBnd = w ∧
        Function.update wmA dvI (wm' dvI + 1) dvI = w - (n - 1) ∧
        (w - (n - 1) ≤ i0 → Function.update wmA dvI (wm' dvI + 1) dvS1Wc = w ∧
          Function.update wmA dvI (wm' dvI + 1) dvTmp2 = 2 ^ (w - (n - 1))) ∧
        (i0 < w - (n - 1) → Function.update wmA dvI (wm' dvI + 1) dvS1Wc = i0 + 1 ∧
          Function.update wmA dvI (wm' dvI + 1) dvTmp2 = 2 ^ i0) ∧
        (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp2, dvS1Wc] →
          Function.update wmA dvI (wm' dvI + 1) x = wm7 x)) := by
  rcases hInv with ⟨hn_le, hb', hi', hle', hgt', hoth'⟩
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h2p : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let i := w - n
  have hi_lt : i < w := by omega
  have hw' : wm' dvW = w := (hoth' dvW (by decide) (by decide)).trans hm7_w
  have ht3' : wm' dvTmp3 = B := (hoth' dvTmp3 (by decide) (by decide)).trans hm7_t3
  have he_xor : evalHExpr w R A Dc wm' (eXor (eV dvS1Wc) (eV dvW)) =
      some (wm' dvS1Wc ^^^ w) := by
    rw [evalHExpr_xor (evalHExpr_var _) (evalHExpr_var _), hw']
  obtain ⟨wmA, remA, hevA, hremA, hwmA_lt, hfrA⟩ :=
    hRun_hIfZero (by omega) (e := eXor (eV dvS1Wc) (eV dvW))
      (sThen := hIfZero (eUlt (eV dvTmp3) (eV dvTmp2))
        (hAssign dvTmp2 (eMul (eV dvTmp2) (eC 2))) (hAssign dvS1Wc (eAdd (eV dvI) (eC 1))))
      (sElse := .nop) (om := om') (rem := rem')
      (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwm'
      ⟨trivial, trivial⟩ he_xor
      (show hExprCost w (eXor (eV dvS1Wc) (eV dvW)) + 24 ≤ rem' by
        simp only [hExprCost]; omega)
  by_cases hi_le : i ≤ i0
  · obtain ⟨hwc_eq, ht2_eq⟩ := hle' hi_le
    rw [hwc_eq, Nat.xor_self, if_pos rfl] at hevA
    have hA_t3 : wmA dvTmp3 = B := (hfrA dvTmp3 (by decide)).trans ht3'
    have hA_t2 : wmA dvTmp2 = 2 ^ i := (hfrA dvTmp2 (by decide)).trans ht2_eq
    have he_ult : evalHExpr w R A Dc wmA (eUlt (eV dvTmp3) (eV dvTmp2)) =
        some (if B < 2 ^ i then 1 else 0) := by
      rw [evalHExpr_ult (evalHExpr_var _) (evalHExpr_var _), hA_t3, hA_t2]
    obtain ⟨wmB, remB, hevB, hremB, hwmB_lt, hfrB⟩ :=
      hRun_hIfZero (by omega) (e := eUlt (eV dvTmp3) (eV dvTmp2))
        (sThen := hAssign dvTmp2 (eMul (eV dvTmp2) (eC 2)))
        (sElse := hAssign dvS1Wc (eAdd (eV dvI) (eC 1))) (om := om') (rem := remA)
        (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
        hwmA_lt ⟨trivial, trivial⟩ he_ult
        (show hExprCost w (eUlt (eV dvTmp3) (eV dvTmp2)) + 24 ≤ remA by
          simp only [hExprCost] at hremA ⊢; omega)
    by_cases hi_lt_i0 : i < i0
    · have hle_B : 2 ^ i ≤ B := hle_B_of_lt i hi_lt_i0
      rw [if_neg (not_lt.mpr hle_B), if_pos rfl] at hevB
      have hB_t2 : wmB dvTmp2 = 2 ^ i := (hfrB dvTmp2 (by decide)).trans hA_t2
      have h2w : 2 < 2 ^ (w - 1) := by
        have : 2 ^ 3 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2mul_w : 2 ^ i * 2 < 2 ^ w := by
        have : 2 ^ i * 2 ≤ 2 * B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 2 hle_B
        omega
      have he_mul2 : evalHExpr w R A Dc wmB (eMul (eV dvTmp2) (eC 2)) = some (2 ^ (i + 1)) := by
        rw [pow_succ]
        exact evalHExpr_mul (evalHExpr_var_eq hB_t2)
          (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt (lt_of_lt_of_le h2w h2w_half)])
          h2mul_w h2w
      obtain ⟨wmC, remC, hevC, hremC, hvC, hfrC⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eMul (eV dvTmp2) (eC 2))
          (om := om') (rem := remB) (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩
          hwmB_lt ⟨trivial, trivial⟩ he_mul2
          (show hExprCost w (eMul (eV dvTmp2) (eC 2)) + 24 ≤ remB by
            simp only [hExprCost] at hremA hremB ⊢; omega)
      have hkeepC : ∀ x, 32 ≤ x → x ≠ dvTmp2 → wmC x = wm' x := fun x hx hne =>
        (hfrC x hx hne).trans ((hfrB x hx).trans (hfrA x hx))
      simp only [hExprCost] at hremA hremB hremC
      refine ⟨wmC, om', remC, hevA.trans (hevB.trans hevC), by omega,
        hkeepC dvI (by decide) (by decide), hkeepC dvIBnd (by decide) (by decide),
        by omega, ?_, ?_, fun _ => ?_, fun h => by omega, fun x hx hnot => ?_⟩
      · rw [Function.update_of_ne (by decide)]
        exact (hkeepC dvIBnd (by decide) (by decide)).trans hb'
      · rw [Function.update_self, hi']; omega
      · rw [Function.update_of_ne (by decide), hkeepC dvS1Wc (by decide) (by decide), hwc_eq,
          Function.update_of_ne (by decide), hvC, show w - (n - 1) = i + 1 by omega]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
        exact (hkeepC x hx (fun h => hnot (by simp [h]))).trans (hoth' x hx hnot)
    · have hi_eq : i = i0 := le_antisymm hi_le (not_lt.mp hi_lt_i0)
      rw [show (if B < 2 ^ i then 1 else 0) = 1 from by rw [hi_eq, if_pos hB_lt_i0],
        if_neg (by decide)] at hevB
      have hB_i : wmB dvI = i := (hfrB dvI (by decide)).trans ((hfrA dvI (by decide)).trans hi')
      have hi1_w : i + 1 < 2 ^ w := by
        have : w < 2 ^ w := Nat.lt_pow_self (a := 2) (by decide); omega
      have he_i1 : evalHExpr w R A Dc wmB (eAdd (eV dvI) (eC 1)) = some (i + 1) :=
        evalHExpr_add (evalHExpr_var_eq hB_i)
          (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]) hi1_w
      obtain ⟨wmC, remC, hevC, hremC, hvC, hfrC⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvS1Wc) (e := eAdd (eV dvI) (eC 1))
          (om := om') (rem := remB) (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩
          hwmB_lt ⟨trivial, trivial⟩ he_i1
          (show hExprCost w (eAdd (eV dvI) (eC 1)) + 24 ≤ remB by
            simp only [hExprCost] at hremA hremB ⊢; omega)
      have hkeepC : ∀ x, 32 ≤ x → x ≠ dvS1Wc → wmC x = wm' x := fun x hx hne =>
        (hfrC x hx hne).trans ((hfrB x hx).trans (hfrA x hx))
      simp only [hExprCost] at hremA hremB hremC
      refine ⟨wmC, om', remC, hevA.trans (hevB.trans hevC), by omega,
        hkeepC dvI (by decide) (by decide), hkeepC dvIBnd (by decide) (by decide),
        by omega, ?_, ?_, fun h => by omega, fun _ => ?_, fun x hx hnot => ?_⟩
      · rw [Function.update_of_ne (by decide)]
        exact (hkeepC dvIBnd (by decide) (by decide)).trans hb'
      · rw [Function.update_self, hi']; omega
      · rw [Function.update_of_ne (by decide), hvC, hi_eq,
          Function.update_of_ne (by decide), hkeepC dvTmp2 (by decide) (by decide), ht2_eq]
        exact ⟨rfl, congrArg (2 ^ ·) hi_eq⟩
      · rw [Function.update_of_ne (fun h => hnot (by simp [h]))]
        exact (hkeepC x hx (fun h => hnot (by simp [h]))).trans (hoth' x hx hnot)
  · have hi_gt : i0 < i := lt_of_not_ge hi_le
    obtain ⟨hwc_eq, ht2_eq⟩ := hgt' hi_gt
    have hxor_nz : wm' dvS1Wc ^^^ w ≠ 0 := by
      rw [hwc_eq]; intro h; have := nat_eq_of_xor_eq_zero h; omega
    rw [if_neg hxor_nz] at hevA
    have hnop : evalMemStmt w R A u Dc .nop wmA om' remA = some (wmA, om', remA) := by
      simp [evalMemStmt]
    simp only [hExprCost] at hremA
    refine ⟨wmA, om', remA, hevA.trans hnop, by omega,
      hfrA dvI (by decide), hfrA dvIBnd (by decide),
      by omega, ?_, ?_, fun h => by omega, fun _ => ?_, fun x hx hnot => ?_⟩
    · rw [Function.update_of_ne (by decide), hfrA dvIBnd (by decide)]; exact hb'
    · rw [Function.update_self, hi']; omega
    · rw [Function.update_of_ne (by decide), hfrA dvS1Wc (by decide), hwc_eq,
        Function.update_of_ne (by decide), hfrA dvTmp2 (by decide), ht2_eq]
      exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne (fun h => hnot (by simp [h])), hfrA x hx]
      exact hoth' x hx hnot

private lemma hS1ComputeCntWidth_init14 {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr maxA : ℕ} (hBase200 : 200 ≤ basePtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (_hW : wm dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDep : wm dvS1Depth = detDepth E.T a)
    {rem : ℕ} (hrem : s1CntWidthCost w ≤ rem) :
    let ibE := eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))
    let pwbCE := eLoad (eAdd (eV dvTblPtr) (eC s1OffPwbC))
    ∃ wm4 rem4,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eShl (eC 1) ibE),
            hAssign dvTmp2 (eMul (eV dvS1Depth) (eV dvTmp1)),
            hAssign dvTmp3 (eMul pwbCE (eMul (eV dvTmp2) (eV dvTmp2))),
            hAssign dvTmp4 (eMul (eV dvS1Depth) (eShl (eC 1) (eMul (eC 2) ibE))) ])
          wm om rem = some (wm4, om, rem4) ∧
      rem - (330 * w + 1060) ≤ rem4 ∧
      wm4 dvTmp3 = max (2 ^ pickWP (pickConstsOf E.T E.P.W.ib))
        (2 ^ pickWL (pickConstsOf E.T E.P.W.ib) *
          ((∑ e' : Fin (Fintype.card N.E), E.T.B_numE ((eIdx N).symm e')) + 1)) *
        (detDepth E.T a * 2 ^ E.P.W.ib) ^ 2 ∧
      wm4 dvTmp4 = detDepth E.T a * 2 ^ (2 * E.P.W.ib) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wm4 x = wm x) := by
  intro ibE pwbCE
  let depth := detDepth E.T a
  let cc := pickConstsOf E.T E.P.W.ib
  let sumB := ∑ e' : Fin (Fintype.card N.E), E.T.B_numE ((eIdx N).symm e')
  let pwbC := max (2 ^ pickWP cc) (2 ^ pickWL cc * (sumB + 1))
  let B := pickWidthBound cc depth
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w_half : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : depth ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have hB_def : B = max (depth * 2 ^ (2 * E.P.W.ib)) (pwbC * (depth * 2 ^ E.P.W.ib) ^ 2) :=
    rfl
  have hB_le_cap : B ≤ pickWidthBound cc (E.C_d * (maxA + 1) * E.T.j₀) := by
    rw [hB_def]
    exact max_le (le_trans (Nat.mul_le_mul_right _ hDepCap) (le_max_left _ _))
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hDepCap) 2))
        (le_max_right _ _))
  have hB_half : B < 2 ^ (w - 1) := lt_of_le_of_lt hB_le_cap hA.pwb_lt
  have hib_lt_w : E.P.W.ib < w := by have := hA.ib2_lt; omega
  have hib2_lt_w : 2 * E.P.W.ib < w := by have := hA.ib2_lt; omega
  have hpow_ib_half : 2 ^ E.P.W.ib < 2 ^ (w - 1) :=
    Nat.pow_lt_pow_right (by decide) (by have := hA.ib2_lt; omega)
  have hpow_2ib_half : 2 ^ (2 * E.P.W.ib) < 2 ^ (w - 1) :=
    Nat.pow_lt_pow_right (by decide) hA.ib2_lt
  have hdep_ib_w : depth * 2 ^ E.P.W.ib < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hDepCap) hA.ibPow_lt
  have hdep_ib_sq_half : (depth * 2 ^ E.P.W.ib) ^ 2 < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hDepCap) 2) hA.ibSq_lt
  have hpwb_mul_w : pwbC * (depth * 2 ^ E.P.W.ib) ^ 2 < 2 ^ w := by
    have : pwbC * (depth * 2 ^ E.P.W.ib) ^ 2 ≤ B := by rw [hB_def]; exact le_max_right _ _
    omega
  have hdep_2ib_w : depth * 2 ^ (2 * E.P.W.ib) < 2 ^ w := by
    have : depth * 2 ^ (2 * E.P.W.ib) ≤ B := by rw [hB_def]; exact le_max_left _ _
    omega
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  obtain ⟨hl_ib, he_ib⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm
    s1OffIb E.P.W.ib (by decide) hTbl hS1.hdr_ib
  have he1 : evalHExpr w R A Dc wm (eShl (eC 1) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb)))) =
      some (2 ^ E.P.W.ib) := by
    have hec : evalHExpr w R A Dc wm (eC 1) = some 1 := by
      simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]
    rw [evalHExpr_shl hec he_ib hib_lt_w, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hpow_ib_half h2w_half)]
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp1)
      (e := eShl (eC 1) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb)))) (om := om) (rem := rem)
      (by decide) ⟨trivial, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩ hwm ⟨trivial, hl_ib⟩ he1
      (show hExprCost w _ + 24 ≤ rem by simp only [hExprCost, s1CntWidthCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have hm1_dep : wm1 dvS1Depth = depth := (hfr1 dvS1Depth (by decide) (by decide)).trans hDep
  have he2 : evalHExpr w R A Dc wm1 (eMul (eV dvS1Depth) (eV dvTmp1)) =
      some (depth * 2 ^ E.P.W.ib) :=
    evalHExpr_mul (evalHExpr_var_eq hm1_dep) (evalHExpr_var_eq hv1) hdep_ib_w hpow_ib_half
  obtain ⟨wm2, rem2, hev2, hrem2, hv2, hfr2⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eMul (eV dvS1Depth) (eV dvTmp1))
      (om := om) (rem := rem1) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩
      hwm1_lt ⟨trivial, trivial⟩ he2
      (show hExprCost w _ + 24 ≤ rem1 by
        simp only [hExprCost, s1CntWidthCost] at hrem hrem1 ⊢; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hkeep2 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2] → wm2 x = wm x := fun x hx hnot =>
    (hfr2 x hx (fun h => hnot (by simp [h]))).trans (hfr1 x hx (fun h => hnot (by simp [h])))
  obtain ⟨hl_pwb, he_pwb⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm2
    s1OffPwbC pwbC (by decide) ((hkeep2 dvTblPtr (by decide) (by decide)).trans hTbl)
    ((hkeep2 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_pwbC)
  have he3_sq : evalHExpr w R A Dc wm2 (eMul (eV dvTmp2) (eV dvTmp2)) =
      some ((depth * 2 ^ E.P.W.ib) ^ 2) := by
    rw [Nat.pow_two]
    exact evalHExpr_mul (evalHExpr_var_eq hv2) (evalHExpr_var_eq hv2)
      (by rw [← Nat.pow_two]; exact lt_of_lt_of_le hdep_ib_sq_half h2w_half)
      (lt_of_le_of_lt (Nat.le_mul_self _) (by simpa [Nat.pow_two] using hdep_ib_sq_half))
  have he3 : evalHExpr w R A Dc wm2
      (eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffPwbC))) (eMul (eV dvTmp2) (eV dvTmp2))) =
      some (pwbC * (depth * 2 ^ E.P.W.ib) ^ 2) :=
    evalHExpr_mul he_pwb he3_sq hpwb_mul_w hdep_ib_sq_half
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp3)
      (e := eMul (eLoad (eAdd (eV dvTblPtr) (eC s1OffPwbC))) (eMul (eV dvTmp2) (eV dvTmp2)))
      (om := om) (rem := rem2) (by decide)
      ⟨⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩,
        ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩⟩
      hwm2_lt ⟨hl_pwb, ⟨trivial, trivial⟩⟩ he3
      (show hExprCost w _ + 24 ≤ rem2 by
        simp only [hExprCost, s1CntWidthCost] at hrem hrem1 hrem2 ⊢; omega)
  have hwm3_lt := (evalMemStmt_props w R A u Dc (by omega) rem2 _ wm2 om wm3 om rem3 hev3
    hwm2_lt).2
  have hkeep3 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3] → wm3 x = wm x := fun x hx hnot =>
    (hfr3 x hx (fun h => hnot (by simp [h]))).trans
      (hkeep2 x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> exact hnot (by simp [h]))
  obtain ⟨hl3_ib, he3_ib⟩ := hLoadHdr_eval S E (u := u) (Dc := Dc) h200 hBase200 hBase wm3
    s1OffIb E.P.W.ib (by decide) ((hkeep3 dvTblPtr (by decide) (by decide)).trans hTbl)
    ((hkeep3 _ (by omega) (not_mem_of_200 (by decide) (by omega))).trans hS1.hdr_ib)
  have hib_half : E.P.W.ib < 2 ^ (w - 1) := by
    have : E.P.W.ib < 2 ^ E.P.W.ib := Nat.lt_pow_self (a := 2) (by decide)
    omega
  have he4_2ib : evalHExpr w R A Dc wm3
      (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb)))) = some (2 * E.P.W.ib) := by
    have h2w : 2 < 2 ^ w := by omega
    refine evalHExpr_mul (by simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h2w]) he3_ib ?_
      hib_half
    exact lt_trans hib2_lt_w (Nat.lt_pow_self (a := 2) (by decide))
  have he4_shl : evalHExpr w R A Dc wm3
      (eShl (eC 1) (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))))) =
      some (2 ^ (2 * E.P.W.ib)) := by
    have hc1 : evalHExpr w R A Dc wm3 (eC 1) = some 1 := by
      simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w]
    rw [evalHExpr_shl hc1 he4_2ib hib2_lt_w, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hpow_2ib_half h2w_half)]
  have hm3_dep : wm3 dvS1Depth = depth := (hkeep3 dvS1Depth (by decide) (by decide)).trans hDep
  have he4 : evalHExpr w R A Dc wm3
      (eMul (eV dvS1Depth) (eShl (eC 1) (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb)))))) =
      some (depth * 2 ^ (2 * E.P.W.ib)) :=
    evalHExpr_mul (evalHExpr_var_eq hm3_dep) he4_shl hdep_2ib_w hpow_2ib_half
  obtain ⟨wm4, rem4, hev4, hrem4, hv4, hfr4⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp4)
      (e := eMul (eV dvS1Depth)
        (eShl (eC 1) (eMul (eC 2) (eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))))))
      (om := om) (rem := rem3) (by decide)
      ⟨⟨by decide, hlt _ (by decide)⟩,
        ⟨trivial, ⟨trivial, ⟨⟨by decide, hlt _ (by decide)⟩, trivial⟩⟩⟩⟩ hwm3_lt
      ⟨trivial, ⟨trivial, ⟨trivial, hl3_ib⟩⟩⟩ he4
      (show hExprCost w _ + 24 ≤ rem3 by
        simp only [hExprCost, s1CntWidthCost] at hrem hrem1 hrem2 hrem3 ⊢; omega)
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem3 _ wm3 om wm4 om rem4 hev4
    hwm3_lt).2
  have hm4_t3 : wm4 dvTmp3 = pwbC * (depth * 2 ^ E.P.W.ib) ^ 2 :=
    (hfr4 dvTmp3 (by decide) (by decide)).trans hv3
  have hev14 := hMemStmt_seq_eq (by omega) hwm hev1
    (hMemStmt_seq_eq (by omega) hwm1_lt hev2
      (hMemStmt_seq_eq (by omega) hwm2_lt hev3 hev4))
  have hkeep4 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wm4 x = wm x :=
    fun x hx hnot => (hfr4 x hx (fun h => hnot (by simp [h]))).trans
      (hkeep3 x hx fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> exact hnot (by simp [h]))
  simp only [hExprCost, s1CntWidthCost] at hrem hrem1 hrem2 hrem3 hrem4 ⊢
  exact ⟨wm4, rem4, hev14, by omega, hm4_t3, hv4, hkeep4⟩

private lemma hS1ComputeCntWidth_init {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr maxA : ℕ} (hBase200 : 200 ≤ basePtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hW : wm dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDep : wm dvS1Depth = detDepth E.T a)
    {rem : ℕ} (hrem : s1CntWidthCost w ≤ rem) :
    let ibE := eLoad (eAdd (eV dvTblPtr) (eC s1OffIb))
    let pwbCE := eLoad (eAdd (eV dvTblPtr) (eC s1OffPwbC))
    ∃ wm7 rem7,
      evalMemStmt w R A u Dc
        (mSeqList
          [ hAssign dvTmp1 (eShl (eC 1) ibE),
            hAssign dvTmp2 (eMul (eV dvS1Depth) (eV dvTmp1)),
            hAssign dvTmp3 (eMul pwbCE (eMul (eV dvTmp2) (eV dvTmp2))),
            hAssign dvTmp4 (eMul (eV dvS1Depth) (eShl (eC 1) (eMul (eC 2) ibE))),
            hIfZero (eUlt (eV dvTmp3) (eV dvTmp4)) .nop (hAssign dvTmp3 (eV dvTmp4)),
            hAssign dvTmp2 (eC 1),
            hAssign dvS1Wc (eV dvW) ]) wm om rem = some (wm7, om, rem7) ∧
      rem - (330 * w + 1350) ≤ rem7 ∧
      wm7 dvTmp2 = 1 ∧ wm7 dvS1Wc = w ∧
      wm7 dvTmp3 = pickWidthBound (pickConstsOf E.T E.P.W.ib) (detDepth E.T a) ∧
      (∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1Wc] → wm7 x = wm x) := by
  intro ibE pwbCE
  let depth := detDepth E.T a
  let cc := pickConstsOf E.T E.P.W.ib
  let sumB := ∑ e' : Fin (Fintype.card N.E), E.T.B_numE ((eIdx N).symm e')
  let pwbC := max (2 ^ pickWP cc) (2 ^ pickWL cc * (sumB + 1))
  let B := pickWidthBound cc depth
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hB_def : B = max (depth * 2 ^ (2 * E.P.W.ib)) (pwbC * (depth * 2 ^ E.P.W.ib) ^ 2) := rfl
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  obtain ⟨wm4, rem4, hev14, hrem4, hm4_t3, hv4, hkeep4⟩ :=
    hS1ComputeCntWidth_init14 S E hw h200 hBase200 hBase hA hwm hS1 hTbl hW a haLe hDep hrem
  have hwm4_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm4 om rem4 hev14 hwm).2
  have he5_ult : evalHExpr w R A Dc wm4 (eUlt (eV dvTmp3) (eV dvTmp4)) =
      some (if pwbC * (depth * 2 ^ E.P.W.ib) ^ 2 < depth * 2 ^ (2 * E.P.W.ib) then 1 else 0) := by
    rw [evalHExpr_ult (evalHExpr_var _) (evalHExpr_var _), hm4_t3, hv4]
  obtain ⟨wm5a, rem5a, hev5a, hrem5a, hwm5a_lt, hfr5a⟩ :=
    hRun_hIfZero (by omega) (e := eUlt (eV dvTmp3) (eV dvTmp4))
      (sThen := .nop) (sElse := hAssign dvTmp3 (eV dvTmp4)) (om := om) (rem := rem4)
      (by decide) ⟨⟨by decide, hlt _ (by decide)⟩, ⟨by decide, hlt _ (by decide)⟩⟩ hwm4_lt
      ⟨trivial, trivial⟩ he5_ult (show hExprCost w (eUlt (eV dvTmp3) (eV dvTmp4)) + 24 ≤ rem4 by
        simp only [hExprCost, s1CntWidthCost] at hrem hrem4 ⊢; omega)
  obtain ⟨wm5, rem5, hev5, hrem5, hv5_t3, hfr5⟩ :
      ∃ wm5 rem5,
        evalMemStmt w R A u Dc
          (hIfZero (eUlt (eV dvTmp3) (eV dvTmp4)) .nop (hAssign dvTmp3 (eV dvTmp4)))
          wm4 om rem4 = some (wm5, om, rem5) ∧
        rem4 - 162 ≤ rem5 ∧
        wm5 dvTmp3 = B ∧
        (∀ x, 32 ≤ x → x ≠ dvTmp3 → wm5 x = wm4 x) := by
    by_cases hlt_b : pwbC * (depth * 2 ^ E.P.W.ib) ^ 2 < depth * 2 ^ (2 * E.P.W.ib)
    · rw [if_pos hlt_b, if_neg (by decide)] at hev5a
      have h5a_t4 : wm5a dvTmp4 = depth * 2 ^ (2 * E.P.W.ib) :=
        (hfr5a dvTmp4 (by decide)).trans hv4
      obtain ⟨wm5, rem5, hev5', hrem5', hv5', hfr5'⟩ :=
        evalMemStmt_hAssign (by omega) (dst := dvTmp3) (e := eV dvTmp4)
          (val := depth * 2 ^ (2 * E.P.W.ib)) (om := om) (rem := rem5a) (by decide)
          ⟨by decide, hlt _ (by decide)⟩ hwm5a_lt trivial (evalHExpr_var_eq h5a_t4)
          (show hExprCost w (eV dvTmp4) + 24 ≤ rem5a by
            simp only [hExprCost, s1CntWidthCost]
              at hrem hrem4 hrem5a ⊢; omega)
      refine ⟨wm5, rem5, hev5a.trans hev5',
        by simp only [hExprCost] at hrem5a hrem5' ⊢; omega, ?_,
        fun x hx hne => (hfr5' x hx hne).trans (hfr5a x hx)⟩
      rw [hv5', hB_def, max_eq_left hlt_b.le]
    · rw [if_neg hlt_b, if_pos rfl] at hev5a
      have hnop : evalMemStmt w R A u Dc .nop wm5a om rem5a = some (wm5a, om, rem5a) := by
        simp [evalMemStmt]
      refine ⟨wm5a, rem5a, hev5a.trans hnop,
        by simp only [hExprCost] at hrem5a ⊢; omega, ?_,
        fun x hx _ => hfr5a x hx⟩
      rw [hfr5a dvTmp3 (by decide), hm4_t3, hB_def, max_eq_right (not_lt.mp hlt_b)]
  have hwm5_lt := (evalMemStmt_props w R A u Dc (by omega) rem4 _ wm4 om wm5 om rem5 hev5
    hwm4_lt).2
  obtain ⟨wm6, rem6, hev6, hrem6, hv6, hfr6⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvTmp2) (e := eC 1) (om := om) (rem := rem5)
      (by decide) trivial hwm5_lt trivial
      (show evalHExpr w R A Dc wm5 (eC 1) = some 1 by
        simp [evalHExpr, ramWordMask, Nat.mod_eq_of_lt h1_w])
      (show hExprCost w (eC 1) + 24 ≤ rem5 by
        simp only [hExprCost, s1CntWidthCost] at hrem hrem4 hrem5 ⊢; omega)
  have hwm6_lt := (evalMemStmt_props w R A u Dc (by omega) rem5 _ wm5 om wm6 om rem6 hev6
    hwm5_lt).2
  have hkeep5 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4] → wm5 x = wm x :=
    fun x hx hnot => (hfr5 x hx (fun h => hnot (by simp [h]))).trans
      (hkeep4 x hx hnot)
  have hm6_w : wm6 dvW = w :=
    (hfr6 dvW (by decide) (by decide)).trans ((hkeep5 dvW (by decide) (by decide)).trans hW)
  obtain ⟨wm7, rem7, hev7, hrem7, hv7, hfr7⟩ :=
    evalMemStmt_hAssign (by omega) (dst := dvS1Wc) (e := eV dvW) (om := om) (rem := rem6)
      (by decide) ⟨by decide, hlt _ (by decide)⟩ hwm6_lt trivial (evalHExpr_var_eq hm6_w)
      (show hExprCost w (eV dvW) + 24 ≤ rem6 by
        simp only [hExprCost, s1CntWidthCost]
          at hrem hrem4 hrem5 hrem6 ⊢; omega)
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem6 _ wm6 om wm7 om rem7 hev7
    hwm6_lt).2
  have hev57 := hMemStmt_seq_eq (by omega) hwm4_lt hev5
    (hMemStmt_seq_eq (by omega) hwm5_lt hev6 hev7)
  have hev17 := evalMemStmt_mSeqList_append (by omega) [_, _, _, _] [_, _, _]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) wm om wm4 om wm7 om rem rem4 rem7 hwm
    hev14 hev57
  have hkeep7 : ∀ x, 32 ≤ x → x ∉ [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1Wc] → wm7 x = wm x :=
    fun x hx hnot => (hfr7 x hx (fun h => hnot (by simp [h]))).trans
      ((hfr6 x hx (fun h => hnot (by simp [h]))).trans
        (hkeep5 x hx fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h <;> exact hnot (by simp [h])))
  have hm7_t2 : wm7 dvTmp2 = 1 := (hfr7 dvTmp2 (by decide) (by decide)).trans hv6
  have hm7_t3 : wm7 dvTmp3 = B := (hfr7 dvTmp3 (by decide) (by decide)).trans
    ((hfr6 dvTmp3 (by decide) (by decide)).trans hv5_t3)
  simp only [hExprCost] at hrem6 hrem7
  have hrem_le : rem - (330 * w + 1350) ≤ rem7 := by
    have hc : 330 * w + 1060 + 162 + (18 + 24) + (24 + 24) ≤ 330 * w + 1350 := by
      simp only [Nat.add_assoc]
      exact Nat.add_le_add_left (by decide) _
    have h45 := (Nat.sub_le_sub_right hrem4 162).trans hrem5
    have h46 := (Nat.sub_le_sub_right h45 (18 + 24)).trans hrem6
    have h47 := (Nat.sub_le_sub_right h46 (24 + 24)).trans hrem7
    refine (Nat.sub_le_sub_left hc rem).trans ?_
    rw [Nat.sub_add_eq rem (330 * w + 1060 + 162 + (18 + 24)) (24 + 24),
      Nat.sub_add_eq rem (330 * w + 1060 + 162) (18 + 24),
      Nat.sub_add_eq rem (330 * w + 1060) 162]
    exact h47
  exact ⟨wm7, rem7, hev17, hrem_le, hm7_t2, hv7, hm7_t3, hkeep7⟩

lemma evalMemStmt_hS1ComputeCntWidth {N : WireNetworkSpec} {H' : ℝ}
    (S : ExactRatNormSpec N H') (E : ExplicitS1Realization N H' S)
    {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 4 ≤ w) (h200 : 200 ≤ 2 ^ w)
    {libOff basePtr maxA : ℕ} (hBase200 : 200 ≤ basePtr)
    (hBase : basePtr + (s1StaticWords S E libOff basePtr).length < 2 ^ w)
    (hA : S1ArithOK S E w maxA)
    {wm om : ℕ → ℕ} (hwm : ∀ x, wm x < 2 ^ w)
    (hS1 : S1MemOK S E libOff basePtr wm) (hTbl : wm dvTblPtr = basePtr)
    (hW : wm dvW = w)
    (a : N.I → ℕ) (haLe : ∀ i, a i ≤ maxA) (hDep : wm dvS1Depth = detDepth E.T a)
    {rem : ℕ} (hrem : s1CntWidthCost w ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hS1ComputeCntWidth wm om rem = some (wm', om, rem') ∧
      rem - s1CntWidthCost w ≤ rem' ∧
      wm' dvS1Wc = S1Inst.cntWidth E.P (detDepth E.T a) ∧
      (∀ x, 32 ≤ x → x ∉ [dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvS1Wc] →
        wm' x = wm x) := by
  let depth := detDepth E.T a
  let cc := pickConstsOf E.T E.P.W.ib
  let sumB := ∑ e' : Fin (Fintype.card N.E), E.T.B_numE ((eIdx N).symm e')
  let pwbC := max (2 ^ pickWP cc) (2 ^ pickWL cc * (sumB + 1))
  let B := pickWidthBound cc depth
  have hMaxDem : maxDem N a ≤ maxA := Finset.sup_le fun i _ => haLe i
  have hDepCap : depth ≤ E.C_d * (maxA + 1) * E.T.j₀ :=
    ((E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))).trans
              (Nat.le_mul_of_pos_right _ E.T.hj₀)
  have hB_def : B = max (depth * 2 ^ (2 * E.P.W.ib)) (pwbC * (depth * 2 ^ E.P.W.ib) ^ 2) :=
    rfl
  have hB_le_cap : B ≤ pickWidthBound cc (E.C_d * (maxA + 1) * E.T.j₀) := by
    rw [hB_def]
    exact max_le (le_trans (Nat.mul_le_mul_right _ hDepCap) (le_max_left _ _))
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hDepCap) 2))
        (le_max_right _ _))
  have hB_half : B < 2 ^ (w - 1) := lt_of_le_of_lt hB_le_cap hA.pwb_lt
  have hlt : ∀ x, x < 200 → x < 2 ^ w := fun _ hx => by omega
  obtain ⟨wm7, rem7, hev17, hrem7, hm7_t2, hm7_wc, hm7_t3, hkeep7⟩ :=
    hS1ComputeCntWidth_init S E hw h200 hBase200 hBase hA hwm hS1 hTbl hW a haLe hDep hrem
  have hwm7_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm7 om rem7 hev17
    hwm).2
  let i0 := Nat.clog 2 (B + 1)
  have hi0_le_wm1 : i0 ≤ w - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  have hi0_lt_w : i0 < w := by omega
  have hB_lt_i0 : B < 2 ^ i0 := Nat.le_pow_clog (by decide) (B + 1)
  have hle_B_of_lt : ∀ j < i0, 2 ^ j ≤ B := by
    intro j hj
    by_contra hc
    have hle : i0 ≤ j := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    omega
  let keptW : List ℕ := [dvI, dvIBnd, dvTmp2, dvS1Wc]
  let InvW : ℕ → (ℕ → ℕ) → Prop := fun n wm' =>
    n ≤ w ∧ wm' dvIBnd = w ∧ wm' dvI = w - n ∧
    (w - n ≤ i0 → wm' dvS1Wc = w ∧ wm' dvTmp2 = 2 ^ (w - n)) ∧
    (i0 < w - n → wm' dvS1Wc = i0 + 1 ∧ wm' dvTmp2 = 2 ^ i0) ∧
    (∀ x, 32 ≤ x → x ∉ keptW → wm' x = wm7 x)
  have hInvW_fr : ∀ n w1 w2, (∀ x, 32 ≤ x → w1 x = w2 x) → InvW n w1 → InvW n w2 := by
    intro n w1 w2 heq ⟨hn, hb, hi, hle, hgt, hoth⟩
    refine ⟨hn, ?_, ?_, fun h => ?_, fun h => ?_, fun x hx hnot => ?_⟩
    · rw [← heq dvIBnd (by decide)]; exact hb
    · rw [← heq dvI (by decide)]; exact hi
    · rw [← heq dvS1Wc (by decide), ← heq dvTmp2 (by decide)]; exact hle h
    · rw [← heq dvS1Wc (by decide), ← heq dvTmp2 (by decide)]; exact hgt h
    · rw [← heq x hx]; exact hoth x hx hnot
  have hInvW_init : ∀ wm8, (∀ x, 32 ≤ x → wm8 x =
      Function.update (Function.update wm7 dvI 0) dvIBnd w x) → InvW (w - 0) wm8 := by
    intro wm8 h8
    have h8_wc : wm8 dvS1Wc = w := by
      rw [h8 dvS1Wc (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hm7_wc]
    have h8_t2 : wm8 dvTmp2 = 1 := by
      rw [h8 dvTmp2 (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hm7_t2]
    refine ⟨le_rfl, ?_, ?_, fun _ => ⟨h8_wc, by simpa using h8_t2⟩, fun h => by omega,
      fun x hx hnot => ?_⟩
    · rw [h8 dvIBnd (by decide), Function.update_self]
    · rw [h8 dvI (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
    · have hnb : x ≠ dvIBnd := fun h => hnot (by simp [keptW, h])
      have hni : x ≠ dvI := fun h => hnot (by simp [keptW, h])
      rw [h8 x hx, Function.update_of_ne hnb, Function.update_of_ne hni]
  have hInvW_lo : ∀ n wm', InvW n wm' → wm' dvIBnd = w ∧ wm' dvI = w - n ∧
      (0 < n → wm' dvI < w) := fun n wm' ⟨hn, hb, hi, _, _, _⟩ =>
    ⟨hb, hi, fun h0 => by omega⟩
  have hm7_w : wm7 dvW = w := (hkeep7 dvW (by decide) (by decide)).trans hW
  have hStepW := hS1ComputeCntWidth_step (R := R) (A := A) (u := u) (Dc := Dc)
    hw h200 hB_half hB_lt_i0 hle_B_of_lt hm7_t3 hm7_w
  have hloW_ev : evalHExpr w R A Dc wm7 (eC 0) = some 0 := by simp [evalHExpr, ramWordMask]
  have hhiW_ev : ∀ wm8, (∀ x, 32 ≤ x → x ≠ dvI → wm8 x = wm7 x) →
      (eV dvW).LoadsGe 32 w R A Dc wm8 ∧ evalHExpr w R A Dc wm8 (eV dvW) = some w := by
    intro wm8 h8
    exact ⟨trivial, by simp [evalHExpr, (h8 dvW (by decide) (by decide)).trans hm7_w]⟩
  obtain ⟨wm8, om8, rem8, hev8, hrem8, hIFW⟩ :=
    evalMemStmt_hForRange_run (by omega) dvI dvIBnd ⟨by decide, hlt _ (by decide)⟩
      ⟨by decide, hlt _ (by decide)⟩ (by decide) (eC 0) (eV dvW) _ (66 * w + 366)
      (by decide) (by decide) trivial ⟨by decide, hlt _ (by decide)⟩
      wm7 om rem7 0 w hwm7_lt trivial hloW_ev hhiW_ev (Nat.zero_le _)
      (Nat.lt_pow_self (a := 2) (by decide)) InvW hInvW_fr hInvW_init hInvW_lo hStepW
      (by simp only [hExprCost, s1CntWidthCost, Nat.sub_zero] at hrem hrem7 ⊢
          have : w * (66 * w + 366 + 174) ≤ w * (66 * w + 550) := Nat.mul_le_mul_left _ (by omega)
          omega)
  have hom8 : om8 = om :=
    evalMemStmt_hForRange_om_eq (by omega)
      (hIfZero_noStoreOut _
        (hIfZero_noStoreOut _ (hAssign_noStoreOut _ _) (hAssign_noStoreOut _ _)) rfl) hev8
  rw [hom8] at hev8
  rcases hIFW with ⟨_, _, _, _, hgt8, hoth8⟩
  rw [Nat.sub_zero] at hgt8
  have hwc_eq : wm8 dvS1Wc = S1Inst.cntWidth E.P depth := by
    rw [(hgt8 hi0_lt_w).1]; rfl
  have hevAll := evalMemStmt_mSeqList_append (by omega) [_, _, _, _, _, _, _] [_]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) wm om wm7 om wm8 om rem rem7 rem8 hwm
    hev17 hev8
  simp only [hExprCost, s1CntWidthCost, Nat.sub_zero] at hrem hrem7 hrem8 ⊢
  have hw_m : w * (66 * w + 366 + 174) ≤ w * (66 * w + 550) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨wm8, rem8, hevAll, by omega, hwc_eq, fun x hx hnot => ?_⟩
  exact (hoth8 x hx fun h => by
    simp only [keptW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> exact hnot (by simp [h])).trans
    (hkeep7 x hx fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;> exact hnot (by simp [h]))

end MemStmtDiag

end Superlinear.CompressionBridge
