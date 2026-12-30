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

public import Superlinear.CompressionBridge.LaneSymSubst
public import Superlinear.CompressionBridge.LaneWidthPack

/-!
# Symbolic Packing Step in `(18)` Local Form (`compression.md §§4–5, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Nine symbolic local moves and `packSymWidthStep` -/

namespace LanePackSetup

variable {G : LaneBaseGraph} (P : LanePackSetup G)

/-- Symbolic realization of `packLoc1` (`mergeLocal`). -/
noncomputable def packSymLoc1 {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc1 S) lib trie :=
  SymWiredLocalData.merge (laneShape G S.b) P.phase1Map hlt

/-- Symbolic realization of `packLoc2` (`concatLocal` / `coarsen`). -/
noncomputable def packSymLoc2 {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc2 S) lib trie :=
  SymWiredLocalData.coarsen (P.phase1 S).shape (P.bundleGroup S) (P.phase2Src S)
    (P.phase2Dst S) (P.phase2_src_compat S) (P.phase2_dst_compat S) _ (fun _ => rfl) hlt

/-- Symbolic realization of `packLoc3` (`splitLocal` / `refine`). -/
noncomputable def packSymLoc3 {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc3 S) lib trie :=
  SymWiredLocalData.refine (P.phase2 S).shape (P.pieceGroup S) (P.pieceWidth S)
    (P.phase3a_hsum S) hlt

/-- Symbolic realization of `packLoc4` (`flipLocal`). -/
noncomputable def packSymLoc4 {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc4 S) lib trie :=
  @SymWiredLocalData.flip lib trie (P.phase3a S).shape (P.cdRev S) (P.decCdRev S) hlt

/-- Symbolic realization of `packLoc5` (`substFamily`). -/
noncomputable def packSymLoc5 {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc5 (fun a => (Rs a).toOuterWireRealization) S ι) lib trie :=
  SymWiredLocalData.substFamily (fun γ => Rs (P.pieceDem S γ)) (P.phase3b S).shape
    (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy ι hlt

/-- Symbolic realization of `packLoc6` (`mergeLocal` along `layoutHost`). -/
noncomputable def packSymLoc6 {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc6 (fun a => (Rs a).toOuterWireRealization) S ι ℓ) lib trie :=
  SymWiredLocalData.merge (P.phase3 (fun a => (Rs a).toOuterWireRealization) S ι).shape
    (P.layoutHost S ℓ) hlt

/-- Symbolic realization of `packLoc7` (`padZeroLocal`). -/
noncomputable def packSymLoc7 {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    SymWiredLocalData (P.packLoc7 (fun a => (Rs a).toOuterWireRealization) S ι ℓ) lib trie :=
  SymWiredLocalData.padZero (P.phase4 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape
    (P.PadZ ℓ) (fun z => ((z.1.1, z.2) : P.NewPos))
    (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos)) hlt

/-- Symbolic realization of `packLoc8` (`splitLocal` / `refine`). -/
noncomputable def packSymLoc8 (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    SymWiredLocalData
      (P.packLoc8 (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) lib trie :=
  SymWiredLocalData.refine (P.phase4Pad (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape
    (P.packArc (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (P.packWidth (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (P.sum_fiber_packWidth (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) hlt

/-- Symbolic realization of `packLoc9` (`toLaneLocal`). -/
noncomputable def packSymLoc9 (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    SymWiredLocalData
      (P.packLoc9 (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) lib trie :=
  SymWiredLocalData.toLane (P.phase5 (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ).shape
    (P.packedGraphOf hφ hc ℓ) (Equiv.refl _) (Equiv.refl _)
    (P.phase5_src (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ)
    (P.phase5_dst (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) hlt

/-- Composite symbolic realization of `packLoc` over `(lib, trie)`. -/
noncomputable def packSymLoc (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    SymWiredLocalData
      (P.packLoc (fun a => (Rs a).toOuterWireRealization) hφ hc S ι ℓ) lib trie :=
  (P.packSymLoc1 S hlt).comp ((P.packSymLoc2 S hlt).comp ((P.packSymLoc3 S hlt).comp
    ((P.packSymLoc4 S hlt).comp ((P.packSymLoc5 S Rs ι hlt).comp
      ((P.packSymLoc6 S Rs ι ℓ hlt).comp ((P.packSymLoc7 S Rs ι ℓ hlt).comp
        ((P.packSymLoc8 hφ hc S Rs ι ℓ hlt).comp (P.packSymLoc9 hφ hc S Rs ι ℓ hlt))))))))

end LanePackSetup

/-- Symbolic realization of `packWidthStep m L''` over `(lib, trie)`. -/
noncomputable def packSymWidthStep (m L'' : ℕ) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (hlt : LibTrieOK lib trie) :
    SymWidthStep (packWidthStep m L'' fun a => (Rs a).toOuterWireRealization) lib trie where
  symLoc G hG b ι :=
    let P := LanePackSetup.ofShape G hG.1 hG.2
    P.packSymLoc (LanePackSetup.phiGood_ofShape G hG.1 hG.2) P.roleCounts (packDummy b) Rs ι
      (P.chooseLayout (fun a => (Rs a).toOuterWireRealization) (packDummy b) ι) hlt

/-! ### Uniform `(m, Csym, C₀)` constants for `packSymWidthStep_bound` -/

/-- Upper bound on the number of pieces placed at a single phase-1 position per site slot. -/
noncomputable def packSiteBound (m : ℕ) : ℕ :=
  max (2 ^ m * lanePackQ (2 ^ m)) (lanePackBigK (2 ^ m) * (2 * 2 ^ m))

/-- Layout-host fiber bound (`packLoc6`). -/
noncomputable def packF6 (m : ℕ) : ℕ :=
  1 + 2 * lanePackBigK (2 ^ m) + 2 * (2 ^ m * lanePackQ (2 ^ m))

/-- Uniform position fiber cardinality bound of `packWidthStep`. -/
noncomputable def packFτ (m : ℕ) : ℕ :=
  packF6 m * lanePackBigK (2 ^ m)

/-- Slice-map length bound for `packLoc8 ∘ packLoc9`. -/
def packLμ8 (m : ℕ) : ℕ :=
  2 * lanePackDPrime m * (2 * lanePackDPrime m + 1)

/-- Slice-map length bound for `packLoc7 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ7 (m : ℕ) : ℕ :=
  16 * (2 ^ m * lanePackQ (2 ^ m)) * (packLμ8 m + 1)

/-- Slice-map length bound for `packLoc6 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ6 (m : ℕ) : ℕ :=
  16 * packSiteBound m * (packLμ7 m + 1)

/-- Slice-map length bound for `packLoc5 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ5 (m : ℕ) : ℕ :=
  2 * (2 ^ m * lanePackQ (2 ^ m) + lanePackBigK (2 ^ m) * 2 ^ m) * (packLμ6 m + 1)

/-- Slice-map length bound for `packLoc4 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ4 (m : ℕ) : ℕ :=
  2 * (2 ^ m * lanePackQ (2 ^ m) + lanePackBigK (2 ^ m) * 2 ^ m) * (packLμ5 m + 1)

/-- Slice-map length bound for `packLoc3 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ3 (m : ℕ) : ℕ :=
  2 * (2 ^ m * lanePackQ (2 ^ m) + lanePackBigK (2 ^ m) * 2 ^ m) * (packLμ4 m + 1)

/-- Slice-map length bound for `packLoc2 ∘ ... ∘ packLoc9`. -/
noncomputable def packLμ2 (m : ℕ) : ℕ :=
  2 * lanePackBigK (2 ^ m) * 2 ^ m * (packLμ3 m + 1)

/-- Uniform slice-map length bound of `packSymWidthStep`. -/
noncomputable def packLμ (m : ℕ) : ℕ :=
  2 * 2 ^ m * (packLμ2 m + 1)

/-- Uniform kernel operation count bound of `packSymWidthStep`. -/
noncomputable def packKops (m Csym : ℕ) : ℕ :=
  packF6 m * (6 * packSiteBound m * (Csym * (1 + 21 * Csym)) *
    (1 + Csym * (1 * (packLμ6 m + 1) + 1))) * (1 + Csym * 2) ^ 4

/-- Uniform hidden-bit constant of `packSymWidthStep`. -/
noncomputable def packHc (m Csym : ℕ) (C₀ : ℝ) : ℕ :=
  8 * 2 ^ m * lanePackQ (2 ^ m) * packWidthConst C₀ +
    packF6 m * (8 * packSiteBound m + 48 * packSiteBound m * Csym + lanePackBigK (2 ^ m) * 2 ^ m)

/-- Uniform repetition-count constant of `packSymWidthStep`. -/
def packMc (_m Csym : ℕ) : ℕ := 8 * Csym

/-! ### Uniform local bounds and composition -/

private structure WiredBound {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (W : SymWiredLocalData D lib trie) (Fτ Lμ Kκ Kops A H M : ℕ) : Prop where
  fiber_le : ∀ w, Fintype.card {v : sh.Pos // D.π v = w} ≤ Fτ
  μ_len_le : ∀ w v, (W.μ w v).length ≤ Lμ
  κ_len_le : ∀ w, (W.κ w).length ≤ Kκ
  pK_ops_le : ∀ w, (W.pK w).ops.length ≤ Kops
  pK_argsLen_le : ∀ w, ∀ op ∈ (W.pK w).ops, op.argsLen ≤ A
  hid_le : ∀ w, W.τ w + (W.pK w).numHid ≤ H
  maxCount_le : ∀ w, (W.pK w).maxCount ≤ M

private theorem WiredBound.mono {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {W : SymWiredLocalData D lib trie}
    {F L K O A H M F' L' K' O' A' H' M' : ℕ}
    (h : WiredBound W F L K O A H M)
    (hF : F = F') (hL : L = L') (hK : K = K') (hO : O = O')
    (hA : A = A') (hH : H = H') (hM : M = M') :
    WiredBound W F' L' K' O' A' H' M' := by
  subst hF; subst hL; subst hK; subst hO; subst hA; subst hH; subst hM; exact h

private theorem list_map_add_mul_le (A c C : ℕ) (hc : c ≤ C) :
    ∀ (l : List SymOp) (_hl : ∀ op ∈ l, op.argsLen ≤ A),
      (l.map fun op => 1 + op.argsLen * c).sum ≤ l.length * (1 + A * C)
  | [], _ => by simp
  | op :: ops, hl => by
    have h1 : op.argsLen ≤ A := hl op List.mem_cons_self
    have h2 : (ops.map fun o => 1 + o.argsLen * c).sum ≤ ops.length * (1 + A * C) :=
      list_map_add_mul_le A c C hc ops fun o ho => hl o (List.mem_cons_of_mem _ ho)
    have h3 : 1 + op.argsLen * c ≤ 1 + A * C :=
      Nat.add_le_add_left (Nat.mul_le_mul h1 hc) 1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem WiredBound.comp {sh sh' sh'' : FGShape}
    {D₁ : LocalData sh sh'} {D₂ : LocalData sh' sh''}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {W₁ : SymWiredLocalData D₁ lib trie} {W₂ : SymWiredLocalData D₂ lib trie}
    {F₁ L₁ K₁ O₁ A H₁ M₁ F₂ L₂ K₂ O₂ H₂ M₂ : ℕ}
    (h₁ : WiredBound W₁ F₁ L₁ K₁ O₁ A H₁ M₁)
    (h₂ : WiredBound W₂ F₂ L₂ K₂ O₂ A H₂ M₂) :
    WiredBound (W₁.comp W₂) (F₂ * F₁) (L₁ * (L₂ + 1)) 1
      (O₂ * (1 + A * (K₂ + 1)) + F₂ * (O₁ * (1 + A * (K₁ * (L₂ + 1) + 1))))
      A (H₂ + F₂ * H₁) (max M₂ M₁) where
  fiber_le w := by
    rw [LocalData.comp_fiberCard D₁ D₂ w]
    calc ∑ u : {u : sh'.Pos // D₂.π u = w}, Fintype.card {v : sh.Pos // D₁.π v = u.1}
        ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, F₁ :=
          Finset.sum_le_sum fun u _ => h₁.fiber_le u.1
      _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * F₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ F₂ * F₁ := Nat.mul_le_mul_right _ (h₂.fiber_le w)
  μ_len_le w v :=
    (SymWiredLocalData.comp_μ_length_le W₁ W₂ w v).trans
      (Nat.mul_le_mul (h₁.μ_len_le (D₁.π v.1) ⟨v.1, rfl⟩)
        (Nat.add_le_add_right (h₂.μ_len_le w ⟨D₁.π v.1, v.2⟩) 1))
  κ_len_le w := le_of_eq (SymWiredLocalData.comp_κ_length W₁ W₂ w)
  pK_ops_le w := by
    refine (SymWiredLocalData.comp_pK_ops_length_le W₁ W₂ w).trans ?_
    refine Nat.add_le_add ?_ ?_
    · have hm := list_map_add_mul_le A ((W₂.κ w).length + 1) (K₂ + 1)
        (Nat.add_le_add_right (h₂.κ_len_le w) 1) (W₂.pK w).ops (h₂.pK_argsLen_le w)
      exact hm.trans (Nat.mul_le_mul_right _ (h₂.pK_ops_le w))
    · have hterm : ∀ u : {u : sh'.Pos // D₂.π u = w},
          ((W₁.pK u.1).ops.map fun op =>
            1 + op.argsLen * ((W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1)).sum ≤
            O₁ * (1 + A * (K₁ * (L₂ + 1) + 1)) := fun u => by
        have hc : (W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1 ≤ K₁ * (L₂ + 1) + 1 :=
          Nat.add_le_add_right
            (Nat.mul_le_mul (h₁.κ_len_le u.1) (Nat.add_le_add_right (h₂.μ_len_le w u) 1)) 1
        exact (list_map_add_mul_le A _ (K₁ * (L₂ + 1) + 1) hc (W₁.pK u.1).ops
          (h₁.pK_argsLen_le u.1)).trans (Nat.mul_le_mul_right _ (h₁.pK_ops_le u.1))
      calc ∑ u : {u : sh'.Pos // D₂.π u = w}, _
          ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, O₁ * (1 + A * (K₁ * (L₂ + 1) + 1)) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * _ := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ F₂ * _ := Nat.mul_le_mul_right _ (h₂.fiber_le w)
  pK_argsLen_le w op hop :=
    SymWiredLocalData.comp_pK_argsLen_le W₁ W₂ A (h₁.pK_argsLen_le) (h₂.pK_argsLen_le) w op hop
  hid_le w := by
    rw [SymWiredLocalData.comp_tau W₁ W₂ w, SymWiredLocalData.comp_pK_numHid W₁ W₂ w]
    have hsum : (∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.τ u.1 + (W₁.pK u.1).numHid)) ≤
        F₂ * H₁ := by
      calc ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.τ u.1 + (W₁.pK u.1).numHid)
          ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, H₁ :=
            Finset.sum_le_sum fun u _ => h₁.hid_le u.1
        _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * H₁ := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ F₂ * H₁ := Nat.mul_le_mul_right _ (h₂.fiber_le w)
    have hsum' : (∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1) +
        (∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.pK u.1).numHid) ≤ F₂ * H₁ := by
      rw [← Finset.sum_add_distrib]
      exact hsum
    have h2 := h₂.hid_le w
    omega
  maxCount_le w := by
    refine (SymWiredLocalData.comp_pK_maxCount_le W₁ W₂ w).trans (max_le ?_ ?_)
    · exact (h₂.maxCount_le w).trans (le_max_left _ _)
    · exact Finset.sup_le fun u _ => (h₁.maxCount_le u.1).trans (le_max_right _ _)

private lemma card_fintype_eq {α : Type*} {i₁ i₂ : Fintype α} {n : ℕ}
    (h : @Fintype.card α i₁ = n) : @Fintype.card α i₂ = n :=
  (@Fintype.card_congr _ _ i₂ i₁ (Equiv.refl α)).trans h

private lemma card_fintype_le {α : Type*} {i₁ i₂ : Fintype α} {n : ℕ}
    (h : @Fintype.card α i₁ ≤ n) : @Fintype.card α i₂ ≤ n :=
  (@Fintype.card_congr _ _ i₂ i₁ (Equiv.refl α)).trans_le h

/-! ### Combinatorial fiber and degree bounds for `LanePackSetup` -/

private theorem card_thickHost_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (p : P.NewPos) :
    Fintype.card {v : G.Pos // P.thickHost v = p} ≤ lanePackBigK (2 ^ P.m) := by
  classical
  have hK : lanePackBigK (2 ^ P.m) =
      Fintype.card ((Fin (P.m + 2) → ZMod 2) × (Fin P.m → ZMod 2)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, lanePackBigK_eq, pow_add]
    ring
  rw [hK]
  refine Fintype.card_le_of_injective
    (fun v => ((P.laneEquiv v.1.2).1, (P.laneEquiv v.1.2).2.1)) ?_
  rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
  have hbase : P.thickHost v₁ = P.thickHost v₂ := hv₁.trans hv₂.symm
  unfold LanePackSetup.thickHost at hbase
  simp only [Prod.mk.injEq] at h hbase
  obtain ⟨hU, hh⟩ := h
  obtain ⟨⟨hx, hj⟩, hg⟩ := hbase
  have hlane : P.laneEquiv v₁.2 = P.laneEquiv v₂.2 :=
    Prod.ext hU (Prod.ext hh (Prod.ext hj hg))
  exact Subtype.ext (Prod.ext hx (P.laneEquiv.injective hlane))

private theorem card_phase1Map_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (u : P.Phase1Pos) :
    Fintype.card {v : G.Pos // P.phase1Map v = u} ≤ lanePackBigK (2 ^ P.m) := by
  classical
  have hK1 : 1 ≤ lanePackBigK (2 ^ P.m) := by
    rw [lanePackBigK_eq]
    have : 1 ≤ (2 ^ P.m) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    omega
  rcases u with p | w | x
  · refine (Fintype.card_le_of_injective (fun v : {v : G.Pos // P.phase1Map v = Sum.inl p} =>
      (⟨v.1, by
        have hv := v.2
        by_cases hT : P.thick v.1
        · rw [LanePackSetup.phase1Map, if_pos hT] at hv
          exact Sum.inl_injective hv
        · rw [LanePackSetup.phase1Map, if_neg hT] at hv
          exact absurd hv Sum.inr_ne_inl⟩ : {v : G.Pos // P.thickHost v = p})) ?_).trans
      (card_thickHost_fiber_le P p)
    rintro ⟨v₁, _⟩ ⟨v₂, _⟩ h
    exact Subtype.ext (Subtype.mk.inj h)
  · refine (Fintype.card_le_one_iff.mpr fun v₁ v₂ => ?_).trans hK1
    have key : ∀ v : {v : G.Pos // P.phase1Map v = Sum.inr (Sum.inl w)}, v.1 = w := by
      rintro ⟨v, hv⟩
      by_cases hT : P.thick v
      · rw [LanePackSetup.phase1Map, if_pos hT] at hv
        exact absurd hv Sum.inl_ne_inr
      · rw [LanePackSetup.phase1Map, if_neg hT] at hv
        exact Sum.inl_injective (Sum.inr_injective hv)
    exact Subtype.ext ((key v₁).trans (key v₂).symm)
  · have : IsEmpty {v : G.Pos // P.phase1Map v = Sum.inr (Sum.inr x)} := by
      refine ⟨fun ⟨v, hv⟩ => ?_⟩
      by_cases hT : P.thick v
      · rw [LanePackSetup.phase1Map, if_pos hT] at hv
        exact absurd hv Sum.inl_ne_inr
      · rw [LanePackSetup.phase1Map, if_neg hT] at hv
        exact absurd (Sum.inr_injective hv) Sum.inl_ne_inr
    simp

private theorem card_arc_phase1Map_src_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (u : P.Phase1Pos) :
    Fintype.card {e : G.Arc // P.phase1Map (G.arcSrc e) = u} ≤
      lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
  classical
  let inj : {e : G.Arc // P.phase1Map (G.arcSrc e) = u} →
      Σ v : {v : G.Pos // P.phase1Map v = u}, {e : G.Arc // G.arcSrc e = v.1} :=
    fun e => ⟨⟨G.arcSrc e.1, e.2⟩, ⟨e.1, rfl⟩⟩
  refine (Fintype.card_le_of_injective inj ?_).trans ?_
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (congrArg (fun p => p.2.1) h)
  · rw [Fintype.card_sigma]
    have hd : ∀ v : {v : G.Pos // P.phase1Map v = u},
        Fintype.card {e : G.Arc // G.arcSrc e = v.1} = 2 ^ P.m := fun v =>
      (card_arcSrc_eq v.1).trans P.hd
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_phase1Map_fiber_le P u)

private theorem card_arc_phase1Map_dst_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (u : P.Phase1Pos) :
    Fintype.card {e : G.Arc // P.phase1Map (G.arcDst e) = u} ≤
      lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
  classical
  let inj : {e : G.Arc // P.phase1Map (G.arcDst e) = u} →
      Σ v : {v : G.Pos // P.phase1Map v = u}, {e : G.Arc // G.arcDst e = v.1} :=
    fun e => ⟨⟨G.arcDst e.1, e.2⟩, ⟨e.1, rfl⟩⟩
  refine (Fintype.card_le_of_injective inj ?_).trans ?_
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (congrArg (fun p => p.2.1) h)
  · rw [Fintype.card_sigma]
    have hd : ∀ v : {v : G.Pos // P.phase1Map v = u},
        Fintype.card {e : G.Arc // G.arcDst e = v.1} = 2 ^ P.m := fun v =>
      (card_arcDst_eq v.1).trans P.hd
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_phase1Map_fiber_le P u)

private theorem card_bundleA_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G) (p : P.NewPos) :
    Fintype.card {β : P.Bundle // P.bundleA β = p} ≤ 2 ^ P.m := by
  classical
  refine (Fintype.card_le_of_injective (fun β => β.1.2.1) ?_).trans
    (le_of_eq ((Fintype.card_fin G.d).trans P.hd))
  rintro ⟨⟨x₁, h₁, j₁, g₁⟩, hb₁⟩ ⟨⟨x₂, h₂, j₂, g₂⟩, hb₂⟩ h
  have hb : P.bundleA (x₁, h₁, j₁, g₁) = P.bundleA (x₂, h₂, j₂, g₂) := hb₁.trans hb₂.symm
  unfold LanePackSetup.bundleA at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨hx, hj⟩, hg⟩ := hb
  dsimp only at h
  subst hx; subst h; subst hj; subst hg
  rfl

private theorem card_bundleB_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G) (p : P.NewPos) :
    Fintype.card {β : P.Bundle // P.bundleB β = p} ≤ 2 ^ P.m := by
  classical
  refine (Fintype.card_le_of_injective (fun β => G.inSlot (β.1.1, β.1.2.1)) ?_).trans
    (le_of_eq ((Fintype.card_fin G.d).trans P.hd))
  rintro ⟨⟨x₁, h₁, j₁, g₁⟩, hb₁⟩ ⟨⟨x₂, h₂, j₂, g₂⟩, hb₂⟩ h
  have hb : P.bundleB (x₁, h₁, j₁, g₁) = P.bundleB (x₂, h₂, j₂, g₂) := hb₁.trans hb₂.symm
  unfold LanePackSetup.bundleB at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨hdst, hj⟩, hg⟩ := hb
  have ha : (x₁, h₁) = (x₂, h₂) := G.inBij.1 (Prod.ext hdst h)
  have hx : x₁ = x₂ := congrArg Prod.fst ha
  have hh : h₁ = h₂ := congrArg Prod.snd ha
  subst hx; subst hh
  have hj' : j₁ = j₂ := add_right_cancel hj
  have hg' : g₁ = g₂ := add_right_cancel hg
  subst hj'; subst hg'
  rfl

private theorem card_thin_baseHost_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (ℓ : Bool) (p : P.NewPos) :
    Fintype.card {w : G.Pos // ¬ P.thick w ∧ P.baseHost ℓ (Sum.inr (Sum.inl w)) = p} ≤
      lanePackBigK (2 ^ P.m) := by
  classical
  let B := {β : P.Bundle // (if ℓ then P.bundleB β else P.bundleA β) = p}
  have hB : Fintype.card B ≤ 2 ^ P.m := by
    cases ℓ
    · exact card_bundleA_fiber_le P p
    · exact card_bundleB_fiber_le P p
  have hK : Fintype.card ((Fin (P.m + 2) → ZMod 2) × B) ≤ lanePackBigK (2 ^ P.m) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, lanePackBigK_eq,
      pow_add]
    calc 2 ^ P.m * 2 ^ 2 * Fintype.card B
        ≤ 2 ^ P.m * 2 ^ 2 * 2 ^ P.m := Nat.mul_le_mul_left _ hB
      _ = 4 * (2 ^ P.m) ^ 2 := by ring
  refine (Fintype.card_le_of_injective (fun w => ((P.laneEquiv w.1.2).1,
      (⟨P.thinBundle w.1, by
        have hw := w.2.2
        change (if P.thick w.1 then P.thickHost w.1 else _) = p at hw
        rw [if_neg w.2.1] at hw
        exact hw⟩ : B))) ?_).trans hK
  rintro ⟨w₁, _, hw₁⟩ ⟨w₂, _, hw₂⟩ h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨hU, htb⟩ := h
  unfold LanePackSetup.thinBundle at htb
  simp only [Prod.mk.injEq] at htb
  obtain ⟨hx, hs, hj, hg⟩ := htb
  have hslot : (P.laneEquiv w₁.2).2.1 = (P.laneEquiv w₂.2).2.1 := P.slotEquiv.injective hs
  rw [hx] at hj
  have hj' : (P.laneEquiv w₁.2).2.2.1 = (P.laneEquiv w₂.2).2.2.1 := add_right_cancel hj
  have hl : P.laneEquiv w₁.2 = P.laneEquiv w₂.2 :=
    Prod.ext hU (Prod.ext hslot (Prod.ext hj' hg))
  exact Subtype.ext (Prod.ext hx (P.laneEquiv.injective hl))

private theorem card_roleHost_piece_eq {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) (ℓ : Bool) (s : Fin 6) (p : P.NewPos) :
    Fintype.card {γ : P.Piece // P.roleHost ℓ γ s = p} = 2 ^ P.m * lanePackQ (2 ^ P.m) := by
  classical
  let e₁ : {γ : P.Piece // P.roleHost ℓ γ s = p} ≃
      {k : P.Key // P.roleBase ℓ k s = p.1} :=
    { toFun := fun γ => ⟨P.keyOf γ.1, by
        have h : P.roleHost ℓ γ.1 s = p := γ.2
        change P.roleHost ℓ (P.pieceOf (P.keyOf γ.1) γ.1.1.2.2.2) s = p at h
        rw [P.roleHost_eq_roleBase] at h
        exact (Prod.ext_iff.mp h).1⟩
      invFun := fun k => ⟨P.pieceOf k.1 (p.2 - P.roleOff ℓ k.1 s), by
        have h := P.roleHost_eq_roleBase ℓ k.1 (p.2 - P.roleOff ℓ k.1 s) s
        have hadd : P.roleOff ℓ k.1 s + (p.2 - P.roleOff ℓ k.1 s) = p.2 := by abel
        rw [hadd] at h
        have hr : P.roleHost ℓ (P.pieceOf k.1 (p.2 - P.roleOff ℓ k.1 s)) s =
            (P.roleBase ℓ k.1 s, p.2) := h
        rw [k.2] at hr
        exact hr.trans (Prod.eta p)⟩
      left_inv := fun γ => by
        refine Subtype.ext ?_
        have h : P.roleHost ℓ γ.1 s = p := γ.2
        change P.roleHost ℓ (P.pieceOf (P.keyOf γ.1) γ.1.1.2.2.2) s = p at h
        rw [P.roleHost_eq_roleBase] at h
        have hr : P.roleOff ℓ (P.keyOf γ.1) s + γ.1.1.2.2.2 = p.2 := (Prod.ext_iff.mp h).2
        have hr' : p.2 - P.roleOff ℓ (P.keyOf γ.1) s = γ.1.1.2.2.2 := by
          rw [← hr]; abel
        dsimp only
        rw [hr']
        rfl
      right_inv := fun k => Subtype.ext (P.keyOf_pieceOf k.1 _) }
  exact (Fintype.card_congr e₁).trans
    ((hc ℓ s p.1).trans (congrArg (· * lanePackQ (2 ^ P.m)) P.hd))

private theorem card_layoutHost_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) (S : LaneState G) (ℓ : Bool) (p : P.NewPos) :
    Fintype.card {u : P.Phase1Pos // P.layoutHost S ℓ u = p} ≤ packF6 P.m := by
  classical
  have h1 : Fintype.card {x : P.NewPos // P.layoutHost S ℓ (Sum.inl x) = p} ≤ 1 := by
    refine Fintype.card_le_one_iff.mpr fun a b => ?_
    exact Subtype.ext (a.2.trans b.2.symm)
  have h2a : Fintype.card {w : G.Pos // P.thick w ∧ P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} ≤
      lanePackBigK (2 ^ P.m) := by
    let inj : {w : G.Pos // P.thick w ∧ P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} →
        {w : G.Pos // P.thickHost w = p} := fun w =>
      ⟨w.1, by
        have hw := w.2.2
        change (if P.thick w.1 then P.thickHost w.1 else _) = p at hw
        rwa [if_pos w.2.1] at hw⟩
    refine (Fintype.card_le_of_injective inj ?_).trans (card_thickHost_fiber_le P p)
    rintro ⟨w₁, _⟩ ⟨w₂, _⟩ h
    exact Subtype.ext (Subtype.mk.inj h)
  have h2b := card_thin_baseHost_fiber_le P ℓ p
  have h2 : Fintype.card {w : G.Pos // P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} ≤
      2 * lanePackBigK (2 ^ P.m) := by
    let e2 : {w : G.Pos // P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} ≃
        {w : G.Pos // P.thick w ∧ P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} ⊕
        {w : G.Pos // ¬ P.thick w ∧ P.baseHost ℓ (Sum.inr (Sum.inl w)) = p} :=
      { toFun := fun w => if h : P.thick w.1 then Sum.inl ⟨w.1, h, w.2⟩
          else Sum.inr ⟨w.1, h, w.2⟩
        invFun := Sum.elim (fun w => ⟨w.1, w.2.2⟩) (fun w => ⟨w.1, w.2.2⟩)
        left_inv := fun w => by by_cases h : P.thick w.1 <;> simp [h]
        right_inv := fun w => by
          rcases w with ⟨w, hw, _⟩ | ⟨w, hw, _⟩
          · simp [hw]
          · simp [hw] }
    rw [Fintype.card_congr e2, Fintype.card_sum]
    omega
  have h3_slot : ∀ s : Fin 6,
      Fintype.card {γ : P.Piece // P.roleHost ℓ γ s = p} = 2 ^ P.m * lanePackQ (2 ^ P.m) :=
    fun s => card_roleHost_piece_eq P hc ℓ s p
  have h3 : Fintype.card {x : P.Piece × Fin 2 //
      P.layoutHost S ℓ (Sum.inr (Sum.inr x)) = p} ≤ 2 * (2 ^ P.m * lanePackQ (2 ^ P.m)) := by
    cases ℓ
    · let e3 : {x : P.Piece × Fin 2 // P.layoutHost S false (Sum.inr (Sum.inr x)) = p} ≃
          {γ : P.Piece // P.roleHost false γ 0 = p} ⊕
          {γ : P.Piece // P.roleHost false γ 3 = p} :=
        { toFun := fun x => if hk : x.1.2 = 0 then
            Sum.inl ⟨x.1.1, by
              have hx := x.2
              change (if x.1.2 = 0 then P.bundleA x.1.1.1 else P.hostD S false x.1.1) = p at hx
              rw [if_pos hk] at hx
              exact hx⟩
          else
            Sum.inr ⟨x.1.1, by
              have hx := x.2
              change (if x.1.2 = 0 then P.bundleA x.1.1.1 else P.hostD S false x.1.1) = p at hx
              rw [if_neg hk, P.hostD_eq] at hx
              exact hx⟩
          invFun := Sum.elim
            (fun γ => ⟨(γ.1, 0), γ.2⟩)
            (fun γ => ⟨(γ.1, 1), by
              change (if (1 : Fin 2) = 0 then P.bundleA γ.1.1 else P.hostD S false γ.1) = p
              rw [if_neg (by decide : (1 : Fin 2) ≠ 0), P.hostD_eq]
              exact γ.2⟩)
          left_inv := fun ⟨⟨γ, k⟩, hk⟩ => by fin_cases k <;> rfl
          right_inv := fun y => by
            rcases y with γ | γ
            · simp
            · simp }
      rw [Fintype.card_congr e3, Fintype.card_sum, h3_slot 0, h3_slot 3]
      omega
    · let e3 : {x : P.Piece × Fin 2 // P.layoutHost S true (Sum.inr (Sum.inr x)) = p} ≃
          {γ : P.Piece // P.roleHost true γ 3 = p} ⊕
          {γ : P.Piece // P.roleHost true γ 1 = p} :=
        { toFun := fun x => if hk : x.1.2 = 0 then
            Sum.inl ⟨x.1.1, by
              have hx := x.2
              change (if x.1.2 = 0 then P.hostD S true x.1.1 else P.bundleB x.1.1.1) = p at hx
              rw [if_pos hk, P.hostD_eq] at hx
              exact hx⟩
          else
            Sum.inr ⟨x.1.1, by
              have hx := x.2
              change (if x.1.2 = 0 then P.hostD S true x.1.1 else P.bundleB x.1.1.1) = p at hx
              rw [if_neg hk] at hx
              exact hx⟩
          invFun := Sum.elim
            (fun γ => ⟨(γ.1, 0), by
              change (if (0 : Fin 2) = 0 then P.hostD S true γ.1 else P.bundleB γ.1.1) = p
              rw [if_pos rfl, P.hostD_eq]
              exact γ.2⟩)
            (fun γ => ⟨(γ.1, 1), γ.2⟩)
          left_inv := fun ⟨⟨γ, k⟩, hk⟩ => by fin_cases k <;> rfl
          right_inv := fun y => by
            rcases y with γ | γ
            · simp
            · simp }
      rw [Fintype.card_congr e3, Fintype.card_sum, h3_slot 3, h3_slot 1]
      omega
  let eAll : {u : P.Phase1Pos // P.layoutHost S ℓ u = p} ≃
      {x : P.NewPos // P.layoutHost S ℓ (Sum.inl x) = p} ⊕
      {w : G.Pos // P.layoutHost S ℓ (Sum.inr (Sum.inl w)) = p} ⊕
      {x : P.Piece × Fin 2 // P.layoutHost S ℓ (Sum.inr (Sum.inr x)) = p} :=
    { toFun := fun u => match u with
        | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, h⟩
        | ⟨Sum.inr (Sum.inl w), h⟩ => Sum.inr (Sum.inl ⟨w, h⟩)
        | ⟨Sum.inr (Sum.inr x), h⟩ => Sum.inr (Sum.inr ⟨x, h⟩)
      invFun := fun y => match y with
        | Sum.inl x => ⟨Sum.inl x.1, x.2⟩
        | Sum.inr (Sum.inl w) => ⟨Sum.inr (Sum.inl w.1), w.2⟩
        | Sum.inr (Sum.inr x) => ⟨Sum.inr (Sum.inr x.1), x.2⟩
      left_inv := fun u => by rcases u with ⟨x | w | x, _⟩ <;> rfl
      right_inv := fun y => by rcases y with x | w | x <;> rfl }
  rw [Fintype.card_congr eAll, Fintype.card_sum, Fintype.card_sum]
  unfold packF6
  omega

private theorem cdOld_inj {G : LaneBaseGraph} (P : LanePackSetup G) :
    Function.Injective P.cdOld := by
  intro γ₁ γ₂ h
  have h1 := P.cdArc_inj h
  rcases γ₁ with ⟨β₁, q₁⟩
  rcases γ₂ with ⟨β₂, q₂⟩
  simp only [Sigma.mk.injEq] at h1
  obtain ⟨hb, hq⟩ := h1
  subst hb
  have hq' : q₁ = q₂ := (P.pieceCD β₁).injective (eq_of_heq hq)
  subst hq'
  rfl

private theorem card_piece_cOld_le {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos) :
    Fintype.card {γ : P.Piece // P.cOld γ = w} ≤ 2 * 2 ^ P.m := by
  classical
  have hcard : Fintype.card ({e : G.Arc // G.arcSrc e = w} ⊕ {e : G.Arc // G.arcDst e = w}) =
      2 * 2 ^ P.m := by
    rw [Fintype.card_sum, card_arcSrc_eq, card_arcDst_eq, P.hd]
    omega
  rw [← hcard]
  let inj : {γ : P.Piece // P.cOld γ = w} →
      {e : G.Arc // G.arcSrc e = w} ⊕ {e : G.Arc // G.arcDst e = w} := fun γ =>
    if h : P.thick (G.arcSrc (P.cdOld γ.1)) then
      Sum.inr ⟨P.cdOld γ.1, by
        have hc := γ.2
        unfold LanePackSetup.cOld at hc
        rwa [if_pos h] at hc⟩
    else
      Sum.inl ⟨P.cdOld γ.1, by
        have hc := γ.2
        unfold LanePackSetup.cOld at hc
        rwa [if_neg h] at hc⟩
  refine Fintype.card_le_of_injective inj fun γ₁ γ₂ h => ?_
  apply Subtype.ext
  apply cdOld_inj P
  by_cases h1 : P.thick (G.arcSrc (P.cdOld γ₁.1)) <;>
    by_cases h2 : P.thick (G.arcSrc (P.cdOld γ₂.1))
  · dsimp only [inj] at h
    rw [dif_pos h1, dif_pos h2] at h
    exact congrArg Subtype.val (Sum.inr_injective h)
  · dsimp only [inj] at h
    rw [dif_pos h1, dif_neg h2] at h
    cases h
  · dsimp only [inj] at h
    rw [dif_neg h1, dif_pos h2] at h
    cases h
  · dsimp only [inj] at h
    rw [dif_neg h1, dif_neg h2] at h
    exact congrArg Subtype.val (Sum.inl_injective h)

private theorem card_piece_dOld_le {G : LaneBaseGraph} (P : LanePackSetup G) (w : G.Pos) :
    Fintype.card {γ : P.Piece // P.dOld γ = w} ≤ 2 * 2 ^ P.m := by
  classical
  have hcard : Fintype.card ({e : G.Arc // G.arcSrc e = w} ⊕ {e : G.Arc // G.arcDst e = w}) =
      2 * 2 ^ P.m := by
    rw [Fintype.card_sum, card_arcSrc_eq, card_arcDst_eq, P.hd]
    omega
  rw [← hcard]
  let inj : {γ : P.Piece // P.dOld γ = w} →
      {e : G.Arc // G.arcSrc e = w} ⊕ {e : G.Arc // G.arcDst e = w} := fun γ =>
    if h : P.thick (G.arcSrc (P.cdOld γ.1)) then
      Sum.inl ⟨P.cdOld γ.1, by
        have hd := γ.2
        unfold LanePackSetup.dOld at hd
        rwa [if_pos h] at hd⟩
    else
      Sum.inr ⟨P.cdOld γ.1, by
        have hd := γ.2
        unfold LanePackSetup.dOld at hd
        rwa [if_neg h] at hd⟩
  refine Fintype.card_le_of_injective inj fun γ₁ γ₂ h => ?_
  apply Subtype.ext
  apply cdOld_inj P
  by_cases h1 : P.thick (G.arcSrc (P.cdOld γ₁.1)) <;>
    by_cases h2 : P.thick (G.arcSrc (P.cdOld γ₂.1))
  · dsimp only [inj] at h
    rw [dif_pos h1, dif_pos h2] at h
    exact congrArg Subtype.val (Sum.inl_injective h)
  · dsimp only [inj] at h
    rw [dif_pos h1, dif_neg h2] at h
    cases h
  · dsimp only [inj] at h
    rw [dif_neg h1, dif_pos h2] at h
    cases h
  · dsimp only [inj] at h
    rw [dif_neg h1, dif_neg h2] at h
    exact congrArg Subtype.val (Sum.inr_injective h)

open Classical in
private theorem card_piece_packSite_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (u : P.Phase1Pos) (s : Fin 6) :
    Fintype.card {γ : P.Piece // P.packSite S γ s = u} ≤ packSiteBound P.m := by
  have h1 : 1 ≤ packSiteBound P.m := by
    refine le_trans ?_ (le_max_right _ _)
    rw [lanePackBigK_eq]
    have hp : 1 ≤ (2 ^ P.m) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have hq : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow
    nlinarith
  fin_cases s <;> dsimp only
  · refine le_trans ?_ (le_max_left _ _)
    rcases u with p | w | x
    · let e : {γ : P.Piece // P.packSite S γ 0 = Sum.inl p} ≃
          {β : P.Bundle // P.bundleA β = p} × Fin (lanePackQ (2 ^ P.m)) :=
        { toFun := fun γ => (⟨γ.1.1, Sum.inl_injective γ.2⟩, γ.1.2)
          invFun := fun y => ⟨(y.1.1, y.2), congrArg Sum.inl y.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine (Fintype.card_congr e).trans_le ?_
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_fintype_le (card_bundleA_fiber_le P p))
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun γ => Sum.inl_ne_inr γ.2⟩).trans_le (Nat.zero_le _)
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun γ => Sum.inl_ne_inr γ.2⟩).trans_le (Nat.zero_le _)
  · refine le_trans ?_ (le_max_left _ _)
    rcases u with p | w | x
    · let e : {γ : P.Piece // P.packSite S γ 1 = Sum.inl p} ≃
          {β : P.Bundle // P.bundleB β = p} × Fin (lanePackQ (2 ^ P.m)) :=
        { toFun := fun γ => (⟨γ.1.1, Sum.inl_injective γ.2⟩, γ.1.2)
          invFun := fun y => ⟨(y.1.1, y.2), congrArg Sum.inl y.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine (Fintype.card_congr e).trans_le ?_
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_fintype_le (card_bundleB_fiber_le P p))
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun γ => Sum.inl_ne_inr γ.2⟩).trans_le (Nat.zero_le _)
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun γ => Sum.inl_ne_inr γ.2⟩).trans_le (Nat.zero_le _)
  · refine le_trans ?_ (le_max_right _ _)
    let inj : {γ : P.Piece // P.packSite S γ 2 = u} →
        Σ w : {w : G.Pos // P.phase1Map w = u}, {γ : P.Piece // P.cOld γ = w.1} :=
      fun γ => ⟨⟨P.cOld γ.1, (P.packSite_two S γ.1).symm.trans γ.2⟩, ⟨γ.1, rfl⟩⟩
    have hinj : Function.Injective inj := fun _ _ h =>
      Subtype.ext (congrArg (fun p => p.2.1) h)
    refine (Fintype.card_le_of_injective inj hinj).trans ?_
    calc Fintype.card
            (Σ w : {w : G.Pos // P.phase1Map w = u}, {γ : P.Piece // P.cOld γ = w.1})
        = ∑ w : {w : G.Pos // P.phase1Map w = u},
            Fintype.card {γ : P.Piece // P.cOld γ = w.1} := Fintype.card_sigma
      _ ≤ ∑ _w : {w : G.Pos // P.phase1Map w = u}, 2 * 2 ^ P.m :=
          Finset.sum_le_sum fun w _ => card_fintype_le (card_piece_cOld_le P w.1)
      _ = Fintype.card {w : G.Pos // P.phase1Map w = u} * (2 * 2 ^ P.m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ lanePackBigK (2 ^ P.m) * (2 * 2 ^ P.m) :=
          Nat.mul_le_mul_right _ (card_fintype_le (card_phase1Map_fiber_le P u))
  · refine le_trans ?_ (le_max_right _ _)
    let inj : {γ : P.Piece // P.packSite S γ 3 = u} →
        Σ w : {w : G.Pos // P.phase1Map w = u}, {γ : P.Piece // P.dOld γ = w.1} :=
      fun γ => ⟨⟨P.dOld γ.1, (P.packSite_three S γ.1).symm.trans γ.2⟩, ⟨γ.1, rfl⟩⟩
    have hinj : Function.Injective inj := fun _ _ h =>
      Subtype.ext (congrArg (fun p => p.2.1) h)
    refine (Fintype.card_le_of_injective inj hinj).trans ?_
    calc Fintype.card
            (Σ w : {w : G.Pos // P.phase1Map w = u}, {γ : P.Piece // P.dOld γ = w.1})
        = ∑ w : {w : G.Pos // P.phase1Map w = u},
            Fintype.card {γ : P.Piece // P.dOld γ = w.1} := Fintype.card_sigma
      _ ≤ ∑ _w : {w : G.Pos // P.phase1Map w = u}, 2 * 2 ^ P.m :=
          Finset.sum_le_sum fun w _ => card_fintype_le (card_piece_dOld_le P w.1)
      _ = Fintype.card {w : G.Pos // P.phase1Map w = u} * (2 * 2 ^ P.m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ lanePackBigK (2 ^ P.m) * (2 * 2 ^ P.m) :=
          Nat.mul_le_mul_right _ (card_fintype_le (card_phase1Map_fiber_le P u))
  · refine le_trans (Fintype.card_le_one_iff.mpr fun γ₁ γ₂ => ?_) h1
    exact Subtype.ext (congrArg Prod.fst
      (Sum.inr_injective (Sum.inr_injective (γ₁.2.trans γ₂.2.symm))))
  · refine le_trans (Fintype.card_le_one_iff.mpr fun γ₁ γ₂ => ?_) h1
    exact Subtype.ext (congrArg Prod.fst
      (Sum.inr_injective (Sum.inr_injective (γ₁.2.trans γ₂.2.symm))))

open Classical in
private theorem card_sigma_packSite_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) {J : Type} [Fintype J] (f : J → Fin 6) (u : P.Phase1Pos) :
    Fintype.card {p : (Σ _ : P.Piece, J) // P.packSite S p.1 (f p.2) = u} ≤
      Fintype.card J * packSiteBound P.m := by
  let e : {p : (Σ _ : P.Piece, J) // P.packSite S p.1 (f p.2) = u} ≃
      Σ j : J, {γ : P.Piece // P.packSite S γ (f j) = u} :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun y => ⟨⟨y.2.1, y.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc ∑ j : J, Fintype.card {γ : P.Piece // P.packSite S γ (f j) = u}
      ≤ ∑ _j : J, packSiteBound P.m :=
        Finset.sum_le_sum fun j _ => card_fintype_le (card_piece_packSite_le P S u (f j))
    _ = Fintype.card J * packSiteBound P.m := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

open Classical in
private theorem card_phase3a_src_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (u : P.Phase1Pos) :
    Fintype.card {e : P.Phase3Arc S // (P.phase2 S).shape.src (P.pieceGroup S e) = u} ≤
      2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
  let eSum : {e : P.Phase3Arc S // (P.phase2 S).shape.src (P.pieceGroup S e) = u} ≃
      {pq : P.Piece // (P.phase2 S).src (Sum.inl pq.1) = u} ⊕
      {e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} // (P.phase1 S).src e.1 = u} :=
    { toFun := fun e => match e with
        | ⟨Sum.inl pq, h⟩ => Sum.inl ⟨pq, h⟩
        | ⟨Sum.inr e', h⟩ => Sum.inr ⟨e', h⟩
      invFun := Sum.elim (fun pq => ⟨Sum.inl pq.1, pq.2⟩) (fun e' => ⟨Sum.inr e'.1, e'.2⟩)
      left_inv := fun ⟨e, _⟩ => by cases e <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [Fintype.card_congr eSum, Fintype.card_sum]
  refine Nat.add_le_add ?_ ?_
  · rcases u with p | w | x
    · let eA : {pq : P.Piece // (P.phase2 S).src (Sum.inl pq.1) = Sum.inl p} ≃
          {β : P.Bundle // P.bundleA β = p} × Fin (lanePackQ (2 ^ P.m)) :=
        { toFun := fun pq => (⟨pq.1.1, Sum.inl_injective pq.2⟩, pq.1.2)
          invFun := fun y => ⟨(y.1.1, y.2), congrArg Sum.inl y.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eA, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_fintype_le (card_bundleA_fiber_le P p))
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun pq => Sum.inl_ne_inr pq.2⟩).trans_le (Nat.zero_le _)
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun pq => Sum.inl_ne_inr pq.2⟩).trans_le (Nat.zero_le _)
  · let inj2 : {e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} // (P.phase1 S).src e.1 = u} →
        {e : G.Arc // P.phase1Map (G.arcSrc e) = u} := fun e =>
      ⟨e.1.1.1, by
        have he := e.2
        change P.phase1Map (G.arcSrc e.1.1.1) = u at he
        exact he⟩
    refine (Fintype.card_le_of_injective inj2 fun e₁ e₂ h => ?_).trans
      (card_fintype_le (card_arc_phase1Map_src_le P u))
    dsimp only [inj2] at h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Subtype.ext h'))

open Classical in
private theorem card_phase3a_dst_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (u : P.Phase1Pos) :
    Fintype.card {e : P.Phase3Arc S // (P.phase2 S).shape.dst (P.pieceGroup S e) = u} ≤
      2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
  let eSum : {e : P.Phase3Arc S // (P.phase2 S).shape.dst (P.pieceGroup S e) = u} ≃
      {pq : P.Piece // (P.phase2 S).dst (Sum.inl pq.1) = u} ⊕
      {e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} // (P.phase1 S).dst e.1 = u} :=
    { toFun := fun e => match e with
        | ⟨Sum.inl pq, h⟩ => Sum.inl ⟨pq, h⟩
        | ⟨Sum.inr e', h⟩ => Sum.inr ⟨e', h⟩
      invFun := Sum.elim (fun pq => ⟨Sum.inl pq.1, pq.2⟩) (fun e' => ⟨Sum.inr e'.1, e'.2⟩)
      left_inv := fun ⟨e, _⟩ => by cases e <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [Fintype.card_congr eSum, Fintype.card_sum]
  refine Nat.add_le_add ?_ ?_
  · rcases u with p | w | x
    · let eB : {pq : P.Piece // (P.phase2 S).dst (Sum.inl pq.1) = Sum.inl p} ≃
          {β : P.Bundle // P.bundleB β = p} × Fin (lanePackQ (2 ^ P.m)) :=
        { toFun := fun pq => (⟨pq.1.1, Sum.inl_injective pq.2⟩, pq.1.2)
          invFun := fun y => ⟨(y.1.1, y.2), congrArg Sum.inl y.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_fintype_le (card_bundleB_fiber_le P p))
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun pq => Sum.inl_ne_inr pq.2⟩).trans_le (Nat.zero_le _)
    · exact (Fintype.card_eq_zero_iff.mpr ⟨fun pq => Sum.inl_ne_inr pq.2⟩).trans_le (Nat.zero_le _)
  · let inj2 : {e : {e : (P.phase1 S).Arc // ¬ P.thickThick e.1} // (P.phase1 S).dst e.1 = u} →
        {e : G.Arc // P.phase1Map (G.arcDst e) = u} := fun e =>
      ⟨e.1.1.1, by
        have he := e.2
        change P.phase1Map (G.arcDst e.1.1.1) = u at he
        exact he⟩
    refine (Fintype.card_le_of_injective inj2 fun e₁ e₂ h => ?_).trans
      (card_fintype_le (card_arc_phase1Map_dst_le P u))
    dsimp only [inj2] at h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Subtype.ext h'))

private theorem clog_two_mul_three_le (W : ℕ) :
    Nat.clog 2 (2 * W + 3) + 2 ≤ 2 * (Nat.clog 2 (W + 2) + 2) := by
  have hpow : 2 * W + 3 ≤ 2 ^ (Nat.clog 2 (W + 2) + 1) := by
    have h1 : W + 2 ≤ 2 ^ Nat.clog 2 (W + 2) := Nat.le_pow_clog (by norm_num) (W + 2)
    rw [pow_succ']
    omega
  have hlog : Nat.clog 2 (2 * W + 3) ≤ Nat.clog 2 (W + 2) + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).2 hpow
  omega

private theorem pieceDem_maxDem_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (γ : P.Piece) :
    maxDem six_site_net (P.pieceDem S γ) ≤ 2 * W + 1 := by
  unfold maxDem
  refine Finset.sup_le fun i _ => ?_
  fin_cases i
  · exact P.pieceDem_zero_le S hW γ
  · exact (P.pieceDem_one_le S hW γ).trans (by omega)

/-! ### Per-move `WiredBound` lemmas for `packSymLoc1..9` -/

private theorem packSymLoc1_bound {G : LaneBaseGraph} (P : LanePackSetup G) (Csym : ℕ)
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc1 S hlt) (lanePackBigK (2 ^ P.m)) (2 * 2 ^ P.m) 0 0 Csym
      (lanePackBigK (2 ^ P.m) * 2 ^ P.m * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2))) 0 where
  fiber_le u := card_phase1Map_fiber_le P u
  μ_len_le u v := by
    let sh1 := (laneShape G S.b).mergeShape P.phase1Map
    let u' : sh1.Pos := u
    let v' : { v // ((laneShape G S.b).mergeLocal P.phase1Map).π v = u' } := v
    change ((SymWiredLocalData.merge (laneShape G S.b) P.phase1Map hlt).μ u' v').length ≤ _
    rw [SymWiredLocalData.merge_μ_length]
    change Fintype.card {e : G.Arc // G.arcSrc e = v'.1} +
        Fintype.card {e : G.Arc // G.arcDst e = v'.1} ≤ _
    rw [card_arcSrc_eq, card_arcDst_eq, P.hd]
    omega
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le u := by
    classical
    let T := (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
    have hT1 : 1 ≤ Nat.clog 2 (W + 2) + 2 := by omega
    have hWT : W ≤ T := by
      have h1 : W + 1 ≤ (W + 1) ^ 2 := Nat.le_self_pow (by decide) _
      calc W ≤ (W + 1) ^ 2 * 1 := by omega
        _ ≤ T := Nat.mul_le_mul_left _ hT1
    change SymWiredLocalData.mergeTau (laneShape G S.b) P.phase1Map u + 0 ≤ _
    rw [add_zero]
    unfold SymWiredLocalData.mergeTau
    calc ∑ e : SymWiredLocalData.MergeHostArc (laneShape G S.b) P.phase1Map u, S.b e.1.1
        ≤ ∑ _e : SymWiredLocalData.MergeHostArc (laneShape G S.b) P.phase1Map u, T :=
          Finset.sum_le_sum fun e _ => (hW e.1.1).trans hWT
      _ = Fintype.card (SymWiredLocalData.MergeHostArc (laneShape G S.b) P.phase1Map u) * T := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ lanePackBigK (2 ^ P.m) * 2 ^ P.m * T := by
          refine Nat.mul_le_mul_right _ ?_
          let inj : SymWiredLocalData.MergeHostArc (laneShape G S.b) P.phase1Map u →
              {e : G.Arc // P.phase1Map (G.arcSrc e) = u} := fun e => ⟨e.1.1, e.2⟩
          refine (Fintype.card_le_of_injective inj fun a b h => ?_).trans
            (card_fintype_le (card_arc_phase1Map_src_le P u))
          dsimp only [inj] at h
          have h' := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext h')
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc2_bound {G : LaneBaseGraph} (P : LanePackSetup G) (Csym : ℕ)
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc2 S hlt) 1 (2 * lanePackBigK (2 ^ P.m) * 2 ^ P.m) 0 0 Csym 0 0 where
  fiber_le u := le_of_eq (card_fiber_equiv (Equiv.refl P.Phase1Pos) u)
  μ_len_le u v := by
    classical
    refine (SymWiredLocalData.coarsen_μ_length (P.phase1 S).shape (P.bundleGroup S)
      (P.phase2Src S) (P.phase2Dst S) (P.phase2_src_compat S) (P.phase2_dst_compat S)
      _ (fun _ => rfl) hlt u v).le.trans ?_
    let injS : {e : (P.phase1 S).shape.Arc // (P.phase1 S).shape.src e = u} →
        {e : G.Arc // P.phase1Map (G.arcSrc e) = u} := fun e =>
      ⟨e.1.1, by have he := e.2; change P.phase1Map (G.arcSrc e.1.1) = u at he; exact he⟩
    let injD : {e : (P.phase1 S).shape.Arc // (P.phase1 S).shape.dst e = u} →
        {e : G.Arc // P.phase1Map (G.arcDst e) = u} := fun e =>
      ⟨e.1.1, by have he := e.2; change P.phase1Map (G.arcDst e.1.1) = u at he; exact he⟩
    have hs : Fintype.card {e : (P.phase1 S).shape.Arc // (P.phase1 S).shape.src e = u} ≤
        lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
      refine (Fintype.card_le_of_injective injS fun a b h => ?_).trans
        (card_fintype_le (card_arc_phase1Map_src_le P u))
      dsimp only [injS] at h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    have ht : Fintype.card {e : (P.phase1 S).shape.Arc // (P.phase1 S).shape.dst e = u} ≤
        lanePackBigK (2 ^ P.m) * 2 ^ P.m := by
      refine (Fintype.card_le_of_injective injD fun a b h => ?_).trans
        (card_fintype_le (card_arc_phase1Map_dst_le P u))
      dsimp only [injD] at h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    exact (Nat.add_le_add hs ht).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc3_bound {G : LaneBaseGraph} (P : LanePackSetup G) (Csym : ℕ)
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc3 S hlt) 1
      (2 * (2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m))
      0 0 Csym 0 0 where
  fiber_le u := le_of_eq (card_fiber_equiv (Equiv.refl P.Phase1Pos) u)
  μ_len_le u v := by
    refine (SymWiredLocalData.refine_μ_length (P.phase2 S).shape (P.pieceGroup S)
      (P.pieceWidth S) (P.phase3a_hsum S) hlt u v).le.trans ?_
    exact (Nat.add_le_add (card_fintype_le (card_phase3a_src_le P S u))
      (card_fintype_le (card_phase3a_dst_le P S u))).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc4_bound {G : LaneBaseGraph} (P : LanePackSetup G) (Csym : ℕ)
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc4 S hlt) 1
      (2 * (2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m))
      0 0 Csym 0 0 where
  fiber_le u := le_of_eq (card_fiber_equiv (Equiv.refl P.Phase1Pos) u)
  μ_len_le u v := by
    refine (@SymWiredLocalData.flip_μ_length lib trie (P.phase3a S).shape (P.cdRev S)
      (P.decCdRev S) hlt u v).le.trans ?_
    exact (Nat.add_le_add (card_fintype_le (card_phase3a_src_le P S u))
      (card_fintype_le (card_phase3a_dst_le P S u))).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private lemma phase3b_src_pos {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : P.Phase3Arc S) (h : P.cdRev S e) :
    (P.phase3b S).shape.src e = (P.phase3a S).shape.dst e := by
  change (if P.cdRev S e then (P.phase3a S).shape.dst e else (P.phase3a S).shape.src e) = _
  exact if_pos h

private lemma phase3b_src_neg {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : P.Phase3Arc S) (h : ¬ P.cdRev S e) :
    (P.phase3b S).shape.src e = (P.phase3a S).shape.src e := by
  change (if P.cdRev S e then (P.phase3a S).shape.dst e else (P.phase3a S).shape.src e) = _
  exact if_neg h

private lemma phase3b_dst_pos {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : P.Phase3Arc S) (h : P.cdRev S e) :
    (P.phase3b S).shape.dst e = (P.phase3a S).shape.src e := by
  change (if P.cdRev S e then (P.phase3a S).shape.src e else (P.phase3a S).shape.dst e) = _
  exact if_pos h

private lemma phase3b_dst_neg {G : LaneBaseGraph} (P : LanePackSetup G) (S : LaneState G)
    (e : P.Phase3Arc S) (h : ¬ P.cdRev S e) :
    (P.phase3b S).shape.dst e = (P.phase3a S).shape.dst e := by
  change (if P.cdRev S e then (P.phase3a S).shape.src e else (P.phase3a S).shape.dst e) = _
  exact if_neg h

open Classical in
private lemma card_sum_swap_le {E V : Type} (p : E → Prop) (src1 dst1 src2 dst2 : E → V) (u : V)
    [Fintype {e : E // src1 e = u}] [Fintype {e : E // dst1 e = u}]
    [Fintype {e : E // src2 e = u}] [Fintype {e : E // dst2 e = u}]
    (h1 : ∀ e, p e → src1 e = dst2 e) (h2 : ∀ e, ¬ p e → src1 e = src2 e)
    (h3 : ∀ e, p e → dst1 e = src2 e) (h4 : ∀ e, ¬ p e → dst1 e = dst2 e) :
    Fintype.card {e : E // src1 e = u} + Fintype.card {e : E // dst1 e = u} ≤
      Fintype.card {e : E // src2 e = u} + Fintype.card {e : E // dst2 e = u} := by
  let eSwap :
      {e : E // src1 e = u} ⊕ {e : E // dst1 e = u} ≃
      {e : E // src2 e = u} ⊕ {e : E // dst2 e = u} :=
    { toFun := Sum.elim
        (fun e => if h : p e.1 then
          Sum.inr ⟨e.1, (h1 e.1 h).symm.trans e.2⟩
        else
          Sum.inl ⟨e.1, (h2 e.1 h).symm.trans e.2⟩)
        (fun e => if h : p e.1 then
          Sum.inl ⟨e.1, (h3 e.1 h).symm.trans e.2⟩
        else
          Sum.inr ⟨e.1, (h4 e.1 h).symm.trans e.2⟩)
      invFun := Sum.elim
        (fun e => if h : p e.1 then
          Sum.inr ⟨e.1, (h3 e.1 h).trans e.2⟩
        else
          Sum.inl ⟨e.1, (h2 e.1 h).trans e.2⟩)
        (fun e => if h : p e.1 then
          Sum.inl ⟨e.1, (h1 e.1 h).trans e.2⟩
        else
          Sum.inr ⟨e.1, (h4 e.1 h).trans e.2⟩)
      left_inv := fun x => by
        rcases x with e | e <;> by_cases h : p e.1
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_pos h]
        · simp only [Sum.elim_inl, dif_neg h]
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_pos h]
        · simp only [Sum.elim_inr, dif_neg h]
      right_inv := fun x => by
        rcases x with e | e <;> by_cases h : p e.1
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_pos h]
        · simp only [Sum.elim_inl, dif_neg h]
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_pos h]
        · simp only [Sum.elim_inr, dif_neg h] }
  rw [← Fintype.card_sum]
  exact le_trans (Fintype.card_congr eSwap).le (by rw [Fintype.card_sum])

open Classical in
private theorem card_phase3b_sum_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (S : LaneState G) (u : P.Phase1Pos) :
    Fintype.card {e : (P.phase3b S).shape.Arc // (P.phase3b S).shape.src e = u} +
      Fintype.card {e : (P.phase3b S).shape.Arc // (P.phase3b S).shape.dst e = u} ≤
      2 * (2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m) := by
  let src1 : P.Phase3Arc S → P.Phase1Pos := (P.phase3b S).shape.src
  let dst1 : P.Phase3Arc S → P.Phase1Pos := (P.phase3b S).shape.dst
  let src2 : P.Phase3Arc S → P.Phase1Pos := (P.phase3a S).shape.src
  let dst2 : P.Phase3Arc S → P.Phase1Pos := (P.phase3a S).shape.dst
  have hSwap := card_sum_swap_le (P.cdRev S) src1 dst1 src2 dst2 u
    (fun e h => phase3b_src_pos P S e h)
    (fun e h => phase3b_src_neg P S e h)
    (fun e h => phase3b_dst_pos P S e h)
    (fun e h => phase3b_dst_neg P S e h)
  let inj3s : {e : P.Phase3Arc S // src2 e = u} →
      {e : P.Phase3Arc S // (P.phase2 S).shape.src (P.pieceGroup S e) = u} :=
    fun e => ⟨e.1, e.2⟩
  let inj3d : {e : P.Phase3Arc S // dst2 e = u} →
      {e : P.Phase3Arc S // (P.phase2 S).shape.dst (P.pieceGroup S e) = u} :=
    fun e => ⟨e.1, e.2⟩
  have hs : Fintype.card {e : P.Phase3Arc S // src2 e = u} ≤
      2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m :=
    (Fintype.card_le_of_injective inj3s fun _ _ h => Subtype.ext (congrArg Subtype.val h)).trans
      (card_phase3a_src_le P S u)
  have ht : Fintype.card {e : P.Phase3Arc S // dst2 e = u} ≤
      2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m :=
    (Fintype.card_le_of_injective inj3d fun _ _ h => Subtype.ext (congrArg Subtype.val h)).trans
      (card_phase3a_dst_le P S u)
  let e3bS : {e : (P.phase3b S).shape.Arc // (P.phase3b S).shape.src e = u} ≃
      {e : P.Phase3Arc S // src1 e = u} := Equiv.refl _
  let e3bD : {e : (P.phase3b S).shape.Arc // (P.phase3b S).shape.dst e = u} ≃
      {e : P.Phase3Arc S // dst1 e = u} := Equiv.refl _
  refine (Nat.add_le_add (Fintype.card_congr e3bS).le (Fintype.card_congr e3bD).le).trans ?_
  have hBound := hSwap.trans (Nat.add_le_add hs ht)
  omega

private theorem packSymLoc5_μ_len_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie)
    (u : (P.phase3b S).shape.Pos)
    (v : {v // (P.packLoc5 (fun a => (Rs a).toOuterWireRealization) S ι).π v = u}) :
    ((P.packSymLoc5 S Rs ι hlt).μ u v).length ≤
      2 * (2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m) := by
  classical
  refine (SymWiredLocalData.substFamily_μ_length (fun γ => Rs (P.pieceDem S γ))
    (P.phase3b S).shape (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy
    ι hlt u v).le.trans ?_
  refine (congrArg₂ (· + ·) (Fintype.card_congr (Equiv.refl _))
    (Fintype.card_congr (Equiv.refl _))).trans_le ?_
  exact card_phase3b_sum_le P S u

private theorem packSymLoc5_pK_ops_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie)
    (u : (P.phase3b S).shape.Pos) :
    ((P.packSymLoc5 S Rs ι hlt).pK u).ops.length ≤
      6 * packSiteBound P.m * (Csym * (1 + 21 * Csym)) := by
  classical
  refine (SymWiredLocalData.substFamily_ops_le (fun γ => Rs (P.pieceDem S γ))
    (P.phase3b S).shape (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy
    ι hlt u).trans ?_
  have hI : Fintype.card (six_site_net).I = 2 := Fintype.card_fin 2
  have hE : Fintype.card (six_site_net).E = 8 := Fintype.card_fin 8
  have hterm : ∀ v : {v : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).V //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site v = u},
      Csym * (1 + Csym * (2 * (Fintype.card (six_site_net).I +
          Fintype.card (six_site_net).E) + 1)) ≤ Csym * (1 + 21 * Csym) := fun _ => by
    rw [hI, hE]
    exact Nat.le_of_eq (by ring)
  refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let injV : {v : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).V //
        (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site v = u} →
      {p : (Σ _ : P.Piece, Fin 6) // P.packSite S p.1 (id p.2) = u} :=
    fun v => ⟨⟨v.1.1, v.1.2⟩, v.2⟩
  refine Nat.mul_le_mul_right _ ((Fintype.card_le_of_injective injV fun a b h => ?_).trans
    ((card_sigma_packSite_le P S id u).trans (by rw [Fintype.card_fin])))
  dsimp only [injV] at h
  have h1 : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
  have h2 : a.1.2 = b.1.2 := congrArg (fun x => x.1.2) h
  exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))

private theorem packSymLoc5_hid_τ_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie)
    (u : (P.phase3b S).shape.Pos) :
    (P.packSymLoc5 S Rs ι hlt).τ u ≤
      8 * packSiteBound P.m * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by
  classical
  let T := (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
  have hT1 : 1 ≤ Nat.clog 2 (W + 2) + 2 := by omega
  have hWT : W + 1 ≤ T := by
    have h1 : W + 1 ≤ (W + 1) ^ 2 := Nat.le_self_pow (by decide) _
    calc W + 1 ≤ (W + 1) ^ 2 * 1 := by omega
      _ ≤ T := Nat.mul_le_mul_left _ hT1
  have hdem_le : ∀ (γ : P.Piece) (i : Fin 2), P.pieceDem S γ i ≤ 2 * T := fun γ i => by
    fin_cases i
    · exact (P.pieceDem_zero_le S hW γ).trans (by omega)
    · exact (P.pieceDem_one_le S hW γ).trans (by omega)
  have hI : Fintype.card six_site_net.I = 2 := Fintype.card_fin 2
  have hτ1 :
      (∑ i : {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demSrc i) =
            u},
        P.pieceDem S i.1.1 i.1.2) ≤ 4 * packSiteBound P.m * T := by
    refine (Finset.sum_le_sum fun i _ => hdem_le i.1.1 i.1.2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    let injI : {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demSrc i) =
            u} →
        {p : (Σ _ : P.Piece, Fin 2) // P.packSite S p.1 (six_site_net.demSrc p.2) = u} :=
      fun i => ⟨⟨i.1.1, i.1.2⟩, i.2⟩
    have hc : Fintype.card
        {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demSrc i) =
            u} ≤ 2 * packSiteBound P.m := by
      refine (Fintype.card_le_of_injective injI fun a b h => ?_).trans
        ((card_sigma_packSite_le P S six_site_net.demSrc u).trans (by rw [hI]))
      dsimp only [injI] at h
      have h1 : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
      have h2 : a.1.2 = b.1.2 := congrArg (fun x => x.1.2) h
      exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))
    exact (Nat.mul_le_mul_right (2 * T) hc).trans_eq (by ring)
  have hτ2 :
      (∑ i : {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demDst i) =
            u},
        P.pieceDem S i.1.1 i.1.2) ≤ 4 * packSiteBound P.m * T := by
    refine (Finset.sum_le_sum fun i _ => hdem_le i.1.1 i.1.2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    let injI : {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demDst i) =
            u} →
        {p : (Σ _ : P.Piece, Fin 2) // P.packSite S p.1 (six_site_net.demDst p.2) = u} :=
      fun i => ⟨⟨i.1.1, i.1.2⟩, i.2⟩
    have hc : Fintype.card
        {i : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).I //
          (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site
            ((familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).demDst i) =
            u} ≤ 2 * packSiteBound P.m := by
      refine (Fintype.card_le_of_injective injI fun a b h => ?_).trans
        ((card_sigma_packSite_le P S six_site_net.demDst u).trans (by rw [hI]))
      dsimp only [injI] at h
      have h1 : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
      have h2 : a.1.2 = b.1.2 := congrArg (fun x => x.1.2) h
      exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))
    exact (Nat.mul_le_mul_right (2 * T) hc).trans_eq (by ring)
  refine (SymWiredLocalData.substFamily_τ_le (fun γ => Rs (P.pieceDem S γ))
    (P.phase3b S).shape (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy
    ι hlt u).trans ?_
  calc _ ≤ 4 * packSiteBound P.m * T + 4 * packSiteBound P.m * T := Nat.add_le_add hτ1 hτ2
    _ = 8 * packSiteBound P.m * T := by ring

private theorem packSymLoc5_hid_numHid_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie)
    (u : (P.phase3b S).shape.Pos) :
    ((P.packSymLoc5 S Rs ι hlt).pK u).numHid ≤
      48 * packSiteBound P.m * Csym * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by
  classical
  let T := (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
  have hnum_term : ∀ γ : P.Piece,
      Csym * (maxDem six_site_net (P.pieceDem S γ) + 1) ^ 2 *
        (Nat.clog 2 (maxDem six_site_net (P.pieceDem S γ) + 2) + 2) ≤ 8 * Csym * T := by
    intro γ
    have hm := pieceDem_maxDem_le P S hW γ
    have hc := clog_two_mul_three_le W
    have hsq : (maxDem six_site_net (P.pieceDem S γ) + 1) ^ 2 ≤ (2 * W + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcl : Nat.clog 2 (maxDem six_site_net (P.pieceDem S γ) + 2) + 2 ≤
        2 * (Nat.clog 2 (W + 2) + 2) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 2).trans hc
    calc Csym * (maxDem six_site_net (P.pieceDem S γ) + 1) ^ 2 *
          (Nat.clog 2 (maxDem six_site_net (P.pieceDem S γ) + 2) + 2)
        ≤ Csym * (2 * W + 2) ^ 2 * (2 * (Nat.clog 2 (W + 2) + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hcl
      _ = 8 * Csym * T := by dsimp only [T]; ring
  refine (SymWiredLocalData.substFamily_numHid_le (fun γ => Rs (P.pieceDem S γ))
    (P.phase3b S).shape (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy
    ι hlt u).trans ?_
  refine (Finset.sum_le_sum fun v _ => hnum_term v.1.1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let injV : {v : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).V //
        (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site v = u} →
      {p : (Σ _ : P.Piece, Fin 6) // P.packSite S p.1 (id p.2) = u} :=
    fun v => ⟨⟨v.1.1, v.1.2⟩, v.2⟩
  have hc : Fintype.card
      {v : (familyLocal fun γ => (Rs (P.pieceDem S γ)).toOuterWireRealization).V //
        (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy.site v = u} ≤
      6 * packSiteBound P.m := by
    refine (Fintype.card_le_of_injective injV fun a b h => ?_).trans
      ((card_sigma_packSite_le P S id u).trans (by rw [Fintype.card_fin]))
    dsimp only [injV] at h
    have h1 : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
    have h2 : a.1.2 = b.1.2 := congrArg (fun x => x.1.2) h
    exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))
  exact (Nat.mul_le_mul_right (8 * Csym * T) hc).trans_eq (by ring)

private theorem packSymLoc5_maxCount_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie)
    (u : (P.phase3b S).shape.Pos) :
    ((P.packSymLoc5 S Rs ι hlt).pK u).maxCount ≤
      8 * Csym * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by
  refine (SymWiredLocalData.substFamily_maxCount_le (fun γ => Rs (P.pieceDem S γ))
    (P.phase3b S).shape (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy
    ι hlt u (2 * W + 1) fun v => pieceDem_maxDem_le P S hW v.1.1).trans ?_
  have hc := clog_two_mul_three_le W
  have hsq : ((2 * W + 1) + 1) ^ 2 = 4 * (W + 1) ^ 2 := by ring
  rw [hsq]
  change Csym * (4 * (W + 1) ^ 2) * (Nat.clog 2 (2 * W + 3) + 2) ≤ _
  calc Csym * (4 * (W + 1) ^ 2) * (Nat.clog 2 (2 * W + 3) + 2)
      ≤ Csym * (4 * (W + 1) ^ 2) * (2 * (Nat.clog 2 (W + 2) + 2)) :=
        Nat.mul_le_mul_left _ hc
    _ = 8 * Csym * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by ring

private theorem packSymLoc5_bound {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc5 S Rs ι hlt) 1
      (2 * (2 ^ P.m * lanePackQ (2 ^ P.m) + lanePackBigK (2 ^ P.m) * 2 ^ P.m))
      1 (6 * packSiteBound P.m * (Csym * (1 + 21 * Csym))) Csym
      ((8 * packSiteBound P.m + 48 * packSiteBound P.m * Csym) *
        ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)))
      (8 * Csym * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2))) where
  fiber_le u := le_of_eq (SymWiredLocalData.substFamily_fiberCard
    (fun γ => Rs (P.pieceDem S γ)) (P.phase3b S).shape
    (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy ι u)
  μ_len_le u v := packSymLoc5_μ_len_le P S Rs ι hlt u v
  κ_len_le u := le_of_eq (SymWiredLocalData.substFamily_κ_length
    (fun γ => Rs (P.pieceDem S γ)) (P.phase3b S).shape
    (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy ι hlt u)
  pK_ops_le u := packSymLoc5_pK_ops_le P S Rs ι hlt u
  pK_argsLen_le u := SymWiredLocalData.substFamily_argsLen_le
    (fun γ => Rs (P.pieceDem S γ)) (P.phase3b S).shape
    (P.packPlacement (fun a => (Rs a).toOuterWireRealization) S).toDummy ι hlt u
  hid_le u := by
    have h1 := packSymLoc5_hid_τ_le P S hW Rs ι hlt u
    have h2 := packSymLoc5_hid_numHid_le P S hW Rs ι hlt u
    exact (Nat.add_le_add h1 h2).trans_eq (by ring)
  maxCount_le u := packSymLoc5_maxCount_le P S hW Rs ι hlt u

open Classical in
private theorem card_phase3_supArc_src_le {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : P.PackIdx R_fn S) (u : P.Phase1Pos) :
    Fintype.card {e : (P.phase3 R_fn S ι).shape.Arc //
        (P.phase3 R_fn S ι).shape.src e = u} ≤ 8 * packSiteBound P.m := by
  let inj : {e : (P.phase3 R_fn S ι).shape.Arc // (P.phase3 R_fn S ι).shape.src e = u} →
      {p : (Σ _ : P.Piece, Fin 8) // P.packSite S p.1 (six_site_net.supSrc p.2) = u} := fun e =>
    match e with
    | ⟨Sum.inl nd, _⟩ => (P.packPlacement_nonDem_elim R_fn S nd).elim
    | ⟨Sum.inr ⟨γ, t⟩, h⟩ => ⟨⟨γ, t⟩, h⟩
  refine (Fintype.card_le_of_injective inj fun a b h => ?_).trans ?_
  · rcases a with ⟨nda | ⟨γa, ta⟩, ha⟩
    · exact (P.packPlacement_nonDem_elim R_fn S nda).elim
    · rcases b with ⟨ndb | ⟨γb, tb⟩, hb⟩
      · exact (P.packPlacement_nonDem_elim R_fn S ndb).elim
      · dsimp only [inj] at h
        have h1 : γa = γb := congrArg (fun x => x.1.1) h
        have h2 : ta = tb := congrArg (fun x => x.1.2) h
        subst h1 h2
        rfl
  · have hE : Fintype.card six_site_net.E = 8 := Fintype.card_fin 8
    exact card_fintype_le
      ((card_sigma_packSite_le P S six_site_net.supSrc u).trans (by rw [hE]))

open Classical in
private theorem card_phase3_supArc_dst_le {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : P.PackIdx R_fn S) (u : P.Phase1Pos) :
    Fintype.card {e : (P.phase3 R_fn S ι).shape.Arc //
        (P.phase3 R_fn S ι).shape.dst e = u} ≤ 8 * packSiteBound P.m := by
  let inj : {e : (P.phase3 R_fn S ι).shape.Arc // (P.phase3 R_fn S ι).shape.dst e = u} →
      {p : (Σ _ : P.Piece, Fin 8) // P.packSite S p.1 (six_site_net.supDst p.2) = u} := fun e =>
    match e with
    | ⟨Sum.inl nd, _⟩ => (P.packPlacement_nonDem_elim R_fn S nd).elim
    | ⟨Sum.inr ⟨γ, t⟩, h⟩ => ⟨⟨γ, t⟩, h⟩
  refine (Fintype.card_le_of_injective inj fun a b h => ?_).trans ?_
  · rcases a with ⟨nda | ⟨γa, ta⟩, ha⟩
    · exact (P.packPlacement_nonDem_elim R_fn S nda).elim
    · rcases b with ⟨ndb | ⟨γb, tb⟩, hb⟩
      · exact (P.packPlacement_nonDem_elim R_fn S ndb).elim
      · dsimp only [inj] at h
        have h1 : γa = γb := congrArg (fun x => x.1.1) h
        have h2 : ta = tb := congrArg (fun x => x.1.2) h
        subst h1 h2
        rfl
  · have hE : Fintype.card six_site_net.E = 8 := Fintype.card_fin 8
    exact card_fintype_le
      ((card_sigma_packSite_le P S six_site_net.supDst u).trans (by rw [hE]))

open Classical in
private theorem card_layoutHost_mergeArc_le {G : LaneBaseGraph} (P : LanePackSetup G)
    (hc : P.RoleCounts) {C₀ : ℝ}
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) (ι : P.PackIdx R_fn S) (ℓ : Bool) (p : P.NewPos) :
    Fintype.card (SymWiredLocalData.MergeHostArc (P.phase3 R_fn S ι).shape
        (P.layoutHost S ℓ) p) ≤ 8 * 2 ^ P.m * lanePackQ (2 ^ P.m) := by
  let sh3 := (P.phase3 R_fn S ι).shape
  let inj : SymWiredLocalData.MergeHostArc sh3 (P.layoutHost S ℓ) p →
      Σ t : Fin 8, {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sSrc t) = p} := fun e =>
    match e with
    | ⟨⟨Sum.inl nd, _⟩, _⟩ => (P.packPlacement_nonDem_elim R_fn S nd).elim
    | ⟨⟨Sum.inr ⟨γ, t⟩, _⟩, hp⟩ => ⟨t, ⟨γ, by
        have hp' : P.layoutHost S ℓ (P.packSite S γ (six_site_net.supSrc t)) = p := hp
        have h6 : P.packSite S γ (six_site_net.supSrc t) =
            P.packSite S γ (LanePackSetup.sSrc t) :=
          congrArg (P.packSite S γ) (LanePackSetup.six_supSrc t)
        exact (P.layoutHost_packSite S ℓ γ (LanePackSetup.sSrc t)).symm.trans
          ((congrArg (P.layoutHost S ℓ) h6).symm.trans hp')⟩⟩
  refine (Fintype.card_le_of_injective inj fun a b h => ?_).trans ?_
  · rcases a with ⟨⟨nda | ⟨γa, ta⟩, _⟩, _⟩
    · exact (P.packPlacement_nonDem_elim R_fn S nda).elim
    · rcases b with ⟨⟨ndb | ⟨γb, tb⟩, _⟩, _⟩
      · exact (P.packPlacement_nonDem_elim R_fn S ndb).elim
      · dsimp only [inj] at h
        have ht : ta = tb := congrArg Sigma.fst h
        have hγ : γa = γb := congrArg (fun x => x.2.1) h
        subst ht hγ
        rfl
  · rw [Fintype.card_sigma]
    have hsum : ∑ t : Fin 8,
        Fintype.card {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sSrc t) = p} =
        ∑ _t : Fin 8, 2 ^ P.m * lanePackQ (2 ^ P.m) :=
      Finset.sum_congr rfl fun t _ =>
        card_fintype_eq (card_roleHost_piece_eq P hc ℓ (LanePackSetup.sSrc t) p)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)

private theorem packSymLoc6_μ_len_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie)
    (p : (P.phase4 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Pos)
    (v : {v // (P.packLoc6 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).π v = p}) :
    ((P.packSymLoc6 S Rs ι ℓ hlt).μ p v).length ≤ 16 * packSiteBound P.m := by
  classical
  let R_fn := fun a => (Rs a).toOuterWireRealization
  let sh3 := (P.phase3 R_fn S ι).shape
  let π3 : sh3.Pos → P.NewPos := P.layoutHost S ℓ
  let sh4 := sh3.mergeShape π3
  let p' : sh4.Pos := p
  let v' : {v // (sh3.mergeLocal π3).π v = p'} := v
  change ((SymWiredLocalData.merge sh3 π3 hlt).μ p' v').length ≤ _
  rw [SymWiredLocalData.merge_μ_length]
  let u : P.Phase1Pos := v'.1
  have hs := card_phase3_supArc_src_le P R_fn S ι u
  have ht := card_phase3_supArc_dst_le P R_fn S ι u
  exact (Nat.add_le_add (card_fintype_le hs) (card_fintype_le ht)).trans_eq (by ring)

private theorem phase3_arc_b_le {G : LaneBaseGraph} (P : LanePackSetup G) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (ι : P.PackIdx R_fn S)
    (e : (P.phase3 R_fn S ι).shape.Arc) :
    (P.phase3 R_fn S ι).shape.b e ≤ packWidthConst C₀ * (W + 1) := by
  rcases e with nd | ⟨γ, t⟩
  · exact (P.packPlacement_nonDem_elim R_fn S nd).elim
  · exact P.supply_width_le R_fn hC₀ S hW ι γ t

private theorem packSymLoc6_tau_le {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (R_fn : (a : Fin 2 → ℕ) → OuterWireRealization six_site_net a (63 / 32) C₀)
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W) (ι : P.PackIdx R_fn S) (ℓ : Bool)
    (p : P.NewPos) :
    SymWiredLocalData.mergeTau (P.phase3 R_fn S ι).shape (P.layoutHost S ℓ) p ≤
      8 * 2 ^ P.m * lanePackQ (2 ^ P.m) * packWidthConst C₀ *
        ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by
  let T := (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
  have hT1 : 1 ≤ Nat.clog 2 (W + 2) + 2 := by omega
  have hWT : W + 1 ≤ T := by
    have h1 : W + 1 ≤ (W + 1) ^ 2 := Nat.le_self_pow (by decide) _
    calc W + 1 ≤ (W + 1) ^ 2 * 1 := by omega
      _ ≤ T := Nat.mul_le_mul_left _ hT1
  unfold SymWiredLocalData.mergeTau
  have harc_le : ∀ e : SymWiredLocalData.MergeHostArc (P.phase3 R_fn S ι).shape
      (P.layoutHost S ℓ) p, (P.phase3 R_fn S ι).shape.b e.1.1 ≤ packWidthConst C₀ * T :=
    fun e => (phase3_arc_b_le P hC₀ R_fn S hW ι e.1.1).trans (Nat.mul_le_mul_left _ hWT)
  refine (Finset.sum_le_sum fun e _ => harc_le e).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine (Nat.mul_le_mul_right (packWidthConst C₀ * T)
    (card_fintype_le (card_layoutHost_mergeArc_le P hc R_fn S ι ℓ p))).trans_eq ?_
  ring

private theorem packSymLoc6_fiber_le {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (p : (P.phase4 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Pos) :
    Fintype.card {v : (P.phase3 (fun a => (Rs a).toOuterWireRealization) S ι).shape.Pos //
      (P.packLoc6 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).π v = p} ≤ packF6 P.m := by
  classical
  let R_fn := fun a => (Rs a).toOuterWireRealization
  let e : {v : (P.phase3 R_fn S ι).shape.Pos // (P.packLoc6 R_fn S ι ℓ).π v = p} ≃
      {u : P.Phase1Pos // P.layoutHost S ℓ u = p} := Equiv.refl _
  exact (Fintype.card_congr e).trans_le (card_fintype_le (card_layoutHost_fiber_le P hc S ℓ p))

private theorem packSymLoc6_κ_len_le {G : LaneBaseGraph} (P : LanePackSetup G)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie)
    (p : (P.phase4 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Pos) :
    ((P.packSymLoc6 S Rs ι ℓ hlt).κ p).length ≤ 0 := by
  let R_fn := fun a => (Rs a).toOuterWireRealization
  let sh3 := (P.phase3 R_fn S ι).shape
  let π3 : sh3.Pos → P.NewPos := P.layoutHost S ℓ
  let p' : (sh3.mergeShape π3).Pos := p
  change ((SymWiredLocalData.merge sh3 π3 hlt).κ p').length ≤ 0
  exact le_of_eq (SymWiredLocalData.merge_κ_length sh3 π3 hlt p')

private theorem packSymLoc6_hid_le {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie)
    (p : (P.phase4 (fun a => (Rs a).toOuterWireRealization) S ι ℓ).shape.Pos) :
    (P.packSymLoc6 S Rs ι ℓ hlt).τ p + ((P.packSymLoc6 S Rs ι ℓ hlt).pK p).numHid ≤
      8 * 2 ^ P.m * lanePackQ (2 ^ P.m) * packWidthConst C₀ *
        ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) := by
  let R_fn := fun a => (Rs a).toOuterWireRealization
  let p' : P.NewPos := p
  change SymWiredLocalData.mergeTau (P.phase3 R_fn S ι).shape (P.layoutHost S ℓ) p' + 0 ≤ _
  rw [add_zero]
  exact packSymLoc6_tau_le P hc hC₀ R_fn S hW ι ℓ p'

private theorem packSymLoc6_bound {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G) {W : ℕ} (hW : ∀ f, S.b f ≤ W)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc6 S Rs ι ℓ hlt) (packF6 P.m) (16 * packSiteBound P.m) 0 0 Csym
      (8 * 2 ^ P.m * lanePackQ (2 ^ P.m) * packWidthConst C₀ *
        ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2))) 0 where
  fiber_le p := packSymLoc6_fiber_le P hc S Rs ι ℓ p
  μ_len_le p v := packSymLoc6_μ_len_le P S Rs ι ℓ hlt p v
  κ_len_le p := packSymLoc6_κ_len_le P S Rs ι ℓ hlt p
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le p := packSymLoc6_hid_le P hc hC₀ S hW Rs ι ℓ hlt p
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc7_bound {G : LaneBaseGraph} (P : LanePackSetup G) (hc : P.RoleCounts)
    {C₀ : ℝ} {Csym : ℕ} {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc7 S Rs ι ℓ hlt) 1 (16 * (2 ^ P.m * lanePackQ (2 ^ P.m)))
      0 0 Csym 0 0 where
  fiber_le p := le_of_eq (card_fiber_equiv (Equiv.refl P.NewPos) p)
  μ_len_le p v := by
    classical
    let R_fn := fun a => (Rs a).toOuterWireRealization
    let sh4 := (P.phase4 R_fn S ι ℓ).shape
    refine (SymWiredLocalData.padZero_μ_length sh4 (P.PadZ ℓ)
      (fun z => ((z.1.1, z.2) : P.NewPos)) (fun z => ((P.tagShift z.1.1, z.2) : P.NewPos))
      hlt p v).le.trans ?_
    let p' : sh4.Pos := p
    let injS : {e : sh4.Arc // sh4.src e = p'} →
        Σ t : Fin 8, {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sSrc t) = p'} := fun e =>
      match e with
      | ⟨⟨Sum.inl nd, _⟩, _⟩ => (P.packPlacement_nonDem_elim R_fn S nd).elim
      | ⟨⟨Sum.inr ⟨γ, t⟩, _⟩, hp⟩ => ⟨t, ⟨γ, by
          have hp' : P.layoutHost S ℓ (P.packSite S γ (six_site_net.supSrc t)) = p' := hp
          have h6 : P.packSite S γ (six_site_net.supSrc t) =
              P.packSite S γ (LanePackSetup.sSrc t) :=
            congrArg (P.packSite S γ) (LanePackSetup.six_supSrc t)
          exact (P.layoutHost_packSite S ℓ γ (LanePackSetup.sSrc t)).symm.trans
            ((congrArg (P.layoutHost S ℓ) h6).symm.trans hp')⟩⟩
    let injD : {e : sh4.Arc // sh4.dst e = p'} →
        Σ t : Fin 8, {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sDst t) = p'} := fun e =>
      match e with
      | ⟨⟨Sum.inl nd, _⟩, _⟩ => (P.packPlacement_nonDem_elim R_fn S nd).elim
      | ⟨⟨Sum.inr ⟨γ, t⟩, _⟩, hp⟩ => ⟨t, ⟨γ, by
          have hp' : P.layoutHost S ℓ (P.packSite S γ (six_site_net.supDst t)) = p' := hp
          have h6 : P.packSite S γ (six_site_net.supDst t) =
              P.packSite S γ (LanePackSetup.sDst t) :=
            congrArg (P.packSite S γ) (LanePackSetup.six_supDst t)
          exact (P.layoutHost_packSite S ℓ γ (LanePackSetup.sDst t)).symm.trans
            ((congrArg (P.layoutHost S ℓ) h6).symm.trans hp')⟩⟩
    have hs : Fintype.card {e : sh4.Arc // sh4.src e = p'} ≤
        8 * (2 ^ P.m * lanePackQ (2 ^ P.m)) := by
      refine (Fintype.card_le_of_injective injS fun a b h => ?_).trans_eq ?_
      · rcases a with ⟨⟨nda | ⟨γa, ta⟩, _⟩, _⟩
        · exact (P.packPlacement_nonDem_elim R_fn S nda).elim
        · rcases b with ⟨⟨ndb | ⟨γb, tb⟩, _⟩, _⟩
          · exact (P.packPlacement_nonDem_elim R_fn S ndb).elim
          · dsimp only [injS] at h
            have ht : ta = tb := congrArg Sigma.fst h
            have hγ : γa = γb := congrArg (fun x => x.2.1) h
            subst ht hγ
            rfl
      · have hsum : ∑ t : Fin 8,
            Fintype.card {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sSrc t) = p'} =
            ∑ _t : Fin 8, 2 ^ P.m * lanePackQ (2 ^ P.m) :=
          Finset.sum_congr rfl fun t _ =>
            card_fintype_eq (card_roleHost_piece_eq P hc ℓ (LanePackSetup.sSrc t) p')
        rw [Fintype.card_sigma, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    have ht : Fintype.card {e : sh4.Arc // sh4.dst e = p'} ≤
        8 * (2 ^ P.m * lanePackQ (2 ^ P.m)) := by
      refine (Fintype.card_le_of_injective injD fun a b h => ?_).trans_eq ?_
      · rcases a with ⟨⟨nda | ⟨γa, ta⟩, _⟩, _⟩
        · exact (P.packPlacement_nonDem_elim R_fn S nda).elim
        · rcases b with ⟨⟨ndb | ⟨γb, tb⟩, _⟩, _⟩
          · exact (P.packPlacement_nonDem_elim R_fn S ndb).elim
          · dsimp only [injD] at h
            have ht : ta = tb := congrArg Sigma.fst h
            have hγ : γa = γb := congrArg (fun x => x.2.1) h
            subst ht hγ
            rfl
      · have hsum : ∑ t : Fin 8,
            Fintype.card {γ : P.Piece // P.roleHost ℓ γ (LanePackSetup.sDst t) = p'} =
            ∑ _t : Fin 8, 2 ^ P.m * lanePackQ (2 ^ P.m) :=
          Finset.sum_congr rfl fun t _ =>
            card_fintype_eq (card_roleHost_piece_eq P hc ℓ (LanePackSetup.sDst t) p')
        rw [Fintype.card_sigma, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    change Fintype.card {e : sh4.Arc // sh4.src e = p'} +
        Fintype.card {e : sh4.Arc // sh4.dst e = p'} ≤ _
    exact (Nat.add_le_add (card_fintype_le hs) (card_fintype_le ht)).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc8_bound {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc8 hφ hc S Rs ι ℓ hlt) 1 (2 * lanePackDPrime P.m) 0 0 Csym 0 0 where
  fiber_le p := le_of_eq (card_fiber_equiv (Equiv.refl P.NewPos) p)
  μ_len_le p v := by
    classical
    let R_fn := fun a => (Rs a).toOuterWireRealization
    let G' := P.packedGraphOf hφ hc ℓ
    let sh4 := (P.phase4Pad R_fn S ι ℓ).shape
    refine (SymWiredLocalData.refine_μ_length sh4 (P.packArc R_fn hφ hc S ι ℓ)
      (P.packWidth R_fn hφ hc S ι ℓ) (P.sum_fiber_packWidth R_fn hφ hc S ι ℓ) hlt p v).le.trans
      ?_
    have hs_eq : ∀ f : G'.Arc,
        (sh4.src (P.packArc R_fn hφ hc S ι ℓ f) = p) ↔ (G'.arcSrc f = p) := fun f => by
      have hs := P.phase5_src R_fn hφ hc S ι ℓ f
      change G'.arcSrc f = sh4.src (P.packArc R_fn hφ hc S ι ℓ f) at hs
      rw [hs]
      exact Iff.rfl
    have ht_eq : ∀ f : G'.Arc,
        (sh4.dst (P.packArc R_fn hφ hc S ι ℓ f) = p) ↔ (G'.arcDst f = p) := fun f => by
      have hd := P.phase5_dst R_fn hφ hc S ι ℓ f
      change G'.arcDst f = sh4.dst (P.packArc R_fn hφ hc S ι ℓ f) at hd
      rw [hd]
      exact Iff.rfl
    have hcs : Fintype.card {f : G'.Arc // sh4.src (P.packArc R_fn hφ hc S ι ℓ f) = p} =
        lanePackDPrime P.m := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hs_eq)]
      exact card_fintype_eq ((card_arcSrc_eq (G := G') p).trans (P.packedGraphOf_d hφ hc ℓ))
    have hct : Fintype.card {f : G'.Arc // sh4.dst (P.packArc R_fn hφ hc S ι ℓ f) = p} =
        lanePackDPrime P.m := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight ht_eq)]
      exact card_fintype_eq ((card_arcDst_eq (G := G') p).trans (P.packedGraphOf_d hφ hc ℓ))
    exact (Nat.add_le_add (card_fintype_le hcs.le) (card_fintype_le hct.le)).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private theorem packSymLoc9_bound {G : LaneBaseGraph} (P : LanePackSetup G)
    (hφ : P.PhiGood) (hc : P.RoleCounts) {C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (S : LaneState G)
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (ι : P.PackIdx (fun a => (Rs a).toOuterWireRealization) S) (ℓ : Bool)
    (hlt : LibTrieOK lib trie) :
    WiredBound (P.packSymLoc9 hφ hc S Rs ι ℓ hlt) 1 (2 * lanePackDPrime P.m) 0 0 Csym 0 0 where
  fiber_le p := le_of_eq (card_fiber_equiv (Equiv.refl _) p)
  μ_len_le p v := by
    classical
    let R_fn := fun a => (Rs a).toOuterWireRealization
    let G' := P.packedGraphOf hφ hc ℓ
    let sh5 := (P.phase5 R_fn hφ hc S ι ℓ).shape
    refine (SymWiredLocalData.toLane_μ_length sh5 G' (Equiv.refl _) (Equiv.refl _)
      (P.phase5_src R_fn hφ hc S ι ℓ) (P.phase5_dst R_fn hφ hc S ι ℓ) hlt p v).le.trans ?_
    let q : G'.Pos := p
    have hs_eq : ∀ f : G'.Arc, (sh5.src f = (Equiv.refl sh5.Pos).symm p) ↔ (G'.arcSrc f = q) :=
      fun f => by
        have hs := P.phase5_src R_fn hφ hc S ι ℓ f
        change G'.arcSrc f = sh5.src f at hs
        change (sh5.src f = q) ↔ (G'.arcSrc f = q)
        rw [← hs]
        exact Iff.rfl
    have ht_eq : ∀ f : G'.Arc, (sh5.dst f = (Equiv.refl sh5.Pos).symm p) ↔ (G'.arcDst f = q) :=
      fun f => by
        have hd := P.phase5_dst R_fn hφ hc S ι ℓ f
        change G'.arcDst f = sh5.dst f at hd
        change (sh5.dst f = q) ↔ (G'.arcDst f = q)
        rw [← hd]
        exact Iff.rfl
    have hcs : Fintype.card {f : G'.Arc // sh5.src f = (Equiv.refl sh5.Pos).symm p} =
        lanePackDPrime P.m :=
      (Fintype.card_congr (Equiv.subtypeEquivRight hs_eq)).trans
        ((Fintype.card_congr (Equiv.refl _)).trans
          ((card_arcSrc_eq (G := G') q).trans (P.packedGraphOf_d hφ hc ℓ)))
    have hct : Fintype.card {f : G'.Arc // sh5.dst f = (Equiv.refl sh5.Pos).symm p} =
        lanePackDPrime P.m :=
      (Fintype.card_congr (Equiv.subtypeEquivRight ht_eq)).trans
        ((Fintype.card_congr (Equiv.refl _)).trans
          ((card_arcDst_eq (G := G') q).trans (P.packedGraphOf_d hφ hc ℓ)))
    exact (Nat.add_le_add ((Fintype.card_congr (Equiv.refl _)).trans hcs).le
      ((Fintype.card_congr (Equiv.refl _)).trans hct).le).trans_eq (by ring)
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib trie).maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

/-! ### Uniform `StepSymBound` theorem for `packSymWidthStep` -/

private theorem packSymLoc_bound (m L'' : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (hlt : LibTrieOK lib trie) (G : LaneBaseGraph)
    (hG : G.d = 2 ^ m ∧ G.L = lanePackBits m + L'') (b : G.Arc → ℕ)
    (ι : (packWidthStep m L'' fun a => (Rs a).toOuterWireRealization).Idx G hG b) :
    WiredBound ((packSymWidthStep m L'' Rs hlt).symLoc G hG b ι)
      (packFτ m) (packLμ m) 1 (packKops m Csym) Csym
      (packHc m Csym C₀ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
      (packMc m Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
  let P := LanePackSetup.ofShape G hG.1 hG.2
  have hm : P.m = m := rfl
  let hφ := LanePackSetup.phiGood_ofShape G hG.1 hG.2
  let hc := P.roleCounts
  let S := packDummy b
  let ℓ := P.chooseLayout (fun a => (Rs a).toOuterWireRealization) S ι
  let W := maxWidth b
  have hW : ∀ f, S.b f ≤ W := (maxWidth_le_iff b W).1 le_rfl
  have b1 := packSymLoc1_bound P Csym S hW hlt
  have b2 := packSymLoc2_bound P Csym S hlt
  have b3 := packSymLoc3_bound P Csym S hlt
  have b4 := packSymLoc4_bound P Csym S hlt
  have b5 := packSymLoc5_bound P S hW Rs ι hlt
  have b6 := packSymLoc6_bound P hc hC₀ S hW Rs ι ℓ hlt
  have b7 := packSymLoc7_bound P hc S Rs ι ℓ hlt
  have b8 := packSymLoc8_bound P hφ hc S Rs ι ℓ hlt
  have b9 := packSymLoc9_bound P hφ hc S Rs ι ℓ hlt
  have b19 := b1.comp (b2.comp (b3.comp (b4.comp (b5.comp (b6.comp (b7.comp (b8.comp b9)))))))
  change WiredBound (P.packSymLoc hφ hc S Rs ι ℓ hlt) _ _ _ _ _ _ _ at b19
  refine b19.mono ?_ ?_ rfl ?_ rfl ?_ ?_
  · rw [hm]
    simp only [Nat.one_mul, Nat.mul_one, packFτ]
  · rw [hm]
    rfl
  · rw [hm]
    unfold packKops packLμ6 packLμ7 packLμ8
    ring
  · rw [hm]
    change _ = packHc m Csym C₀ * (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
    unfold packHc
    ring
  · simp only [Nat.zero_le, max_eq_left, max_eq_right]
    change 8 * Csym * ((W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)) =
      packMc m Csym * (W + 1) ^ 2 * (Nat.clog 2 (W + 2) + 2)
    unfold packMc
    ring

/-- Uniform `StepSymBound` for the packing step (`compression.md §8`). -/
theorem packSymWidthStep_bound (m L'' : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (Rs : (a : Fin 2 → ℕ) → SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie)
    (hlt : LibTrieOK lib trie) :
    StepSymBound (packWidthStep m L'' fun a => (Rs a).toOuterWireRealization)
      (packSymWidthStep m L'' Rs hlt) (packFτ m) (packLμ m) 1 (packKops m Csym) Csym
      (packHc m Csym C₀) (packMc m Csym) (packWidthConst C₀ + 1) where
  fiber_le G hG b ι w := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).fiber_le w
  μ_len_le G hG b ι w v := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).μ_len_le w v
  κ_len_le G hG b ι w := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).κ_len_le w
  pK_ops_le G hG b ι w := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).pK_ops_le w
  pK_argsLen_le G hG b ι w op hop :=
    (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).pK_argsLen_le w op hop
  hid_le G hG b ι w := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).hid_le w
  maxCount_le G hG b ι w := (packSymLoc_bound m L'' hC₀ Rs hlt G hG b ι).maxCount_le w
  width_le G hG b ι := by
    have hmw : maxWidth ((packWidthStep m L'' fun a => (Rs a).toOuterWireRealization).b'
        G hG b ι) ≤ packWidthConst C₀ * (maxWidth b + 1) := by
      rw [maxWidth_le_iff]
      intro f
      exact packShapedStep_width_le m L'' (fun a => (Rs a).toOuterWireRealization) hC₀ G ⟨hG⟩
        (packDummy b) ((maxWidth_le_iff b (maxWidth b)).1 le_rfl) ι f
    have hpos : 1 ≤ maxWidth b + 1 := Nat.succ_pos _
    calc maxWidth ((packWidthStep m L'' fun a => (Rs a).toOuterWireRealization).b' G hG b ι) + 1
        ≤ packWidthConst C₀ * (maxWidth b + 1) + 1 := Nat.add_le_add_right hmw 1
      _ ≤ packWidthConst C₀ * (maxWidth b + 1) + (maxWidth b + 1) := Nat.add_le_add_left hpos _
      _ = (packWidthConst C₀ + 1) * (maxWidth b + 1) := by ring

end Superlinear.CompressionBridge
