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

public import Superlinear.CompressionBridge.SymTemplateKernels

/-!
# Existence of Symbolic Template Kernels for Six-Site and Degree-4 Nets (`compression.md §§1, 8`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

private lemma lt_two_pow_clog_succ (x : ℕ) : x < 2 ^ (Nat.clog 2 (x + 1) + 1) := by
  have h1 : x + 1 ≤ 2 ^ Nat.clog 2 (x + 1) := Nat.le_pow_clog (by decide) (x + 1)
  have h2 : 2 ^ Nat.clog 2 (x + 1) ≤ 2 ^ (Nat.clog 2 (x + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

/-- Existence of bit-width and window parameters `SymS1Params T` for any `RatS1Template`. -/
theorem exists_symS1Params {N : WireNetworkSpec} {H' : ℝ} (T : RatS1Template N H') :
    Nonempty (SymS1Params T) := by
  classical
  let sm : ℕ := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Finset.univ.sup fun j : (T.impl p).ι => T.s p j
  let Sm : ℕ := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Finset.univ.sup fun j : (T.impl p).ι => Finset.univ.sup fun e : N.E => (T.impl p).S j e
  let dm : ℕ := Finset.univ.sup fun gI : N.I → Fin T.KI =>
    Finset.univ.sup fun i : N.I => T.d_vec gI i
  let cardMax : ℕ := Finset.univ.sup fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
    Fintype.card (T.impl p).ι
  let bs : ℕ := Nat.clog 2 (sm + 1) + 1
  let bS : ℕ := Nat.clog 2 (Sm + 1) + 1
  let ib : ℕ := Nat.clog 2 (sm + Sm + 1) + 1
  let bj : ℕ := Nat.clog 2 (cardMax + 1) + 1
  let W : RecWidths := ⟨pickKB (pickConstsOf T ib), bj, bs, bS, ib, sm, Sm, dm⟩
  refine ⟨{
    W := W
    hW := ⟨fun p j => le_trans
      (Finset.le_sup (f := fun j => T.s p j) (Finset.mem_univ j))
      (Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
        Finset.univ.sup fun j => T.s p j) (Finset.mem_univ p)),
      fun p j e => le_trans
        (Finset.le_sup (f := fun e => (T.impl p).S j e) (Finset.mem_univ e))
        (le_trans
          (Finset.le_sup (f := fun j => Finset.univ.sup fun e => (T.impl p).S j e)
            (Finset.mem_univ j))
          (Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
            Finset.univ.sup fun j => Finset.univ.sup fun e => (T.impl p).S j e)
            (Finset.mem_univ p))),
      fun gI i => le_trans
        (Finset.le_sup (f := fun i => T.d_vec gI i) (Finset.mem_univ i))
        (Finset.le_sup (f := fun gI : N.I → Fin T.KI => Finset.univ.sup fun i => T.d_vec gI i)
          (Finset.mem_univ gI))⟩
    hbs := lt_two_pow_clog_succ sm
    hbS := lt_two_pow_clog_succ Sm
    hib := lt_two_pow_clog_succ (sm + Sm)
    hbj := fun p => le_trans
      (Finset.le_sup (f := fun p : (N.E → Fin T.KE) × (N.I → Fin T.KI) =>
        Fintype.card (T.impl p).ι) (Finset.mem_univ p))
      (lt_two_pow_clog_succ cardMax).le
    hkb := rfl
  }⟩

private lemma le_foldl_max_wires (cs : List TermCircuit) (acc : ℕ) :
    acc ≤ cs.foldl (fun a c => max a (c.numIn + c.gates.length)) acc ∧
      ∀ c ∈ cs, c.numIn + c.gates.length ≤
        cs.foldl (fun a c => max a (c.numIn + c.gates.length)) acc := by
  induction cs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons x xs ih =>
    have hstep := ih (max acc (x.numIn + x.gates.length))
    refine ⟨le_trans (le_max_left _ _) hstep.1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact le_trans (le_max_right _ _) hstep.1
    · exact hstep.2 c hxs

private lemma compileLib_s1Lib_wf {N : WireNetworkSpec} {H' : ℝ} {T : RatS1Template N H'}
    (P : SymS1Params T) :
    ∀ c ∈ compileLib (S1Inst.s1Lib P), c.WellFormed ∧ c.numHid = 0 := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨ofFun_wellFormed (S1Inst.s1Lib_pos P p hp), ofFun_numHid p.1 p.2⟩

private lemma progOfFCons_nil_parity (n : ℕ) (lib : FLib) (x : Fin n → Bool) :
    (progOfFCons n 0 lib []).parity x = 1 := by
  dsimp only [SymbolicTermProg.parity, SymbolicTermProg.eval, progOfFCons]
  simp

private lemma leaf_evalPay_eq_one {N : WireNetworkSpec} {d : N.I → ℕ}
    (L' : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d))) (v₀ : N.V)
    (de : DemAssign N (fun i => 0 * d i)) (se : SupAssign N L'.payWidths) :
    TreeLeaf.evalPay L' v₀ de se = 1 := by
  cases L'; rfl

private noncomputable def leafSymRealization (N : WireNetworkSpec) (a : N.I → ℕ)
    {d : N.I → ℕ} {H' C₀ : ℝ} {Csym : ℕ} (lib : FLib)
    (hle : ∀ i, a i ≤ 0 * d i)
    (hbd : ∀ L : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d)),
      Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L e : ℝ)) ≤
        H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + C₀)
    (hlib_wf : ∀ c ∈ compileLib lib, c.WellFormed ∧ c.numHid = 0)
    (hC_len : (compileLib lib).length ≤ Csym)
    (hC_gates : ((compileLib lib).map fun c => c.gates.length).sum ≤ Csym)
    (hC_wires : ∀ c ∈ compileLib lib, c.numIn + c.gates.length ≤ Csym) :
    SymOuterWireRealization N a H' C₀ Csym (compileLib lib) [] :=
  let R := adaptiveTree_to_outerRealization (AdaptiveTree.leaf (N := N) (d := d)) hle hbd
  { toOuterWireRealization := R
    Kprog := fun ι v => progOfFCons (incNumIn N a ι v) 0 lib []
    Kprog_lib := fun _ _ => rfl
    Kprog_trie := fun _ _ => rfl
    Kprog_wf := fun _ _ _ => ⟨hlib_wf, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
    Kprog_numIn := fun _ _ _ => rfl
    Kprog_ops_le := fun _ _ _ => by simp [progOfFCons]
    Kprog_ops_shape := fun _ _ _ op hop => by simp [progOfFCons] at hop
    Kprog_args_le := fun _ _ _ op hop => by simp [progOfFCons] at hop
    Kprog_hid_le := fun _ _ _ => by simp [progOfFCons]
    Kprog_count_le := fun _ _ _ => by simp [SymbolicTermProg.maxCount, progOfFCons]
    lib_wf := hlib_wf
    lib_length_le := hC_len
    lib_gates_le := hC_gates
    lib_wires_le := hC_wires
    trie_nil := rfl
    Kprog_parity := fun ι hι v de se => by
      dsimp only [R, adaptiveTree_to_outerRealization] at hι
      obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
      cases L_lf
      have hK_one : R.K (TreeLeaf.leaf.selCode.length, TreeLeaf.leaf.payWidths) v de se = 1 := by
        dsimp only [R, adaptiveTree_to_outerRealization]
        split_ifs with hAgree hLeaf
        · exact leaf_evalPay_eq_one hLeaf.choose v _ _
        · exact absurd
            ⟨(TreeLeaf.leaf : TreeLeaf (AdaptiveTree.leaf (N := N) (d := d))),
              by simp only [TreeLeaf.selCode, List.ofFn_zero], rfl⟩ hLeaf
        · exfalso
          apply hAgree
          constructor <;> intro e _ <;> funext k <;> exact (Nat.not_lt_zero _ k.isLt).elim
      rw [hK_one]
      exact progOfFCons_nil_parity _ lib _ }

/-- Adaptive symbolic realization obeying `(16)` with a fixed compiled library, an empty trie,
`O(1)` operation count/arity, and `O((maxDem + 1)^2 log maxDem)` hidden bits and repetition
counts. -/
theorem sym_s1_adaptive_realization_eq16 (N : WireNetworkSpec)
    (hgeom : WireGeometryAssumptions N) {H H' : ℝ} (hH0 : 0 ≤ H) (hHH' : H < H')
    (h15 : AdmissibleIneq15 N H) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∃ (Csym : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode),
        ∀ a : N.I → ℕ, Nonempty (SymOuterWireRealization N a H' C₀ Csym lib trie) := by
  by_cases hI : Nonempty N.I
  · obtain ⟨T⟩ := buildRatS1Template N hgeom hI hH0 hHH' h15
    obtain ⟨P⟩ := exists_symS1Params T
    obtain ⟨C_d, hdepth_data⟩ := ratS1_depth_data N T
    obtain ⟨C_w, hWc_bound⟩ := S1Inst.cntWidth_le P C_d
    let rawLib : FLib := S1Inst.s1Lib P
    let lib : List TermCircuit := compileLib rawLib
    let C_ops : ℕ := S1Inst.s1NumOps P
    let C_args : ℕ := S1Inst.s1ArgsConst P
    let C_hid : ℕ := S1Inst.s1HidConst P C_d C_w
    let C_in : ℕ := S1Inst.s1InConst P C_d
    let C_cnt : ℕ := C_in + C_hid
    let C_len : ℕ := lib.length
    let C_gates : ℕ := (lib.map fun c => c.gates.length).sum
    let C_wires : ℕ := lib.foldl (fun acc c => max acc (c.numIn + c.gates.length)) 0
    let Csym : ℕ := max (max C_ops C_args) (max C_cnt (max C_len (max C_gates C_wires)))
    have hC_ops : C_ops ≤ Csym := le_trans (le_max_left _ _) (le_max_left _ _)
    have hC_args : C_args ≤ Csym := le_trans (le_max_right _ _) (le_max_left _ _)
    have hC_cnt : C_cnt ≤ Csym := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC_hid : C_hid ≤ Csym := le_trans (Nat.le_add_left C_hid C_in) hC_cnt
    have hC_len : C_len ≤ Csym :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hC_gates : C_gates ≤ Csym :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hC_wires : ∀ c ∈ lib, c.numIn + c.gates.length ≤ Csym := fun c hc =>
      le_trans ((le_foldl_max_wires lib 0).2 c hc)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hlib_wf : ∀ c ∈ lib, c.WellFormed ∧ c.numHid = 0 := compileLib_s1Lib_wf P
    refine ⟨T.C₀, T.hC₀, Csym, lib, [], fun a => ?_⟩
    obtain ⟨gI, depth, hd_le, _, hle, hbd⟩ := hdepth_data a
    by_cases hd0 : depth = 0
    · subst hd0
      exact ⟨leafSymRealization N a rawLib hle hbd hlib_wf hC_len hC_gates hC_wires⟩
    · have hd1 : 1 ≤ depth := Nat.pos_of_ne_zero hd0
      let R := adaptiveTree_to_outerRealization (ratTemplateTree T gI depth 0) hle hbd
      let I_of : (ℕ × (N.E → ℕ)) → N.V → S1Inst T := fun ι v =>
        { P := P
          a := a
          gI := gI
          depth := depth
          ι := ι
          v := v
          Wc := S1Inst.cntWidth P depth }
      have hWc1 : 1 ≤ S1Inst.cntWidth P depth := S1Inst.one_le_cntWidth P depth
      have hWcOK : pickWidthOK (pickConstsOf T P.W.ib) depth (S1Inst.cntWidth P depth) :=
        S1Inst.cntWidth_pickWidthOK P depth hd1
      let G_of : ∀ ι v, (I_of ι v).Good := fun _ _ => ⟨hd1, hWc1, hWcOK, hle⟩
      let M : ℕ := maxDem N a
      let D : ℕ := M + 1
      let Lg : ℕ := Nat.clog 2 (M + 2) + 2
      have hWc_le : S1Inst.cntWidth P depth ≤ C_w * Lg := hWc_bound M depth hd_le
      have hD_DL : D ≤ D ^ 2 * Lg := by
        have hD1 : 1 ≤ D := Nat.succ_pos _
        have hL1 : 1 ≤ Lg := by omega
        calc D = D * 1 := (mul_one D).symm
          _ ≤ D * (D * Lg) := Nat.mul_le_mul_left D (Nat.mul_le_mul hD1 hL1)
          _ = D ^ 2 * Lg := by ring
      exact ⟨{
        toOuterWireRealization := R
        Kprog := fun ι v => (I_of ι v).prog
        Kprog_lib := fun _ _ => rfl
        Kprog_trie := fun _ _ => rfl
        Kprog_wf := fun ι _ v => S1Inst.prog_wellFormed (I_of ι v) hd1 hWc1 hle
        Kprog_numIn := fun ι _ v => S1Inst.prog_numIn (I_of ι v)
        Kprog_ops_le := fun ι _ v =>
          le_trans (S1Inst.prog_ops_length_le (I_of ι v)) hC_ops
        Kprog_ops_shape := fun ι _ v => S1Inst.prog_ops_shape (I_of ι v)
        Kprog_args_le := fun ι _ v op hop =>
          le_trans (S1Inst.prog_argsLen_le (I_of ι v) op hop) hC_args
        Kprog_hid_le := fun ι hι v => by
          dsimp only [R, adaptiveTree_to_outerRealization] at hι
          obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
          have hL := ratTemplateTree_leaf_bounds' T gI P.W.sm P.W.Sm P.hW.1 P.hW.2.1 depth 0 L_lf
          have hhid := S1Inst.numHid_le
            (I_of ((TreeLeaf.selCode L_lf).length, TreeLeaf.payWidths L_lf) v)
            C_d C_w M hd_le hWc_le hL.1 hL.2
          exact le_trans hhid
            (Nat.mul_le_mul_right Lg (Nat.mul_le_mul_right (D ^ 2) hC_hid))
        Kprog_count_le := fun ι hι v => by
          dsimp only [R, adaptiveTree_to_outerRealization] at hι
          obtain ⟨L_lf, _, rfl⟩ := Finset.mem_image.mp hι
          have hL := ratTemplateTree_leaf_bounds' T gI P.W.sm P.W.Sm P.hW.1 P.hW.2.1 depth 0 L_lf
          let I_iv := I_of ((TreeLeaf.selCode L_lf).length, TreeLeaf.payWidths L_lf) v
          have hmax := S1Inst.prog_maxCount_le I_iv
          have hnIn := S1Inst.nIn_le I_iv M (le_maxDem N a) hL.1 hL.2 hd_le
          have hhid := S1Inst.numHid_le I_iv C_d C_w M hd_le hWc_le hL.1 hL.2
          have hnIn' : I_iv.nIn ≤ C_in * D ^ 2 * Lg := by
            calc I_iv.nIn ≤ C_in * D := hnIn
              _ ≤ C_in * (D ^ 2 * Lg) := Nat.mul_le_mul_left C_in hD_DL
              _ = C_in * D ^ 2 * Lg := by ring
          calc I_iv.prog.maxCount ≤ I_iv.nIn + I_iv.numHid := hmax
            _ ≤ C_in * D ^ 2 * Lg + C_hid * D ^ 2 * Lg := Nat.add_le_add hnIn' hhid
            _ = C_cnt * D ^ 2 * Lg := by ring
            _ ≤ Csym * D ^ 2 * Lg :=
                Nat.mul_le_mul_right Lg (Nat.mul_le_mul_right (D ^ 2) hC_cnt)
        lib_wf := hlib_wf
        lib_length_le := hC_len
        lib_gates_le := hC_gates
        lib_wires_le := hC_wires
        trie_nil := rfl
        Kprog_parity := fun ι _ v de se => by
          have hcast :
              packIncAssign N v a ι de se ∘
                  Fin.cast (rfl : (I_of ι v).prog.numIn = incNumIn N a ι v) =
                packIncAssign N v a ι de se := rfl
          rw [hcast]
          exact (I_of ι v).prog_parity_eq_K (G_of ι v) hbd de se
      }⟩
  · refine ⟨0, le_rfl, 0, [], [], fun a => ?_⟩
    have hle : ∀ i : N.I, a i ≤ 0 * (0 : ℕ) := fun i => (not_nonempty_iff.mp hI).elim i
    have hbd : ∀ L_lf : TreeLeaf (AdaptiveTree.leaf (N := N) (d := fun _ => 0)),
        Compression.weightedNormSq N.q (fun e => (TreeLeaf.totalWidths L_lf e : ℝ)) ≤
          H' * (∑ i : N.I, (a i : ℝ) ^ 2 / N.p i) + 0 := fun L_lf => by
      cases L_lf
      simp only [TreeLeaf.totalWidths, TreeLeaf.selCode, TreeLeaf.payWidths,
        Compression.weightedNormSq, List.length_nil, Nat.cast_zero, zero_add,
        zero_pow (by decide : 2 ≠ 0), zero_div, Finset.sum_const_zero]
      have : IsEmpty N.I := not_nonempty_iff.mp hI
      simp only [Fintype.sum_empty, mul_zero, add_zero, le_refl]
    exact ⟨leafSymRealization N a [] hle hbd
      (fun _ h => absurd h List.not_mem_nil)
      (by simp [compileLib])
      (by simp [compileLib])
      (fun _ h => absurd h List.not_mem_nil)⟩

/-- Compact symbolic outer-tuple realization for the six-site network (`H' = 63 / 32`, `(16)`). -/
theorem six_site_sym_realization_eq16 (hgeom : WireGeometryAssumptions six_site_net) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∃ (Csym : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode),
        ∀ a : six_site_net.I → ℕ,
          Nonempty (SymOuterWireRealization six_site_net a (63 / 32) C₀ Csym lib trie) :=
  sym_s1_adaptive_realization_eq16 six_site_net hgeom (by norm_num) (by norm_num)
    (six_site_cat0_admissible_15 hgeom)

/-- Compact symbolic outer-tuple realization for a degree-`D` matrix (`H' = Γ * D / 2`, `(17)`).
-/
theorem deg4_matrix_sym_realization_eq17 {D : ℕ} (G : Deg4Graph D) (hD : 0 < D)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hcomp : ∀ (T : TestSpace) (x : Fin D → T.Carrier),
      independentPairVar T x ≤ Γ * G.energy T x)
    (hgeom : WireGeometryAssumptions (deg4_matrix_net G hD)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∃ (Csym : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode),
        ∀ a : (deg4_matrix_net G hD).I → ℕ, Nonempty
          (SymOuterWireRealization (deg4_matrix_net G hD) a (Γ * (D : ℝ) / 2)
            C₀ Csym lib trie) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hH0 : 0 ≤ Γ * (D : ℝ) / 4 := by positivity
  have hHH' : Γ * (D : ℝ) / 4 < Γ * (D : ℝ) / 2 := by
    have : 0 < Γ * (D : ℝ) := mul_pos hΓ hD_pos
    linarith
  exact sym_s1_adaptive_realization_eq16 (deg4_matrix_net G hD) hgeom hH0 hHH'
    (deg4_matrix_admissible_15 G hD hΓ hcomp hgeom)

end Superlinear.CompressionBridge
