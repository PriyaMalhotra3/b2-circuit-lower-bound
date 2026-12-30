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
public import Superlinear.CompressionBridge.LaneSymTie
public import Superlinear.CompressionBridge.LaneWidthRest

/-!
# Symbolic Restoration Step in `(18)` Local Form (`compression.md §§6, 8`)

* `transportSymRz`, `transportSymRz_toOuter`: transport of degree-4 `SymOuterWireRealization`s
  along `castDeg4`, matching `transportRz`.
* `LocalSymBound`, `LocalSymBound.comp`, `LocalSymBound.shiftLib`, `StepSymBound.comp`: reusable
  local and step-level composition bounds for `SymWiredLocalData` and `SymWidthStep`.
* `restSymWidthStep`, `restSymWidthStep_bound`: symbolic `(18)` realization of `restWidthStep`
  over shifted `(lib', trie')` via the 5 restoration moves (`tieLocal`, `substLocal`, `merge id`,
  `padZero`, `toLane`).
* `raiseRestSymWidthStep`, `raiseRestSymWidthStep_bound`: symbolic degree raise followed by
  restoration (`raiseRestWidthStep`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Local and step-level composition bounds -/

section CompositionHelpers

open Classical in
/-- Uniform local symbolic size bounds for a `SymWiredLocalData` move at fixed widths. -/
structure LocalSymBound {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} (W : SymWiredLocalData D lib trie)
    (Fτ Lμ Kκ Kops A H M : ℕ) : Prop where
  fiber_le : ∀ w, Fintype.card {v : sh.Pos // D.π v = w} ≤ Fτ
  μ_len_le : ∀ w v, (W.μ w v).length ≤ Lμ
  κ_len_le : ∀ w, (W.κ w).length ≤ Kκ
  pK_ops_le : ∀ w, (W.pK w).ops.length ≤ Kops
  pK_argsLen_le : ∀ w, ∀ op ∈ (W.pK w).ops, op.argsLen ≤ A
  hid_le : ∀ w, W.τ w + (W.pK w).numHid ≤ H
  maxCount_le : ∀ w, (W.pK w).maxCount ≤ M

private lemma sum_map_ops_le {α : Type} (f : α → ℕ) (M : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | a :: l, hl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := sum_map_ops_le f M l fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [Nat.add_mul, Nat.one_mul, add_comm (l.length * M)]
    exact Nat.add_le_add h1 h2

lemma LocalSymBound.mono {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {W : SymWiredLocalData D lib trie}
    {Fτ Lμ Kκ Kops A H M Fτ' Lμ' Kκ' Kops' A' H' M' : ℕ}
    (h : LocalSymBound W Fτ Lμ Kκ Kops A H M)
    (hF : Fτ ≤ Fτ') (hL : Lμ ≤ Lμ') (hK : Kκ ≤ Kκ') (hO : Kops ≤ Kops')
    (hA : A ≤ A') (hH : H ≤ H') (hM : M ≤ M') :
    LocalSymBound W Fτ' Lμ' Kκ' Kops' A' H' M' where
  fiber_le w := (h.fiber_le w).trans hF
  μ_len_le w v := (h.μ_len_le w v).trans hL
  κ_len_le w := (h.κ_len_le w).trans hK
  pK_ops_le w := (h.pK_ops_le w).trans hO
  pK_argsLen_le w op hop := (h.pK_argsLen_le w op hop).trans hA
  hid_le w := (h.hid_le w).trans hH
  maxCount_le w := (h.maxCount_le w).trans hM

lemma LocalSymBound.shiftLib {sh sh' : FGShape} {D : LocalData sh sh'}
    {lib : List TermCircuit} {trie : List PrefixTrieNode} {W : SymWiredLocalData D lib trie}
    {Fτ Lμ Kκ Kops A H M : ℕ} (hB : LocalSymBound W Fτ Lμ Kκ Kops A H M)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOff trieOff : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < lib.length), lib'[libOff + i]? = some lib[i])
    (hTrie : ∀ i (hi : i < trie.length),
      trie'[trieOff + i]? = some (trie[i].shiftLib libOff trieOff)) :
    LocalSymBound (W.shiftLib lib' trie' libOff trieOff hlt' hLib hTrie)
      Fτ Lμ Kκ Kops A H M where
  fiber_le := hB.fiber_le
  μ_len_le := hB.μ_len_le
  κ_len_le := hB.κ_len_le
  pK_ops_le w := by
    change ((W.pK w).shiftLib lib' trie' libOff trieOff).ops.length ≤ Kops
    rw [SymbolicTermProg.shiftLib_ops_length]
    exact hB.pK_ops_le w
  pK_argsLen_le w op hop := by
    change op ∈ ((W.pK w).shiftLib lib' trie' libOff trieOff).ops at hop
    simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop
    obtain ⟨op₀, hop₀, rfl⟩ := hop
    rw [SymOp.shiftLib_argsLen]
    exact hB.pK_argsLen_le w op₀ hop₀
  hid_le := hB.hid_le
  maxCount_le w := by
    change ((W.pK w).shiftLib lib' trie' libOff trieOff).maxCount ≤ M
    rw [SymbolicTermProg.shiftLib_maxCount]
    exact hB.maxCount_le w

open Classical in
lemma LocalSymBound.comp {sh sh' sh'' : FGShape}
    {D₁ : LocalData sh sh'} {D₂ : LocalData sh' sh''}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {W₁ : SymWiredLocalData D₁ lib trie} {W₂ : SymWiredLocalData D₂ lib trie}
    {F₁ L₁ K₁ O₁ A₁ H₁ M₁ F₂ L₂ K₂ O₂ A₂ H₂ M₂ : ℕ}
    (h₁ : LocalSymBound W₁ F₁ L₁ K₁ O₁ A₁ H₁ M₁)
    (h₂ : LocalSymBound W₂ F₂ L₂ K₂ O₂ A₂ H₂ M₂) :
    LocalSymBound (W₁.comp W₂) (F₂ * F₁) (L₁ * (L₂ + 1)) 1
      (O₂ * (1 + max A₁ A₂ * (K₂ + 1)) +
        F₂ * (O₁ * (1 + max A₁ A₂ * (K₁ * (L₂ + 1) + 1))))
      (max A₁ A₂) (H₂ + F₂ * H₁) (max M₂ M₁) where
  fiber_le w := by
    rw [LocalData.comp_fiberCard D₁ D₂ w]
    calc (∑ u : {u : sh'.Pos // D₂.π u = w}, Fintype.card {v : sh.Pos // D₁.π v = u.1})
        ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, F₁ :=
          Finset.sum_le_sum fun u _ => h₁.fiber_le u.1
      _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * F₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ F₂ * F₁ := Nat.mul_le_mul_right _ (h₂.fiber_le w)
  μ_len_le w v :=
    (SymWiredLocalData.comp_μ_length_le W₁ W₂ w v).trans
      (Nat.mul_le_mul (h₁.μ_len_le _ _) (Nat.add_le_add_right (h₂.μ_len_le _ _) 1))
  κ_len_le w := le_of_eq (SymWiredLocalData.comp_κ_length W₁ W₂ w)
  pK_ops_le w := by
    let A := max A₁ A₂
    have hle := SymWiredLocalData.comp_pK_ops_length_le W₁ W₂ w
    have hp2 : ((W₂.pK w).ops.map fun op => 1 + op.argsLen * ((W₂.κ w).length + 1)).sum ≤
        O₂ * (1 + A * (K₂ + 1)) := by
      refine (sum_map_ops_le _ (1 + A * (K₂ + 1)) _ fun op hop => ?_).trans
        (Nat.mul_le_mul_right _ (h₂.pK_ops_le w))
      exact Nat.add_le_add_left (Nat.mul_le_mul
        ((h₂.pK_argsLen_le w op hop).trans (le_max_right _ _))
        (Nat.add_le_add_right (h₂.κ_len_le w) 1)) 1
    have hp1 : ∀ u : {u : sh'.Pos // D₂.π u = w},
        ((W₁.pK u.1).ops.map fun op =>
          1 + op.argsLen * ((W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1)).sum ≤
          O₁ * (1 + A * (K₁ * (L₂ + 1) + 1)) := fun u => by
      refine (sum_map_ops_le _ (1 + A * (K₁ * (L₂ + 1) + 1)) _ fun op hop => ?_).trans
        (Nat.mul_le_mul_right _ (h₁.pK_ops_le u.1))
      refine Nat.add_le_add_left (Nat.mul_le_mul
        ((h₁.pK_argsLen_le u.1 op hop).trans (le_max_left _ _)) ?_) 1
      exact Nat.add_le_add_right
        (Nat.mul_le_mul (h₁.κ_len_le u.1) (Nat.add_le_add_right (h₂.μ_len_le w u) 1)) 1
    have hsum : (∑ u : {u : sh'.Pos // D₂.π u = w}, ((W₁.pK u.1).ops.map fun op =>
          1 + op.argsLen * ((W₁.κ u.1).length * ((W₂.μ w u).length + 1) + 1)).sum) ≤
        F₂ * (O₁ * (1 + A * (K₁ * (L₂ + 1) + 1))) := by
      calc _ ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, O₁ * (1 + A * (K₁ * (L₂ + 1) + 1)) :=
            Finset.sum_le_sum fun u _ => hp1 u
        _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * (O₁ * (1 + A * (K₁ * (L₂ + 1) + 1))) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ F₂ * (O₁ * (1 + A * (K₁ * (L₂ + 1) + 1))) :=
            Nat.mul_le_mul_right _ (h₂.fiber_le w)
    exact hle.trans (Nat.add_le_add hp2 hsum)
  pK_argsLen_le w op hop :=
    SymWiredLocalData.comp_pK_argsLen_le W₁ W₂ (max A₁ A₂)
      (fun u op' hop' => (h₁.pK_argsLen_le u op' hop').trans (le_max_left _ _))
      (fun w' op' hop' => (h₂.pK_argsLen_le w' op' hop').trans (le_max_right _ _)) w op hop
  hid_le w := by
    rw [SymWiredLocalData.comp_tau, SymWiredLocalData.comp_pK_numHid]
    have hsum : (∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.τ u.1 + (W₁.pK u.1).numHid)) =
        (∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1) +
          ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.pK u.1).numHid := Finset.sum_add_distrib
    have hadd : (W₂.τ w + ∑ u : {u : sh'.Pos // D₂.π u = w}, W₁.τ u.1) +
        ((W₂.pK w).numHid + ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.pK u.1).numHid) =
        (W₂.τ w + (W₂.pK w).numHid) +
          ∑ u : {u : sh'.Pos // D₂.π u = w}, (W₁.τ u.1 + (W₁.pK u.1).numHid) := by
      rw [hsum]; ring
    rw [hadd]
    refine Nat.add_le_add (h₂.hid_le w) ?_
    calc _ ≤ ∑ _u : {u : sh'.Pos // D₂.π u = w}, H₁ :=
          Finset.sum_le_sum fun u _ => h₁.hid_le u.1
      _ = Fintype.card {u : sh'.Pos // D₂.π u = w} * H₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ F₂ * H₁ := Nat.mul_le_mul_right _ (h₂.fiber_le w)
  maxCount_le w := by
    refine (SymWiredLocalData.comp_pK_maxCount_le W₁ W₂ w).trans ?_
    exact max_le_max (h₂.maxCount_le w) (Finset.sup_le fun u _ => h₁.maxCount_le u.1)

private lemma step_scale_bound {W₀ Wmid W₁ : ℕ} (h1 : Wmid + 1 ≤ W₁ * (W₀ + 1)) :
    (Wmid + 1) ^ 2 * (Nat.clog 2 (Wmid + 2) + 2) ≤
      W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (W₀ + 1) ^ 2 * (Nat.clog 2 (W₀ + 2) + 2) := by
  have hWpos : 0 < W₁ * (W₀ + 1) := by omega
  have hW₁ : 1 ≤ W₁ := Nat.pos_of_mul_pos_right hWpos
  have hsq : (Wmid + 1) ^ 2 ≤ W₁ ^ 2 * (W₀ + 1) ^ 2 := by
    calc (Wmid + 1) ^ 2 ≤ (W₁ * (W₀ + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = W₁ ^ 2 * (W₀ + 1) ^ 2 := by ring
  have hlin : Wmid + 2 ≤ W₁ * (W₀ + 2) + 2 := by
    have hmul : W₁ * (W₀ + 1) + 1 ≤ W₁ * (W₀ + 2) + 2 := by
      have hm : W₁ * (W₀ + 1) ≤ W₁ * (W₀ + 2) := Nat.mul_le_mul_left W₁ (by omega)
      omega
    omega
  have hlog : Nat.clog 2 (Wmid + 2) + 2 ≤
      (Nat.clog 2 W₁ + 2) * (Nat.clog 2 (W₀ + 2) + 2) := by
    have hc := (Nat.clog_mono_right 2 hlin).trans (clog_mul_add_le W₁ (W₀ + 2))
    have hx : 2 ≤ Nat.clog 2 W₁ + 2 := by omega
    have hy : 2 ≤ Nat.clog 2 (W₀ + 2) + 2 := by omega
    have hxy : (Nat.clog 2 W₁ + 2) + (Nat.clog 2 (W₀ + 2) + 2) ≤
        (Nat.clog 2 W₁ + 2) * (Nat.clog 2 (W₀ + 2) + 2) := by nlinarith
    omega
  calc (Wmid + 1) ^ 2 * (Nat.clog 2 (Wmid + 2) + 2)
      ≤ (W₁ ^ 2 * (W₀ + 1) ^ 2) * ((Nat.clog 2 W₁ + 2) * (Nat.clog 2 (W₀ + 2) + 2)) :=
        Nat.mul_le_mul hsq hlog
    _ = W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (W₀ + 1) ^ 2 * (Nat.clog 2 (W₀ + 2) + 2) := by ring

/-- Composition of `StepSymBound` along `SymWidthStep.comp`. -/
theorem StepSymBound.comp {P Q R : LaneBaseGraph → Prop}
    {τ₁ : WidthStep P Q} {τ₂ : WidthStep Q R}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {S₁ : SymWidthStep τ₁ lib trie} {S₂ : SymWidthStep τ₂ lib trie}
    (hρ₂ : 0 ≤ τ₂.ρ) (hκ₁ : 1 ≤ τ₁.κ)
    {F₁ L₁ K₁ O₁ A₁ H₁ M₁ W₁ F₂ L₂ K₂ O₂ A₂ H₂ M₂ W₂ : ℕ}
    (hB₁ : StepSymBound τ₁ S₁ F₁ L₁ K₁ O₁ A₁ H₁ M₁ W₁)
    (hB₂ : StepSymBound τ₂ S₂ F₂ L₂ K₂ O₂ A₂ H₂ M₂ W₂) :
    StepSymBound (τ₁.comp τ₂ hρ₂ hκ₁) (S₁.comp S₂ hρ₂ hκ₁)
      (F₂ * F₁) (L₁ * (L₂ + 1)) 1
      (O₂ * (1 + max A₁ A₂ * (K₂ + 1)) +
        F₂ * (O₁ * (1 + max A₁ A₂ * (K₁ * (L₂ + 1) + 1))))
      (max A₁ A₂)
      (H₂ * W₁ ^ 2 * (Nat.clog 2 W₁ + 2) + F₂ * H₁)
      (max M₁ (M₂ * W₁ ^ 2 * (Nat.clog 2 W₁ + 2)))
      (W₂ * W₁) := by
  let locB : ∀ G hG b (ι : (τ₁.comp τ₂ hρ₂ hκ₁).Idx G hG b),
      LocalSymBound ((S₁.comp S₂ hρ₂ hκ₁).symLoc G hG b ι)
        (F₂ * F₁) (L₁ * (L₂ + 1)) 1
        (O₂ * (1 + max A₁ A₂ * (K₂ + 1)) +
          F₂ * (O₁ * (1 + max A₁ A₂ * (K₁ * (L₂ + 1) + 1))))
        (max A₁ A₂)
        (H₂ * (maxWidth (τ₁.b' G hG b ι.1) + 1) ^ 2 *
          (Nat.clog 2 (maxWidth (τ₁.b' G hG b ι.1) + 2) + 2) +
          F₂ * (H₁ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)))
        (max (M₂ * (maxWidth (τ₁.b' G hG b ι.1) + 1) ^ 2 *
            (Nat.clog 2 (maxWidth (τ₁.b' G hG b ι.1) + 2) + 2))
          (M₁ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))) :=
    fun G hG b ι =>
      let b₁ := τ₁.b' G hG b ι.1
      let h1 : LocalSymBound (S₁.symLoc G hG b ι.1) F₁ L₁ K₁ O₁ A₁
          (H₁ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
          (M₁ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) :=
        ⟨fun w => (Fintype.card_congr (Equiv.refl _)).trans_le (hB₁.fiber_le G hG b ι.1 w),
         hB₁.μ_len_le G hG b ι.1, hB₁.κ_len_le G hG b ι.1,
         hB₁.pK_ops_le G hG b ι.1, hB₁.pK_argsLen_le G hG b ι.1,
         hB₁.hid_le G hG b ι.1, hB₁.maxCount_le G hG b ι.1⟩
      let h2 : LocalSymBound (S₂.symLoc _ (τ₁.next G hG b ι.1) b₁ ι.2) F₂ L₂ K₂ O₂ A₂
          (H₂ * (maxWidth b₁ + 1) ^ 2 * (Nat.clog 2 (maxWidth b₁ + 2) + 2))
          (M₂ * (maxWidth b₁ + 1) ^ 2 * (Nat.clog 2 (maxWidth b₁ + 2) + 2)) :=
        ⟨fun w => (Fintype.card_congr (Equiv.refl _)).trans_le
            (hB₂.fiber_le _ (τ₁.next G hG b ι.1) b₁ ι.2 w),
         hB₂.μ_len_le _ (τ₁.next G hG b ι.1) b₁ ι.2,
         hB₂.κ_len_le _ (τ₁.next G hG b ι.1) b₁ ι.2,
         hB₂.pK_ops_le _ (τ₁.next G hG b ι.1) b₁ ι.2,
         hB₂.pK_argsLen_le _ (τ₁.next G hG b ι.1) b₁ ι.2,
         hB₂.hid_le _ (τ₁.next G hG b ι.1) b₁ ι.2,
         hB₂.maxCount_le _ (τ₁.next G hG b ι.1) b₁ ι.2⟩
      h1.comp h2
  refine ⟨fun G hG b ι w => (Fintype.card_congr (Equiv.refl _)).trans_le
      ((locB G hG b ι).fiber_le w),
    fun G hG b ι w v => (locB G hG b ι).μ_len_le w v,
    fun G hG b ι w => (locB G hG b ι).κ_len_le w,
    fun G hG b ι w => (locB G hG b ι).pK_ops_le w,
    fun G hG b ι w op hop => (locB G hG b ι).pK_argsLen_le w op hop,
    fun G hG b ι w => ?_, fun G hG b ι w => ?_, fun G hG b ι => ?_⟩
  · have hsc : H₂ * ((maxWidth (τ₁.b' G hG b ι.1) + 1) ^ 2 *
        (Nat.clog 2 (maxWidth (τ₁.b' G hG b ι.1) + 2) + 2)) ≤
        H₂ * (W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (maxWidth b + 1) ^ 2 *
          (Nat.clog 2 (maxWidth b + 2) + 2)) :=
      Nat.mul_le_mul_left H₂ (step_scale_bound (hB₁.width_le G hG b ι.1))
    refine ((locB G hG b ι).hid_le w).trans ?_
    calc _ ≤ H₂ * (W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (maxWidth b + 1) ^ 2 *
              (Nat.clog 2 (maxWidth b + 2) + 2)) +
            F₂ * (H₁ * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) :=
          Nat.add_le_add (by simpa [mul_assoc] using hsc) le_rfl
      _ = (H₂ * W₁ ^ 2 * (Nat.clog 2 W₁ + 2) + F₂ * H₁) * (maxWidth b + 1) ^ 2 *
            (Nat.clog 2 (maxWidth b + 2) + 2) := by ring
  · have hsc : M₂ * ((maxWidth (τ₁.b' G hG b ι.1) + 1) ^ 2 *
        (Nat.clog 2 (maxWidth (τ₁.b' G hG b ι.1) + 2) + 2)) ≤
        M₂ * (W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (maxWidth b + 1) ^ 2 *
          (Nat.clog 2 (maxWidth b + 2) + 2)) :=
      Nat.mul_le_mul_left M₂ (step_scale_bound (hB₁.width_le G hG b ι.1))
    have hsc' : M₂ * (maxWidth (τ₁.b' G hG b ι.1) + 1) ^ 2 *
          (Nat.clog 2 (maxWidth (τ₁.b' G hG b ι.1) + 2) + 2) ≤
        M₂ * W₁ ^ 2 * (Nat.clog 2 W₁ + 2) * (maxWidth b + 1) ^ 2 *
          (Nat.clog 2 (maxWidth b + 2) + 2) := by
      simpa [mul_assoc] using hsc
    refine ((locB G hG b ι).maxCount_le w).trans (max_le ?_ ?_)
    · exact hsc'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (hB₂.width_le _ (τ₁.next G hG b ι.1) _ ι.2).trans
      ((Nat.mul_le_mul_left W₂ (hB₁.width_le G hG b ι.1)).trans (le_of_eq (mul_assoc _ _ _).symm))

end CompositionHelpers

/-! ### Degree-4 realization transport -/

section TransportRz

/-- Transport a family of `§2` symbolic realizations along `castDeg4`. -/
def transportSymRz {H' C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M) (hM : 0 < M) (hM' : 0 < M')
    (Rzs : (a : (deg4_matrix_net Dg hM).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg hM) a H' C₀ Csym lib trie) :
    (a : (deg4_matrix_net (castDeg4 h Dg) hM').I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net (castDeg4 h Dg) hM') a H' C₀ Csym lib trie := by
  subst h
  exact Rzs

lemma transportSymRz_toOuter {H' C₀ : ℝ} {Csym : ℕ}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    {M M' : ℕ} (h : M = M') (Dg : Deg4Graph M) (hM : 0 < M) (hM' : 0 < M')
    (Rzs : (a : (deg4_matrix_net Dg hM).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg hM) a H' C₀ Csym lib trie) :
    (fun a => (transportSymRz h Dg hM hM' Rzs a).toOuterWireRealization) =
      transportRz h Dg hM hM' (fun a => (Rzs a).toOuterWireRealization) := by
  subst h
  rfl

end TransportRz

/-! ### Degree and counting helpers for `RestorationData` -/

namespace RestorationData

variable (R : RestorationData)

section Counting

private lemma card_cast_eq {α β : Type*} {F₁ : Fintype α} {F₂ : Fintype β}
    (e : α ≃ β) {n : ℕ} (h : @Fintype.card β F₂ = n) : @Fintype.card α F₁ = n :=
  (@Fintype.card_congr α β F₁ F₂ e).trans h

private lemma card_cast_le {α β : Type*} {F₁ : Fintype α} {F₂ : Fintype β}
    (e : α ≃ β) {n : ℕ} (h : @Fintype.card β F₂ ≤ n) : @Fintype.card α F₁ ≤ n :=
  (@Fintype.card_congr α β F₁ F₂ e).trans_le h

private lemma card_le_of_inj_cast {α β : Type*} {F₁ : Fintype α} {F₂ : Fintype β}
    (f : α → β) (hf : Function.Injective f) {n : ℕ} (h : @Fintype.card β F₂ ≤ n) :
    @Fintype.card α F₁ ≤ n :=
  (@Fintype.card_le_of_injective α β F₁ F₂ f hf).trans h

private def deg4Rev (e : (deg4_matrix_net R.Dg R.d_pos).E) :
    (deg4_matrix_net R.Dg R.d_pos).E :=
  ⟨(e.1.2.1, e.1.1, e.1.2.2), by rw [R.Dg.symm]; exact e.2⟩

private lemma deg4Rev_involutive : Function.Involutive R.deg4Rev := fun _ => rfl

open Classical in
private lemma card_deg4_net_out_le (v : Fin R.G.d) :
    Fintype.card {e : (deg4_matrix_net R.Dg R.d_pos).E //
      (deg4_matrix_net R.Dg R.d_pos).supSrc e = v} ≤ 4 := by
  have h1 : Fintype.card {e : (deg4_matrix_net R.Dg R.d_pos).E //
        (deg4_matrix_net R.Dg R.d_pos).supSrc e = v} ≤
      Fintype.card {jk : Fin R.G.d × Fin 4 // jk.2.val < R.Dg.adjCount v jk.1} := by
    refine Fintype.card_le_of_injective
      (fun e => ⟨(e.1.1.2.1, e.1.1.2.2),
        (congrArg (fun x => e.1.1.2.2.val < R.Dg.adjCount x e.1.1.2.1) e.2).mp e.1.2⟩)
      fun e₁ e₂ h => ?_
    have hj := congrArg (fun z => z.1.1) h
    have hk := congrArg (fun z => z.1.2) h
    exact Subtype.ext (Subtype.ext (Prod.ext (e₁.2.trans e₂.2.symm) (Prod.ext hj hk)))
  have h2 : Fintype.card {jk : Fin R.G.d × Fin 4 // jk.2.val < R.Dg.adjCount v jk.1} ≤
      ∑ j, R.Dg.adjCount v j := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.card_filter]
    calc (Finset.univ.filter fun k : Fin 4 => k.val < R.Dg.adjCount v j).card
        ≤ (Finset.range (R.Dg.adjCount v j)).card :=
          Finset.card_le_card_of_injOn Fin.val
            (by intro k hk; simpa using (Finset.mem_filter.mp hk).2)
            (by intro a _ b _ h; exact Fin.ext h)
      _ = R.Dg.adjCount v j := Finset.card_range _
  exact h1.trans (h2.trans (le_of_eq (R.Dg.row_sum_four v)))

open Classical in
private lemma card_deg4_net_in_le (v : Fin R.G.d) :
    Fintype.card {e : (deg4_matrix_net R.Dg R.d_pos).E //
      (deg4_matrix_net R.Dg R.d_pos).supDst e = v} ≤ 4 := by
  have hle : Fintype.card {e : (deg4_matrix_net R.Dg R.d_pos).E //
        (deg4_matrix_net R.Dg R.d_pos).supDst e = v} ≤
      Fintype.card {e : (deg4_matrix_net R.Dg R.d_pos).E //
        (deg4_matrix_net R.Dg R.d_pos).supSrc e = v} :=
    Fintype.card_le_of_injective
      (fun e => ⟨R.deg4Rev e.1, e.2⟩)
      fun e₁ e₂ h => Subtype.ext (R.deg4Rev_involutive.injective (congrArg Subtype.val h))
  exact hle.trans ((Fintype.card_congr (Equiv.refl _)).trans_le (R.card_deg4_net_out_le v))

private lemma card_deg4_net_E :
    Fintype.card (deg4_matrix_net R.Dg R.d_pos).E = 4 * R.G.d := by
  have hsum := deg4_matrix_edge_sum R.Dg R.d_pos (fun _ _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hR : (∑ i : Fin R.G.d, ∑ j : Fin R.G.d, (R.Dg.adjCount i j : ℝ)) =
      (R.G.d : ℝ) * 4 := by
    have hi : ∀ i : Fin R.G.d,
        (∑ j : Fin R.G.d, (R.Dg.adjCount i j : ℝ)) = (4 : ℝ) := fun i => by
      rw [← Nat.cast_sum, R.Dg.row_sum_four i]
      norm_num
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hR] at hsum
  have hc : (Fintype.card (deg4_matrix_net R.Dg R.d_pos).E : ℝ) = ((4 * R.G.d : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hc

private def tieSrcTieEquiv (p : R.NPos) :
    {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tSrc (.inr t) = p} ≃ Bool × Fin R.G.d where
  toFun t := (t.1.1.1, t.1.2.2)
  invFun q := ⟨((q.1, (p.1.1, p.2)), (p.1.2, q.2)), rfl⟩
  left_inv t := by
    rcases t with ⟨⟨⟨c, ⟨x, g⟩⟩, ⟨i, h⟩⟩, ht⟩
    have hx := congrArg (fun q : R.NPos => q.1.1) ht
    have hi := congrArg (fun q : R.NPos => q.1.2) ht
    have hg := congrArg (fun q : R.NPos => q.2) ht
    dsimp only [tSrc] at hx hi hg
    subst hx hi hg
    rfl
  right_inv _ := rfl

private def tieDstTieEquiv (p : R.NPos) :
    {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tDst (.inr t) = p} ≃ Bool × Fin R.G.d where
  toFun t := (t.1.1.1, t.1.2.1)
  invFun q := ⟨((q.1, (p.1.1, p.2)), (q.2, p.1.2)), rfl⟩
  left_inv t := by
    rcases t with ⟨⟨⟨c, ⟨x, g⟩⟩, ⟨i, h⟩⟩, ht⟩
    have hx := congrArg (fun q : R.NPos => q.1.1) ht
    have hh := congrArg (fun q : R.NPos => q.1.2) ht
    have hg := congrArg (fun q : R.NPos => q.2) ht
    dsimp only [tDst] at hx hh hg
    subst hx hh hg
    rfl
  right_inv _ := rfl

open Classical in
private lemma card_tieState_out (S : LaneState R.G) (p : R.NPos) :
    Fintype.card {e : (R.tieState S).Arc // (R.tieState S).src e = p} = 1 + 2 * R.G.d := by
  have h0 : Fintype.card {e : R.TArc // R.tSrc e = p} = 1 + 2 * R.G.d := by
    rw [card_subtype_sum (fun e : R.TArc => R.tSrc e = p)]
    have h1 : Fintype.card {e : R.G.BaseArc × R.Lane' // R.tSrc (.inl e) = p} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨p, rfl⟩, fun y => Subtype.ext y.2⟩
    have h2 : Fintype.card {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tSrc (.inr t) = p} =
        2 * R.G.d :=
      (Fintype.card_congr (R.tieSrcTieEquiv p)).trans (by simp)
    rw [h1, h2]
  exact card_cast_eq (Equiv.refl {e : R.TArc // R.tSrc e = p}) h0

open Classical in
private lemma card_tieState_in (S : LaneState R.G) (p : R.NPos) :
    Fintype.card {e : (R.tieState S).Arc // (R.tieState S).dst e = p} = 1 + 2 * R.G.d := by
  have h0 : Fintype.card {e : R.TArc // R.tDst e = p} = 1 + 2 * R.G.d := by
    rw [card_subtype_sum (fun e : R.TArc => R.tDst e = p)]
    have h1 : Fintype.card {e : R.G.BaseArc × R.Lane' // R.tDst (.inl e) = p} = 1 := by
      refine Fintype.card_eq_one_iff.2 ⟨⟨R.inExt p, R.tDst_inExt p⟩, fun ⟨⟨a, g⟩, hg⟩ => ?_⟩
      apply Subtype.ext
      have hx := congrArg (fun q : R.NPos => q.1.1) hg
      have hv := congrArg (fun q : R.NPos => q.1.2) hg
      have hlane := congrArg (fun q : R.NPos => q.2) hg
      dsimp only [tDst] at hx hv hlane
      have ha : a = R.G.inBase p.1.1 p.1.2 := by
        have hb := R.G.inBase_dst a
        rw [hx, hv] at hb
        exact hb.symm
      have hgg : g = p.2 + R.displ' (R.G.inBase p.1.1 p.1.2) := by
        rw [← hlane, ha, R.lane'_add_add]
      exact Prod.ext ha hgg
    have h2 : Fintype.card {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tDst (.inr t) = p} =
        2 * R.G.d :=
      (Fintype.card_congr (R.tieDstTieEquiv p)).trans (by simp)
    rw [h1, h2]
  exact card_cast_eq (Equiv.refl {e : R.TArc // R.tDst e = p}) h0

end Counting

/-! ### `restSymLoc` (`restLoc` realized by 5 symbolic moves) and its `LocalSymBound` -/

section RestSymLoc

variable (b : R.G.Arc → ℕ) {H' C₀ : ℝ} {Csym : ℕ}
  {libD : List TermCircuit} {trieD : List PrefixTrieNode}
  (Rzs : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    SymOuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀ Csym libD trieD)
  (hltD : LibTrieOK libD trieD)

/-- Move 2 of `restSymLoc`: symbolic family substitution on `tieState`. -/
noncomputable def restSymMove2
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    SymWiredLocalData
      ((R.tieState (R.zeroSt b)).shape.substLocal
        (R.tiePl b (fun a => (Rzs a).toOuterWireRealization)) ι)
      lib' trie' :=
  (SymWiredLocalData.substFamily
    (fun γ : R.TieGrp => Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2)
    (R.tieState (R.zeroSt b)).shape
    (R.tiePl b (fun a => (Rzs a).toOuterWireRealization)) ι hltD).shiftLib
    lib' trie' libOffD trieOffD hlt' hLibD hTrieD

/-- Full 5-move `SymWiredLocalData` for
`R.restLoc b (fun a => (Rzs a).toOuterWireRealization) ι`. -/
noncomputable def restSymLoc
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOffB libOffD trieOffD : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    SymWiredLocalData (R.restLoc b (fun a => (Rzs a).toOuterWireRealization) ι) lib' trie' :=
  let Rz := fun a => (Rzs a).toOuterWireRealization
  let W₁ := R.tieSymLocalShift b lib' trie' libOffB 0 hlt' hLibB
  let W₂ := R.restSymMove2 b Rzs hltD lib' trie' libOffD trieOffD hlt' hLibD hTrieD ι
  let W₃ := SymWiredLocalData.merge (R.shSubst b Rz ι) (id : R.NPos → R.NPos) hlt'
  let W₄ := SymWiredLocalData.padZero (R.shMerge b Rz ι) R.PadArc R.padSrc R.padDst hlt'
  let W₅ := SymWiredLocalData.toLane (R.shPad b Rz ι) R.newGraph R.restPosEquiv
    (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
    (R.restArcEquiv_dst (R.zeroSt b) Rz ι) hlt'
  W₁.comp (W₂.comp (W₃.comp (W₄.comp W₅)))

private lemma move1_localBound
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i]) :
    LocalSymBound (R.tieSymLocalShift b lib' trie' libOffB 0 hlt' hLibB)
      1 (2 * 2 ^ R.n) 1 (2 * 2 ^ R.n) 2 0 (maxWidth b) where
  fiber_le p := (Fintype.card_congr (Equiv.refl _)).trans_le
    (le_of_eq (R.tieSymLocal_fiberCard b p))
  μ_len_le p v := le_of_eq
    ((R.tieSymLocalShift_μ_length b lib' trie' libOffB 0 hlt' hLibB p v).trans (by rw [R.hD]))
  κ_len_le p := le_of_eq (R.tieSymLocalShift_κ_length b lib' trie' libOffB 0 hlt' hLibB p)
  pK_ops_le p := le_of_eq
    ((R.tieSymLocalShift_pK_ops_length b lib' trie' libOffB 0 hlt' hLibB p).trans (by rw [R.hD]))
  pK_argsLen_le p op hop :=
    R.tieSymLocalShift_pK_argsLen_le b lib' trie' libOffB 0 hlt' hLibB p op hop
  hid_le _ := le_rfl
  maxCount_le p := R.tieSymLocalShift_pK_maxCount_le b lib' trie' libOffB 0 hlt' hLibB p

open Classical in
private lemma card_tiePl_sites (p : R.NPos) :
    Fintype.card {v : (familyLocal fun γ : R.TieGrp =>
        (Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).toOuterWireRealization).V //
      (R.tiePl b (fun a => (Rzs a).toOuterWireRealization)).site v = p} = 2 := by
  let Rz := fun a => (Rzs a).toOuterWireRealization
  let eqV : {v : (familyLocal fun γ : R.TieGrp =>
        Rz fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).V // (R.tiePl b Rz).site v = p} ≃ Bool :=
    { toFun := fun v => v.1.1.1
      invFun := fun c => ⟨⟨(c, (p.1.1, p.2)), p.1.2⟩, rfl⟩
      left_inv := fun v => by
        rcases v with ⟨⟨⟨c, ⟨x, g⟩⟩, i⟩, hv⟩
        have hx := congrArg (fun q : R.NPos => q.1.1) hv
        have hi := congrArg (fun q : R.NPos => q.1.2) hv
        have hg := congrArg (fun q : R.NPos => q.2) hv
        dsimp only [RestorationData.tiePl, FGState.DemandPlacement.toDummy,
          RestorationData.tiePlacement, FGState.DemandPlacement.ofFamily] at hx hi hg
        subst hx hi hg
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr eqV).trans Fintype.card_bool

open Classical in
private lemma card_tiePl_demSrc (p : R.NPos) :
    Fintype.card {i : (familyLocal fun γ : R.TieGrp =>
        (Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).toOuterWireRealization).I //
      (R.tiePl b (fun a => (Rzs a).toOuterWireRealization)).site
        ((familyLocal fun γ : R.TieGrp =>
          (Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).toOuterWireRealization).demSrc i) =
        p} = 2 * R.G.d := by
  let Rz := fun a => (Rzs a).toOuterWireRealization
  let eqI : {i : (familyLocal fun γ : R.TieGrp =>
        Rz fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).I //
      (R.tiePl b Rz).site ((familyLocal fun γ : R.TieGrp =>
        Rz fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).demSrc i) = p} ≃
      {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tSrc (.inr t) = p} :=
    { toFun := fun i => ⟨(i.1.1, i.1.2),
        ((R.tiePl b Rz).site_demSrc i.1).symm.trans i.2⟩
      invFun := fun t => ⟨⟨t.1.1, t.1.2⟩,
        ((R.tiePl b Rz).site_demSrc ⟨t.1.1, t.1.2⟩).trans t.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact (Fintype.card_congr eqI).trans ((Fintype.card_congr (R.tieSrcTieEquiv p)).trans (by simp))

open Classical in
private lemma card_tiePl_demDst (p : R.NPos) :
    Fintype.card {i : (familyLocal fun γ : R.TieGrp =>
        (Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).toOuterWireRealization).I //
      (R.tiePl b (fun a => (Rzs a).toOuterWireRealization)).site
        ((familyLocal fun γ : R.TieGrp =>
          (Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).toOuterWireRealization).demDst i) =
        p} = 2 * R.G.d := by
  let Rz := fun a => (Rzs a).toOuterWireRealization
  let eqI : {i : (familyLocal fun γ : R.TieGrp =>
        Rz fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).I //
      (R.tiePl b Rz).site ((familyLocal fun γ : R.TieGrp =>
        Rz fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2).demDst i) = p} ≃
      {t : R.TieGrp × (Fin R.G.d × Fin R.G.d) // R.tDst (.inr t) = p} :=
    { toFun := fun i => ⟨(i.1.1, i.1.2),
        ((R.tiePl b Rz).site_demDst i.1).symm.trans i.2⟩
      invFun := fun t => ⟨⟨t.1.1, t.1.2⟩, by
        have hs := (R.tiePl b Rz).site_demDst ⟨t.1.1, t.1.2⟩
        exact hs.trans t.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact (Fintype.card_congr eqI).trans ((Fintype.card_congr (R.tieDstTieEquiv p)).trans (by simp))

private lemma tieWd_zeroSt_le (γ : R.TieGrp) (i h : Fin R.G.d) :
    R.tieWd (R.zeroSt b) γ i h ≤ maxWidth b :=
  R.tieWd_le (R.zeroSt b) (fun f => Finset.le_sup (Finset.mem_univ f)) γ i h

private lemma maxDem_tieWd_le (γ : R.TieGrp) :
    maxDem (deg4_matrix_net R.Dg R.d_pos) (fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2) ≤
      maxWidth b :=
  Finset.sup_le fun ih _ => R.tieWd_zeroSt_le b γ ih.1 ih.2

private lemma move2_localBound
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    LocalSymBound (R.restSymMove2 b Rzs hltD lib' trie' libOffD trieOffD hlt' hLibD hTrieD ι)
      1 (4 * 2 ^ R.n + 2) 1
      (2 * (Csym * (1 + Csym * (2 * ((2 ^ R.n) ^ 2 + 4 * 2 ^ R.n) + 1))))
      Csym
      ((4 * 2 ^ R.n + 2 * Csym) * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
      (Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
  let Rz := fun a => (Rzs a).toOuterWireRealization
  let RzsF := fun γ : R.TieGrp => Rzs fun ih => R.tieWd (R.zeroSt b) γ ih.1 ih.2
  let sh := (R.tieState (R.zeroSt b)).shape
  let P := R.tiePl b Rz
  let W₂₀ := SymWiredLocalData.substFamily RzsF sh P ι hltD
  have hbase : LocalSymBound W₂₀ 1 (4 * 2 ^ R.n + 2) 1
      (2 * (Csym * (1 + Csym * (2 * ((2 ^ R.n) ^ 2 + 4 * 2 ^ R.n) + 1))))
      Csym
      ((4 * 2 ^ R.n + 2 * Csym) * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
      (Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      exact (Fintype.card_congr (Equiv.refl _)).trans_le
        (le_of_eq (SymWiredLocalData.substFamily_fiberCard RzsF sh P ι p))
    · intro p v
      refine (SymWiredLocalData.substFamily_μ_length RzsF sh P ι hltD p v).trans_le ?_
      have h1 : Fintype.card {e : sh.Arc // sh.src e = p} = 1 + 2 * R.G.d :=
        card_cast_eq (Equiv.refl _) (R.card_tieState_out (R.zeroSt b) p)
      have h2 : Fintype.card {e : sh.Arc // sh.dst e = p} = 1 + 2 * R.G.d :=
        card_cast_eq (Equiv.refl _) (R.card_tieState_in (R.zeroSt b) p)
      rw [h1, h2, R.hD]
      omega
    · intro p
      exact le_of_eq (SymWiredLocalData.substFamily_κ_length RzsF sh P ι hltD p)
    · intro p
      refine (SymWiredLocalData.substFamily_ops_le RzsF sh P ι hltD p).trans ?_
      have hcardI : Fintype.card (deg4_matrix_net R.Dg R.d_pos).I = R.G.d ^ 2 := by
        change Fintype.card (Fin R.G.d × Fin R.G.d) = R.G.d ^ 2
        rw [Fintype.card_prod, Fintype.card_fin, sq]
      have hterm :
          Csym * (1 + Csym * (2 * (Fintype.card (deg4_matrix_net R.Dg R.d_pos).I +
            Fintype.card (deg4_matrix_net R.Dg R.d_pos).E) + 1)) =
          Csym * (1 + Csym * (2 * ((2 ^ R.n) ^ 2 + 4 * 2 ^ R.n) + 1)) := by
        rw [hcardI, card_cast_eq (Equiv.refl _) R.card_deg4_net_E, R.hD]
      have hsum :
          (∑ _v : {v : (familyLocal fun γ : R.TieGrp => (RzsF γ).toOuterWireRealization).V //
              P.site v = p},
            Csym * (1 + Csym * (2 * (Fintype.card (deg4_matrix_net R.Dg R.d_pos).I +
              Fintype.card (deg4_matrix_net R.Dg R.d_pos).E) + 1))) =
          2 * (Csym * (1 + Csym * (2 * ((2 ^ R.n) ^ 2 + 4 * 2 ^ R.n) + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
          card_cast_eq (Equiv.refl _) (R.card_tiePl_sites b Rzs p)]
        exact congrArg (2 * ·) hterm
      exact le_of_eq hsum
    · intro p op hop
      exact SymWiredLocalData.substFamily_argsLen_le RzsF sh P ι hltD p op hop
    · intro p
      have hτ : W₂₀.τ p ≤ 4 * 2 ^ R.n * maxWidth b := by
        refine (SymWiredLocalData.substFamily_τ_le RzsF sh P ι hltD p).trans ?_
        have hs1 : (∑ i : {i // P.site ((familyLocal fun γ =>
                (RzsF γ).toOuterWireRealization).demSrc i) = p},
              R.tieWd (R.zeroSt b) i.1.1 i.1.2.1 i.1.2.2) ≤ 2 * R.G.d * maxWidth b := by
          calc _ ≤ ∑ _i : {i // P.site ((familyLocal fun γ =>
                  (RzsF γ).toOuterWireRealization).demSrc i) = p}, maxWidth b :=
                Finset.sum_le_sum fun i _ => R.tieWd_zeroSt_le b i.1.1 i.1.2.1 i.1.2.2
            _ = _ := by
                have hcs : Fintype.card {i // P.site ((familyLocal fun γ =>
                    (RzsF γ).toOuterWireRealization).demSrc i) = p} = 2 * R.G.d :=
                  card_cast_eq (Equiv.refl _) (R.card_tiePl_demSrc b Rzs p)
                simp [Finset.sum_const, smul_eq_mul, hcs]
        have hs2 : (∑ i : {i // P.site ((familyLocal fun γ =>
                (RzsF γ).toOuterWireRealization).demDst i) = p},
              R.tieWd (R.zeroSt b) i.1.1 i.1.2.1 i.1.2.2) ≤ 2 * R.G.d * maxWidth b := by
          calc _ ≤ ∑ _i : {i // P.site ((familyLocal fun γ =>
                  (RzsF γ).toOuterWireRealization).demDst i) = p}, maxWidth b :=
                Finset.sum_le_sum fun i _ => R.tieWd_zeroSt_le b i.1.1 i.1.2.1 i.1.2.2
            _ = _ := by
                have hcd : Fintype.card {i // P.site ((familyLocal fun γ =>
                    (RzsF γ).toOuterWireRealization).demDst i) = p} = 2 * R.G.d :=
                  card_cast_eq (Equiv.refl _) (R.card_tiePl_demDst b Rzs p)
                simp [Finset.sum_const, smul_eq_mul, hcd]
        have hsum := Nat.add_le_add hs1 hs2
        refine hsum.trans (le_of_eq ?_)
        rw [R.hD]
        ring
      have hτ' : W₂₀.τ p ≤
          4 * 2 ^ R.n * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by
        have hW1 : maxWidth b ≤ (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by
          have hlog : 1 ≤ Nat.clog 2 (maxWidth b + 2) + 2 := by omega
          have hpow : maxWidth b ≤ (maxWidth b + 1) ^ 2 := by nlinarith
          exact hpow.trans (Nat.le_mul_of_pos_right _ hlog)
        exact hτ.trans ((Nat.mul_le_mul_left _ hW1).trans (le_of_eq (by ring)))
      have hhid : (W₂₀.pK p).numHid ≤
          2 * Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by
        refine (SymWiredLocalData.substFamily_numHid_le RzsF sh P ι hltD p).trans ?_
        have hterm : ∀ v : {v // P.site v = p},
            Csym * (maxDem (deg4_matrix_net R.Dg R.d_pos)
                (fun ih => R.tieWd (R.zeroSt b) v.1.1 ih.1 ih.2) + 1) ^ 2 *
              (Nat.clog 2 (maxDem (deg4_matrix_net R.Dg R.d_pos)
                (fun ih => R.tieWd (R.zeroSt b) v.1.1 ih.1 ih.2) + 2) + 2) ≤
              Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := fun v => by
          have hm := R.maxDem_tieWd_le b v.1.1
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
            (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 2)
        calc _ ≤ ∑ _v : {v // P.site v = p},
              Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) :=
            Finset.sum_le_sum fun v _ => hterm v
          _ = Fintype.card {v // P.site v = p} *
              (Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
            simp [Finset.sum_const, smul_eq_mul]
          _ = 2 * Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by
            have hsite : Fintype.card {v // P.site v = p} = 2 :=
              card_cast_eq (Equiv.refl _) (R.card_tiePl_sites b Rzs p)
            rw [hsite]
            ring
      refine (Nat.add_le_add hτ' hhid).trans (le_of_eq ?_)
      ring
    · intro p
      exact SymWiredLocalData.substFamily_maxCount_le RzsF sh P ι hltD p (maxWidth b)
        fun v => R.maxDem_tieWd_le b v.1.1
  exact hbase.shiftLib lib' trie' libOffD trieOffD hlt' hLibD hTrieD

open Classical in
private lemma shSubst_outDeg_le (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (ι : R.TieIdx (R.zeroSt b) Rz) (p : R.NPos) :
    Fintype.card {e : (R.shSubst b Rz ι).Arc // (R.shSubst b Rz ι).src e = p} ≤ 9 := by
  refine (Fintype.card_congr (Equiv.refl _)).trans_le ?_
  rw [card_subtype_sum (fun e : (R.tiePl b Rz).NewArc ι => (R.shSubst b Rz ι).src e = p)]
  have h1 : Fintype.card {e : (R.tiePl b Rz).NonDem //
      (R.tieState (R.zeroSt b)).shape.src e.1 = p} ≤ 1 := by
    have hinj : Fintype.card {e : (R.tiePl b Rz).NonDem //
          (R.tieState (R.zeroSt b)).shape.src e.1 = p} ≤
        Fintype.card {e : R.G.BaseArc × R.Lane' // R.tSrc (.inl e) = p} := by
      refine Fintype.card_le_of_injective
        (fun e => match h : e.1.1 with
          | .inl ag => ⟨ag, by have hs := e.2; rw [h] at hs; exact hs⟩
          | .inr t => absurd ⟨⟨t.1, t.2⟩, h.symm⟩ e.1.2)
        fun e₁ e₂ he => ?_
      apply Subtype.ext
      apply Subtype.ext
      rcases e₁ with ⟨⟨e₁a, h₁⟩, _⟩
      rcases e₁a with ag₁ | t₁
      · rcases e₂ with ⟨⟨e₂a, h₂⟩, _⟩
        rcases e₂a with ag₂ | t₂
        · exact congrArg Sum.inl (congrArg Subtype.val he)
        · exact absurd ⟨⟨t₂.1, t₂.2⟩, rfl⟩ h₂
      · exact absurd ⟨⟨t₁.1, t₁.2⟩, rfl⟩ h₁
    exact hinj.trans (le_of_eq (Fintype.card_eq_one_iff.2 ⟨⟨p, rfl⟩, fun y => Subtype.ext y.2⟩))
  have h2 : Fintype.card {se : Σ γ : R.TieGrp, (deg4_matrix_net R.Dg R.d_pos).E //
      (R.tiePl b Rz).site ((familyLocal fun γ => Rz fun ih =>
        R.tieWd (R.zeroSt b) γ ih.1 ih.2).supSrc ι se) = p} ≤ 8 := by
    have hinj : Fintype.card {se : Σ γ : R.TieGrp, (deg4_matrix_net R.Dg R.d_pos).E //
          (R.tiePl b Rz).site ((familyLocal fun γ => Rz fun ih =>
            R.tieWd (R.zeroSt b) γ ih.1 ih.2).supSrc ι se) = p} ≤
        Fintype.card (Bool × {e : (deg4_matrix_net R.Dg R.d_pos).E //
          (deg4_matrix_net R.Dg R.d_pos).supSrc e = p.1.2}) := by
      refine Fintype.card_le_of_injective
        (fun se => (se.1.1.1, ⟨se.1.2, congrArg (fun q : R.NPos => q.1.2) se.2⟩))
        fun se₁ se₂ h => ?_
      have hc := congrArg Prod.fst h
      have he := congrArg (fun z => z.2.1) h
      rcases se₁ with ⟨⟨⟨c₁, ⟨x₁, g₁⟩⟩, e₁⟩, h₁⟩
      rcases se₂ with ⟨⟨⟨c₂, ⟨x₂, g₂⟩⟩, e₂⟩, h₂⟩
      have hx₁ := congrArg (fun q : R.NPos => q.1.1) h₁
      have hg₁ := congrArg (fun q : R.NPos => q.2) h₁
      have hx₂ := congrArg (fun q : R.NPos => q.1.1) h₂
      have hg₂ := congrArg (fun q : R.NPos => q.2) h₂
      dsimp only at hc he hx₁ hg₁ hx₂ hg₂
      subst hc he
      have hx : x₁ = x₂ := hx₁.trans hx₂.symm
      have hg : g₁ = g₂ := hg₁.trans hg₂.symm
      subst hx hg
      rfl
    refine hinj.trans ?_
    rw [Fintype.card_prod, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (R.card_deg4_net_out_le p.1.2)
  exact Nat.add_le_add h1 h2

open Classical in
private lemma shSubst_inDeg_le (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (ι : R.TieIdx (R.zeroSt b) Rz) (p : R.NPos) :
    Fintype.card {e : (R.shSubst b Rz ι).Arc // (R.shSubst b Rz ι).dst e = p} ≤ 9 := by
  refine (Fintype.card_congr (Equiv.refl _)).trans_le ?_
  rw [card_subtype_sum (fun e : (R.tiePl b Rz).NewArc ι => (R.shSubst b Rz ι).dst e = p)]
  have h1 : Fintype.card {e : (R.tiePl b Rz).NonDem //
      (R.tieState (R.zeroSt b)).shape.dst e.1 = p} ≤ 1 := by
    have hinj : Fintype.card {e : (R.tiePl b Rz).NonDem //
          (R.tieState (R.zeroSt b)).shape.dst e.1 = p} ≤
        Fintype.card {e : R.G.BaseArc × R.Lane' // R.tDst (.inl e) = p} := by
      refine Fintype.card_le_of_injective
        (fun e => match h : e.1.1 with
          | .inl ag => ⟨ag, by have hs := e.2; rw [h] at hs; exact hs⟩
          | .inr t => absurd ⟨⟨t.1, t.2⟩, h.symm⟩ e.1.2)
        fun e₁ e₂ he => ?_
      apply Subtype.ext
      apply Subtype.ext
      rcases e₁ with ⟨⟨e₁a, h₁⟩, _⟩
      rcases e₁a with ag₁ | t₁
      · rcases e₂ with ⟨⟨e₂a, h₂⟩, _⟩
        rcases e₂a with ag₂ | t₂
        · exact congrArg Sum.inl (congrArg Subtype.val he)
        · exact absurd ⟨⟨t₂.1, t₂.2⟩, rfl⟩ h₂
      · exact absurd ⟨⟨t₁.1, t₁.2⟩, rfl⟩ h₁
    have hcard : Fintype.card {e : R.G.BaseArc × R.Lane' // R.tDst (.inl e) = p} = 1 := by
      refine Fintype.card_eq_one_iff.2 ⟨⟨R.inExt p, R.tDst_inExt p⟩, fun ⟨⟨a, g⟩, hg⟩ => ?_⟩
      apply Subtype.ext
      have hx := congrArg (fun q : R.NPos => q.1.1) hg
      have hv := congrArg (fun q : R.NPos => q.1.2) hg
      have hlane := congrArg (fun q : R.NPos => q.2) hg
      dsimp only [tDst] at hx hv hlane
      have ha : a = R.G.inBase p.1.1 p.1.2 := by
        have hb := R.G.inBase_dst a
        rw [hx, hv] at hb
        exact hb.symm
      have hgg : g = p.2 + R.displ' (R.G.inBase p.1.1 p.1.2) := by
        rw [← hlane, ha, R.lane'_add_add]
      exact Prod.ext ha hgg
    exact hinj.trans (le_of_eq hcard)
  have h2 : Fintype.card {se : Σ γ : R.TieGrp, (deg4_matrix_net R.Dg R.d_pos).E //
      (R.tiePl b Rz).site ((familyLocal fun γ => Rz fun ih =>
        R.tieWd (R.zeroSt b) γ ih.1 ih.2).supDst ι se) = p} ≤ 8 := by
    have hinj : Fintype.card {se : Σ γ : R.TieGrp, (deg4_matrix_net R.Dg R.d_pos).E //
          (R.tiePl b Rz).site ((familyLocal fun γ => Rz fun ih =>
            R.tieWd (R.zeroSt b) γ ih.1 ih.2).supDst ι se) = p} ≤
        Fintype.card (Bool × {e : (deg4_matrix_net R.Dg R.d_pos).E //
          (deg4_matrix_net R.Dg R.d_pos).supDst e = p.1.2}) := by
      refine Fintype.card_le_of_injective
        (fun se => (se.1.1.1, ⟨se.1.2, congrArg (fun q : R.NPos => q.1.2) se.2⟩))
        fun se₁ se₂ h => ?_
      have hc := congrArg Prod.fst h
      have he := congrArg (fun z => z.2.1) h
      rcases se₁ with ⟨⟨⟨c₁, ⟨x₁, g₁⟩⟩, e₁⟩, h₁⟩
      rcases se₂ with ⟨⟨⟨c₂, ⟨x₂, g₂⟩⟩, e₂⟩, h₂⟩
      have hx₁ := congrArg (fun q : R.NPos => q.1.1) h₁
      have hg₁ := congrArg (fun q : R.NPos => q.2) h₁
      have hx₂ := congrArg (fun q : R.NPos => q.1.1) h₂
      have hg₂ := congrArg (fun q : R.NPos => q.2) h₂
      dsimp only at hc he hx₁ hg₁ hx₂ hg₂
      subst hc he
      have hx : x₁ = x₂ := hx₁.trans hx₂.symm
      have hg : g₁ = g₂ := hg₁.trans hg₂.symm
      subst hx hg
      rfl
    refine hinj.trans ?_
    rw [Fintype.card_prod, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (R.card_deg4_net_in_le p.1.2)
  exact Nat.add_le_add h1 h2

private lemma supEdge_width_le (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (hH : 0 ≤ H') (hC : 0 ≤ C₀) (ι : R.TieIdx (R.zeroSt b) Rz)
    (γ : R.TieGrp) (e : (deg4_matrix_net R.Dg R.d_pos).E) :
    (ι γ).1.1 + (ι γ).1.2 e ≤ restWidthConst R.n H' C₀ * (maxWidth b + 1) := by
  have hW : ∀ f, (R.zeroSt b).b f ≤ maxWidth b := fun f => Finset.le_sup (Finset.mem_univ f)
  have hd : (R.G.d : ℝ) = (2 : ℝ) ^ R.n := by rw [R.hD]; push_cast; ring
  have hX : 0 ≤ H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀ := by positivity
  have h1 := R.supWd_sq_le (R.zeroSt b) Rz ι γ e
  have h2 := mul_le_mul_of_nonneg_left (R.sum_tieWd_sq_le (R.zeroSt b) hW γ) hH
  rw [hd] at h2
  have hW0 : (0 : ℝ) ≤ (maxWidth b : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ ((2 : ℝ) ^ R.n) ^ 2 := sq_nonneg _
  have h3 : H' * (((2 : ℝ) ^ R.n) ^ 2 * (maxWidth b : ℝ) ^ 2) + C₀ ≤
      (H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀) * ((maxWidth b : ℝ) + 1) ^ 2 := by
    have hHD : 0 ≤ H' * ((2 : ℝ) ^ R.n) ^ 2 := mul_nonneg hH hD0
    nlinarith
  have hv : (ι γ).1.1 + (ι γ).1.2 e ≤
      ⌈Real.sqrt (H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀)⌉₊ * (maxWidth b + 1) :=
    le_ceil_sqrt_mul (v := (ι γ).1.1 + (ι γ).1.2 e) (W := maxWidth b) hX
      (h1.trans ((add_le_add h2 le_rfl).trans h3))
  calc (ι γ).1.1 + (ι γ).1.2 e
      ≤ ⌈Real.sqrt (H' * ((2 : ℝ) ^ R.n) ^ 2 + C₀)⌉₊ * (maxWidth b + 1) := hv
    _ ≤ restWidthConst R.n H' C₀ * (maxWidth b + 1) := by
      unfold restWidthConst
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

private def mergeHostMap (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (ι : R.TieIdx (R.zeroSt b) Rz) (p : R.NPos)
    (e : SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p) :
    Bool × {f : (deg4_matrix_net R.Dg R.d_pos).E //
      (deg4_matrix_net R.Dg R.d_pos).supSrc f = p.1.2} :=
  match h : e.1.1 with
  | .inl ⟨.inl ag, hd⟩ =>
    let hl : (R.shSubst b Rz ι).src (.inl ⟨.inl ag, hd⟩) =
        (R.shSubst b Rz ι).dst (.inl ⟨.inl ag, hd⟩) := by
      have hl₀ := e.1.2
      change (R.shSubst b Rz ι).src e.1.1 = (R.shSubst b Rz ι).dst e.1.1 at hl₀
      rw [h] at hl₀
      exact hl₀
    absurd (congrArg (fun q : R.NPos => q.1.1) hl).symm (R.G.loopless ag.1)
  | .inl ⟨.inr t, hd⟩ => absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
  | .inr se => (se.1.1, ⟨se.2, congrArg (fun q : R.NPos => q.1.2)
      ((congrArg (R.shSubst b Rz ι).src h).symm.trans e.2)⟩)

private lemma mergeHostMap_inj (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (ι : R.TieIdx (R.zeroSt b) Rz) (p : R.NPos) :
    Function.Injective (R.mergeHostMap b Rz ι p) := fun e₁ e₂ h => by
  rcases e₁ with ⟨⟨e₁a, hl₁⟩, hs₁⟩
  rcases e₁a with ⟨ag₁ | t₁, hd₁⟩ | ⟨⟨c₁, ⟨x₁, g₁⟩⟩, f₁⟩
  · exact absurd (congrArg (fun q : R.NPos => q.1.1) hl₁).symm (R.G.loopless ag₁.1)
  · exact absurd ⟨⟨t₁.1, t₁.2⟩, rfl⟩ hd₁
  · rcases e₂ with ⟨⟨e₂a, hl₂⟩, hs₂⟩
    rcases e₂a with ⟨ag₂ | t₂, hd₂⟩ | ⟨⟨c₂, ⟨x₂, g₂⟩⟩, f₂⟩
    · exact absurd (congrArg (fun q : R.NPos => q.1.1) hl₂).symm (R.G.loopless ag₂.1)
    · exact absurd ⟨⟨t₂.1, t₂.2⟩, rfl⟩ hd₂
    · have hc : c₁ = c₂ := congrArg Prod.fst h
      have hf : f₁ = f₂ := congrArg (fun z => z.2.1) h
      have hx₁ : x₁ = p.1.1 := congrArg (fun q : R.NPos => q.1.1) hs₁
      have hg₁ : g₁ = p.2 := congrArg (fun q : R.NPos => q.2) hs₁
      have hx₂ : x₂ = p.1.1 := congrArg (fun q : R.NPos => q.1.1) hs₂
      have hg₂ : g₂ = p.2 := congrArg (fun q : R.NPos => q.2) hs₂
      subst hc hf
      have hx : x₁ = x₂ := hx₁.trans hx₂.symm
      have hg : g₁ = g₂ := hg₁.trans hg₂.symm
      subst hx hg
      rfl

private lemma mergeTau_le (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
    OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (hH : 0 ≤ H') (hC : 0 ≤ C₀) (ι : R.TieIdx (R.zeroSt b) Rz) (p : R.NPos) :
    SymWiredLocalData.mergeTau (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p ≤
      8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) := by
  have hcard : Fintype.card
      (SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p) ≤ 8 := by
    classical
    have hmul : Fintype.card (Bool × {f : (deg4_matrix_net R.Dg R.d_pos).E //
        (deg4_matrix_net R.Dg R.d_pos).supSrc f = p.1.2}) ≤ 8 := by
      rw [Fintype.card_prod, Fintype.card_bool]
      exact Nat.mul_le_mul_left 2
        (card_cast_le (Equiv.refl _) (R.card_deg4_net_out_le p.1.2))
    exact card_le_of_inj_cast (R.mergeHostMap b Rz ι p) (R.mergeHostMap_inj b Rz ι p) hmul
  have hterm : ∀ e : SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι)
        (id : R.NPos → R.NPos) p,
      (R.shSubst b Rz ι).b e.1.1 ≤ restWidthConst R.n H' C₀ * (maxWidth b + 1) := fun e => by
    rcases he : e.1.1 with ⟨ag | t, hd⟩ | ⟨γ, f⟩
    · have hl := e.1.2
      rw [he] at hl
      exact absurd (congrArg (fun q : R.NPos => q.1.1) hl).symm (R.G.loopless ag.1)
    · exact absurd ⟨⟨t.1, t.2⟩, rfl⟩ hd
    · exact R.supEdge_width_le b Rz hH hC ι γ f
  unfold SymWiredLocalData.mergeTau
  calc (∑ e : SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p,
        (R.shSubst b Rz ι).b e.1.1)
      ≤ ∑ _e : SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p,
          restWidthConst R.n H' C₀ * (maxWidth b + 1) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = Fintype.card
          (SymWiredLocalData.MergeHostArc (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p) *
          (restWidthConst R.n H' C₀ * (maxWidth b + 1)) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ 8 * (restWidthConst R.n H' C₀ * (maxWidth b + 1)) := Nat.mul_le_mul_right _ hcard
    _ = 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) := by ring

private lemma move3_localBound (hH : 0 ≤ H') (hC : 0 ≤ C₀)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (hlt' : LibTrieOK lib' trie')
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    LocalSymBound
      (SymWiredLocalData.merge (R.shSubst b (fun a => (Rzs a).toOuterWireRealization) ι)
        (id : R.NPos → R.NPos) hlt')
      1 18 0 0 0 (8 * restWidthConst R.n H' C₀ * (maxWidth b + 1)) 0 where
  fiber_le p := (Fintype.card_congr (Equiv.refl _)).trans_le
    (le_of_eq (card_fiber_equiv (Equiv.refl R.NPos) p))
  μ_len_le p v := by
    let Rz := fun a => (Rzs a).toOuterWireRealization
    let p' : R.NPos := v.1
    refine (SymWiredLocalData.merge_μ_length (R.shSubst b Rz ι) (id : R.NPos → R.NPos) hlt' p
      v).trans_le ?_
    exact Nat.add_le_add
      (card_cast_le (Equiv.refl _) (R.shSubst_outDeg_le b Rz ι p'))
      (card_cast_le (Equiv.refl _) (R.shSubst_inDeg_le b Rz ι p'))
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le p := by
    let Rz := fun a => (Rzs a).toOuterWireRealization
    change SymWiredLocalData.mergeTau (R.shSubst b Rz ι) (id : R.NPos → R.NPos) p + 0 ≤ _
    rw [Nat.add_zero]
    exact R.mergeTau_le b Rz hH hC ι p
  maxCount_le _ := le_rfl

private lemma move4_localBound
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (hlt' : LibTrieOK lib' trie')
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    LocalSymBound
      (SymWiredLocalData.padZero (R.shMerge b (fun a => (Rzs a).toOuterWireRealization) ι)
        R.PadArc R.padSrc R.padDst hlt')
      1 18 0 0 0 0 0 where
  fiber_le p := (Fintype.card_congr (Equiv.refl _)).trans_le
    (le_of_eq (card_fiber_equiv (Equiv.refl R.NPos) p))
  μ_len_le p v := by
    let Rz := fun a => (Rzs a).toOuterWireRealization
    refine (SymWiredLocalData.padZero_μ_length (R.shMerge b Rz ι) R.PadArc R.padSrc R.padDst
      hlt' p v).trans_le ?_
    let fOut : {e : (R.shMerge b Rz ι).Arc // (R.shMerge b Rz ι).src e = p} →
        {e : (R.shSubst b Rz ι).Arc // (R.shSubst b Rz ι).src e = p} :=
      fun e => ⟨e.1.1, e.2⟩
    let fIn : {e : (R.shMerge b Rz ι).Arc // (R.shMerge b Rz ι).dst e = p} →
        {e : (R.shSubst b Rz ι).Arc // (R.shSubst b Rz ι).dst e = p} :=
      fun e => ⟨e.1.1, e.2⟩
    have hinjOut : Function.Injective fOut := fun e₁ e₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
    have hinjIn : Function.Injective fIn := fun e₁ e₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
    have ho : Fintype.card {e : (R.shMerge b Rz ι).Arc // (R.shMerge b Rz ι).src e = p} ≤ 9 :=
      card_le_of_inj_cast fOut hinjOut (R.shSubst_outDeg_le b Rz ι p)
    have hi : Fintype.card {e : (R.shMerge b Rz ι).Arc // (R.shMerge b Rz ι).dst e = p} ≤ 9 :=
      card_le_of_inj_cast fIn hinjIn (R.shSubst_inDeg_le b Rz ι p)
    exact Nat.add_le_add ho hi
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by cases hop
  hid_le _ := le_rfl
  maxCount_le _ := by
    change (emptySymProg 0 lib' trie').maxCount ≤ 0
    simp [SymbolicTermProg.maxCount, emptySymProg]

private lemma move5_localBound
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (hlt' : LibTrieOK lib' trie')
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    LocalSymBound
      (SymWiredLocalData.toLane (R.shPad b (fun a => (Rzs a).toOuterWireRealization) ι)
        R.newGraph R.restPosEquiv
        (R.restArcEquiv (R.zeroSt b) (fun a => (Rzs a).toOuterWireRealization) ι)
        (R.restArcEquiv_src (R.zeroSt b) (fun a => (Rzs a).toOuterWireRealization) ι)
        (R.restArcEquiv_dst (R.zeroSt b) (fun a => (Rzs a).toOuterWireRealization) ι) hlt')
      1 128 0 0 0 0 0 where
  fiber_le p := (Fintype.card_congr (Equiv.refl _)).trans_le
    (le_of_eq (card_fiber_equiv R.restPosEquiv p))
  μ_len_le p v := by
    let Rz := fun a => (Rzs a).toOuterWireRealization
    refine (SymWiredLocalData.toLane_μ_length (R.shPad b Rz ι) R.newGraph R.restPosEquiv
      (R.restArcEquiv (R.zeroSt b) Rz ι) (R.restArcEquiv_src (R.zeroSt b) Rz ι)
      (R.restArcEquiv_dst (R.zeroSt b) Rz ι) hlt' p v).trans_le ?_
    let eArc := R.restArcEquiv (R.zeroSt b) Rz ι
    have hs : Fintype.card {e : (R.shPad b Rz ι).Arc // (R.shPad b Rz ι).src e =
        R.restPosEquiv.symm p} = R.newGraph.d := by
      have heq : {e : (R.shPad b Rz ι).Arc // (R.shPad b Rz ι).src e = R.restPosEquiv.symm p} ≃
          {f : R.newGraph.Arc // R.newGraph.arcSrc f = p} :=
        { toFun := fun e => ⟨eArc e.1,
            (R.restArcEquiv_src (R.zeroSt b) Rz ι e.1).trans
              (by rw [show (R.paddedState (R.zeroSt b) Rz ι).src e.1 =
                (R.shPad b Rz ι).src e.1 from rfl, e.2]; exact Equiv.apply_symm_apply _ _)⟩
          invFun := fun f => ⟨eArc.symm f.1, by
            have h := R.restArcEquiv_src (R.zeroSt b) Rz ι (eArc.symm f.1)
            have ha : R.restArcEquiv (R.zeroSt b) Rz ι (eArc.symm f.1) = f.1 :=
              Equiv.apply_symm_apply eArc f.1
            rw [ha, f.2] at h
            exact R.restPosEquiv.injective h.symm⟩
          left_inv := fun e => Subtype.ext (eArc.symm_apply_apply e.1)
          right_inv := fun f => Subtype.ext (eArc.apply_symm_apply f.1) }
      exact (Fintype.card_congr heq).trans (card_arcSrc_eq p)
    have ht : Fintype.card {e : (R.shPad b Rz ι).Arc // (R.shPad b Rz ι).dst e =
        R.restPosEquiv.symm p} = R.newGraph.d := by
      have heq : {e : (R.shPad b Rz ι).Arc // (R.shPad b Rz ι).dst e = R.restPosEquiv.symm p} ≃
          {f : R.newGraph.Arc // R.newGraph.arcDst f = p} :=
        { toFun := fun e => ⟨eArc e.1,
            (R.restArcEquiv_dst (R.zeroSt b) Rz ι e.1).trans
              (by rw [show (R.paddedState (R.zeroSt b) Rz ι).dst e.1 =
                (R.shPad b Rz ι).dst e.1 from rfl, e.2]; exact Equiv.apply_symm_apply _ _)⟩
          invFun := fun f => ⟨eArc.symm f.1, by
            have h := R.restArcEquiv_dst (R.zeroSt b) Rz ι (eArc.symm f.1)
            have ha : R.restArcEquiv (R.zeroSt b) Rz ι (eArc.symm f.1) = f.1 :=
              Equiv.apply_symm_apply eArc f.1
            rw [ha, f.2] at h
            exact R.restPosEquiv.injective h.symm⟩
          left_inv := fun e => Subtype.ext (eArc.symm_apply_apply e.1)
          right_inv := fun f => Subtype.ext (eArc.apply_symm_apply f.1) }
      exact (Fintype.card_congr heq).trans (card_arcDst_eq p)
    rw [hs, ht, R.newGraph_d]
  κ_len_le _ := le_rfl
  pK_ops_le _ := le_rfl
  pK_argsLen_le _ _ hop := by simp [SymWiredLocalData.toLane, SymWiredLocalData.ofArcEquiv,
    SymWiredLocalData.ofEquiv, emptySymProg] at hop
  hid_le _ := le_rfl
  maxCount_le _ := le_rfl

end RestSymLoc

end RestorationData

/-! ### Uniform restoration constants, `restSymWidthStep`, and `raiseRestSymWidthStep` -/

/-- `μ`-slice length bound for the `§6` restoration step at degree `2^n`. -/
def restLμ (n : ℕ) : ℕ :=
  2 * 2 ^ n * ((4 * 2 ^ n + 2) * 41815 + 1)

/-- Operation count bound for the `§6` restoration step at degree `2^n` and template constant
`Csym`. -/
def restKops (n Csym : ℕ) : ℕ :=
  2 * (Csym * (1 + Csym * (2 * ((2 ^ n) ^ 2 + 4 * 2 ^ n) + 1))) *
      (1 + Csym * 41816) * (1 + max 2 Csym * 2) +
    2 * 2 ^ n * (1 + max 2 Csym * ((4 * 2 ^ n + 2) * 41815 + 2))

/-- Hidden-bit quadratic coefficient for the `§6` restoration step. -/
noncomputable def restHc (n : ℕ) (H' C₀ : ℝ) (Csym : ℕ) : ℕ :=
  8 * restWidthConst n H' C₀ + 4 * 2 ^ n + 2 * Csym

/-- Repetition-count quadratic coefficient for the `§6` restoration step. -/
def restMc (Csym : ℕ) : ℕ := max 1 Csym

section RestTransport

noncomputable def restSymLocTransport (R : RestorationData) (b : R.G.Arc → ℕ)
    {H' C₀ : ℝ} {Csym : ℕ} {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀ Csym libD trieD)
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (hRz : (fun a => (Rzs a).toOuterWireRealization) = Rz)
    (hltD : LibTrieOK libD trieD)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) Rz) :
    SymWiredLocalData (R.restLoc b Rz ι) lib' trie' := by
  subst hRz
  exact R.restSymLoc b Rzs hltD lib' trie' libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD ι

private lemma restSymLoc_localBound (R : RestorationData) (b : R.G.Arc → ℕ)
    {H' C₀ : ℝ} (hH : 0 ≤ H') (hC : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀ Csym libD trieD)
    (hltD : LibTrieOK libD trieD)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) fun a => (Rzs a).toOuterWireRealization) :
    LocalSymBound (R.restSymLoc b Rzs hltD lib' trie' libOffB libOffD trieOffD hlt' hLibB
        hLibD hTrieD ι)
      1 (restLμ R.n) 1 (restKops R.n Csym) (max 2 Csym)
      (restHc R.n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
      (restMc Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
  let b₁ := R.move1_localBound b lib' trie' libOffB hlt' hLibB
  let b₂ := R.move2_localBound b Rzs hltD lib' trie' libOffD trieOffD hlt' hLibD hTrieD ι
  let b₃ := R.move3_localBound b Rzs hH hC lib' trie' hlt' ι
  let b₄ := R.move4_localBound b Rzs lib' trie' hlt' ι
  let b₅ := R.move5_localBound b Rzs lib' trie' hlt' ι
  let b₄₅ := b₄.comp b₅
  let b₃₅ := b₃.comp b₄₅
  let b₂₅ := b₂.comp b₃₅
  let b₁₅ := b₁.comp b₂₅
  refine b₁₅.mono (by norm_num) ?_ le_rfl ?_ (by simp) ?_ ?_
  · exact le_rfl
  · dsimp only [restKops]
    rw [show max Csym (max 0 (max 0 0)) = Csym by simp]
    exact le_of_eq (by ring)
  · have hm3 : 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) ≤
        8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) ^ 2 *
          (Nat.clog 2 (maxWidth b + 2) + 2) := by
      have h1 : maxWidth b + 1 ≤ (maxWidth b + 1) ^ 2 := by nlinarith
      have hlog : 1 ≤ Nat.clog 2 (maxWidth b + 2) + 2 := by omega
      calc 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1)
          ≤ 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) ^ 2 :=
            Nat.mul_le_mul_left _ h1
        _ ≤ 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) ^ 2 *
              (Nat.clog 2 (maxWidth b + 2) + 2) := Nat.le_mul_of_pos_right _ hlog
    dsimp only [restHc]
    calc _ = 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) +
            (4 * 2 ^ R.n + 2 * Csym) * (maxWidth b + 1) ^ 2 *
              (Nat.clog 2 (maxWidth b + 2) + 2) := by ring
      _ ≤ 8 * restWidthConst R.n H' C₀ * (maxWidth b + 1) ^ 2 *
            (Nat.clog 2 (maxWidth b + 2) + 2) +
            (4 * 2 ^ R.n + 2 * Csym) * (maxWidth b + 1) ^ 2 *
              (Nat.clog 2 (maxWidth b + 2) + 2) := Nat.add_le_add_right hm3 _
      _ = (8 * restWidthConst R.n H' C₀ + 4 * 2 ^ R.n + 2 * Csym) *
            (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by ring
  · have hm1 : maxWidth b ≤ 1 * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2) := by
      have h1 : maxWidth b ≤ (maxWidth b + 1) ^ 2 := by nlinarith
      have hlog : 1 ≤ Nat.clog 2 (maxWidth b + 2) + 2 := by omega
      have h2 := h1.trans (Nat.le_mul_of_pos_right _ hlog)
      simpa [one_mul, mul_assoc] using h2
    dsimp only [restMc]
    refine max_le (max_le (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (Nat.zero_le _))) ?_) ?_
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 Csym))
    · exact hm1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 1 Csym)))

private lemma restSymLocTransport_localBound (R : RestorationData) (b : R.G.Arc → ℕ)
    {H' C₀ : ℝ} (hH : 0 ≤ H') (hC : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀ Csym libD trieD)
    (Rz : (a : (deg4_matrix_net R.Dg R.d_pos).I → ℕ) →
      OuterWireRealization (deg4_matrix_net R.Dg R.d_pos) a H' C₀)
    (hRz : (fun a => (Rzs a).toOuterWireRealization) = Rz)
    (hltD : LibTrieOK libD trieD)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD))
    (ι : R.TieIdx (R.zeroSt b) Rz) :
    LocalSymBound (restSymLocTransport R b Rzs Rz hRz hltD lib' trie' libOffB libOffD trieOffD
        hlt' hLibB hLibD hTrieD ι)
      1 (restLμ R.n) 1 (restKops R.n Csym) (max 2 Csym)
      (restHc R.n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
      (restMc Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) := by
  subst hRz
  exact restSymLoc_localBound R b hH hC Rzs hltD lib' trie' libOffB libOffD trieOffD hlt' hLibB
    hLibD hTrieD ι

end RestTransport

/-- Symbolic realization of `restWidthStep n L' hn Dg (fun a => (Rzs a).toOuterWireRealization)`
over `(lib', trie')`. -/
noncomputable def restSymWidthStep (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} {Csym : ℕ} {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD trieD)
    (hltD : LibTrieOK libD trieD)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD)) :
    SymWidthStep (restWidthStep n L' hn Dg fun a => (Rzs a).toOuterWireRealization)
      lib' trie' where
  symLoc G hG b ι :=
    let R := restData n L' hn Dg G hG
    let Rzs' := transportSymRz hG.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
    restSymLocTransport R b Rzs'
      (transportRz hG.1.symm Dg (two_pow_pos_nat n) R.d_pos
        fun a => (Rzs a).toOuterWireRealization)
      (transportSymRz_toOuter hG.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
      hltD lib' trie' libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD ι

/-- Uniform step-level symbolic bounds for `restSymWidthStep`. -/
theorem restSymWidthStep_bound (n L' : ℕ) (hn : 2 ≤ n) (Dg : Deg4Graph (2 ^ n))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ}
    {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat n)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat n)) a H' C₀ Csym libD trieD)
    (hltD : LibTrieOK libD trieD)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD)) :
    StepSymBound (restWidthStep n L' hn Dg fun a => (Rzs a).toOuterWireRealization)
      (restSymWidthStep n L' hn Dg Rzs hltD lib' trie' libOffB libOffD trieOffD hlt'
        hLibB hLibD hTrieD)
      1 (restLμ n) 1 (restKops n Csym) (max 2 Csym)
      (restHc n H' C₀ Csym) (restMc Csym) (restWidthConst n H' C₀ + 1) := by
  let locB : ∀ G hG b ι,
      LocalSymBound ((restSymWidthStep n L' hn Dg Rzs hltD lib' trie' libOffB libOffD trieOffD hlt'
          hLibB hLibD hTrieD).symLoc G hG b ι)
        1 (restLμ n) 1 (restKops n Csym) (max 2 Csym)
        (restHc n H' C₀ Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2))
        (restMc Csym * (maxWidth b + 1) ^ 2 * (Nat.clog 2 (maxWidth b + 2) + 2)) :=
    fun G hG b ι =>
      let R := restData n L' hn Dg G hG
      let Rzs' := transportSymRz hG.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs
      restSymLocTransport_localBound R b hH' hC₀ Rzs'
        (transportRz hG.1.symm Dg (two_pow_pos_nat n) R.d_pos
          fun a => (Rzs a).toOuterWireRealization)
        (transportSymRz_toOuter hG.1.symm Dg (two_pow_pos_nat n) R.d_pos Rzs)
        hltD lib' trie' libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD ι
  refine ⟨fun G hG b ι w => (Fintype.card_congr (Equiv.refl _)).trans_le
      ((locB G hG b ι).fiber_le w),
    fun G hG b ι w v => (locB G hG b ι).μ_len_le w v,
    fun G hG b ι w => (locB G hG b ι).κ_len_le w,
    fun G hG b ι w => (locB G hG b ι).pK_ops_le w,
    fun G hG b ι w op hop => (locB G hG b ι).pK_argsLen_le w op hop,
    fun G hG b ι w => (locB G hG b ι).hid_le w,
    fun G hG b ι w => (locB G hG b ι).maxCount_le w,
    fun G hG b ι => ?_⟩
  let R := restData n L' hn Dg G hG
  let Rz' := transportRz hG.1.symm Dg (two_pow_pos_nat n) R.d_pos
    fun a => (Rzs a).toOuterWireRealization
  have hb : ∀ f, (R.restoredState (RestorationData.zeroSt R b) Rz' ι).b f ≤
      restWidthConst n H' C₀ * (maxWidth b + 1) := fun f =>
    R.restoredState_b_le (RestorationData.zeroSt R b) Rz'
      (fun f₀ => Finset.le_sup (Finset.mem_univ f₀)) hH' hC₀ ι f
  have hmw : maxWidth ((restWidthStep n L' hn Dg fun a => (Rzs a).toOuterWireRealization).b'
      G hG b ι) ≤ restWidthConst n H' C₀ * (maxWidth b + 1) :=
    Finset.sup_le fun f _ => hb f
  calc maxWidth ((restWidthStep n L' hn Dg fun a => (Rzs a).toOuterWireRealization).b'
          G hG b ι) + 1
      ≤ restWidthConst n H' C₀ * (maxWidth b + 1) + 1 := Nat.add_le_add_right hmw 1
    _ ≤ restWidthConst n H' C₀ * (maxWidth b + 1) + (maxWidth b + 1) := by omega
    _ = (restWidthConst n H' C₀ + 1) * (maxWidth b + 1) := by ring

/-- `μ`-slice length bound for the raised restoration step `raiseRestSymWidthStep`. -/
def raiseRestLμ (kD : ℕ) : ℕ :=
  2 * 2 ^ kD * (2 * 2 ^ kD + 1) * (restLμ kD + 1)

/-- Operation count bound for `raiseRestSymWidthStep`. -/
def raiseRestKops (kD Csym : ℕ) : ℕ :=
  restKops kD Csym * (1 + max 2 Csym * 2)

/-- Hidden-bit quadratic coefficient for `raiseRestSymWidthStep`. -/
noncomputable def raiseRestHc (kD : ℕ) (H' C₀' : ℝ) (Csym : ℕ) : ℕ :=
  2 * restHc kD H' C₀' Csym

/-- Repetition-count quadratic coefficient for `raiseRestSymWidthStep`. -/
def raiseRestMc (Csym : ℕ) : ℕ :=
  2 * restMc Csym

/-- Symbolic realization of `raiseRestWidthStep` (degree raise followed by restoration) over
`(lib', trie')`. -/
noncomputable def raiseRestSymWidthStep (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ}
    (hH' : 0 ≤ H') {Csym : ℕ} {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀' Csym libD trieD)
    (hltD : LibTrieOK libD trieD) (hkD : degExp s₀ ≤ kD) (L'' : ℕ)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD)) :
    SymWidthStep
      (raiseRestWidthStep s₀ kD Dg hH' (fun a => (Rzs a).toOuterWireRealization) hkD L'')
      lib' trie' :=
  (raiseSymWidthStep (degExp s₀) kD (kD + L'') hkD hlt').comp
    (restSymWidthStep kD L'' (le_trans (two_le_degExp s₀) hkD) Dg Rzs hltD
      lib' trie' libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD)
    (by change 0 ≤ 64 * (1 + 2 * H' / 2 ^ kD); positivity) le_rfl

/-- Uniform step-level symbolic bounds for `raiseRestSymWidthStep`. -/
theorem raiseRestSymWidthStep_bound (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD)) {H' C₀' : ℝ}
    (hH' : 0 ≤ H') (hC₀' : 0 ≤ C₀') {Csym : ℕ}
    {libD : List TermCircuit} {trieD : List PrefixTrieNode}
    (Rzs : (a : (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ) →
      SymOuterWireRealization (deg4_matrix_net Dg (two_pow_pos_nat kD)) a H' C₀' Csym libD trieD)
    (hltD : LibTrieOK libD trieD) (hkD : degExp s₀ ≤ kD) (L'' : ℕ)
    (lib' : List TermCircuit) (trie' : List PrefixTrieNode) (libOffB libOffD trieOffD : ℕ)
    (hlt' : LibTrieOK lib' trie')
    (hLibB : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOffB + i]? = some (compileLib basicLib)[i])
    (hLibD : ∀ i (hi : i < libD.length), lib'[libOffD + i]? = some libD[i])
    (hTrieD : ∀ i (hi : i < trieD.length),
      trie'[trieOffD + i]? = some (trieD[i].shiftLib libOffD trieOffD)) :
    StepSymBound
      (raiseRestWidthStep s₀ kD Dg hH' (fun a => (Rzs a).toOuterWireRealization) hkD L'')
      (raiseRestSymWidthStep s₀ kD Dg hH' Rzs hltD hkD L'' lib' trie'
        libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD)
      1 (raiseRestLμ kD) 1 (raiseRestKops kD Csym) (max 2 Csym)
      (raiseRestHc kD H' C₀' Csym) (raiseRestMc Csym) (restWidthConst kD H' C₀' + 1) := by
  have hb := StepSymBound.comp
    (by change 0 ≤ 64 * (1 + 2 * H' / 2 ^ kD); positivity) le_rfl
    (raiseSymWidthStep_bound (degExp s₀) kD (kD + L'') hkD hlt')
    (restSymWidthStep_bound kD L'' (le_trans (two_le_degExp s₀) hkD) Dg hH' hC₀' Rzs hltD
      lib' trie' libOffB libOffD trieOffD hlt' hLibB hLibD hTrieD)
  refine hb.mono (le_of_eq (mul_one 1)) (le_of_eq rfl) le_rfl ?_ ?_ ?_ ?_ (le_of_eq (mul_one _))
  · dsimp only [raiseRestKops]
    rw [max_eq_right (Nat.zero_le _)]
    ring_nf
    exact le_rfl
  · exact le_of_eq (max_eq_right (Nat.zero_le _))
  · dsimp only [raiseRestHc]
    have hlog1 : Nat.clog 2 1 = 0 := by norm_num
    rw [hlog1]
    ring_nf
    exact le_rfl
  · dsimp only [raiseRestMc]
    have hlog1 : Nat.clog 2 1 = 0 := by norm_num
    rw [hlog1]
    ring_nf
    exact max_le (Nat.zero_le _) le_rfl

end Superlinear.CompressionBridge
