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

public import Superlinear.CompressionBridge.LaneSymSteps
public import Superlinear.CompressionBridge.SymUniform

/-!
# Symbolic Local Data for the Restoration Tie State (`compression.md §6`)

* `RestorationData.tieSymLocal R b`: `SymWiredLocalData (R.tieLocal b) (compileLib basicLib) []`,
  wiring each old outgoing/incoming arc of `R.oldPosEquiv p` via a single `SliceMap` into the
  tie-state outgoing arcs at `p`, and checking all `2 * R.G.d` tie equality constraints via
  `eqRangeCon` constraints in `progOfFCons`.
* `RestorationData.tieSymLocalShift`: arbitrary-`(lib', trie')` shifted version via `shiftLib`.
* Exact structural and size bounds: `τ = 0`, `μ_length = 2 * R.G.d`, `κ_length = 1`,
  `ops.length = 2 * R.G.d`, `argsLen ≤ 2`, `numHid = 0`, `maxCount ≤ maxWidth b`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

section TieHelpers

private lemma libTrieOK_compileLib (lib : FLib) (hpos : ∀ p ∈ lib, 0 < p.1) :
    LibTrieOK (compileLib lib) [] := by
  refine ⟨fun c hc => ?_, fun _ hn => by simp at hn⟩
  simp only [compileLib, List.mem_map] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  exact ⟨ofFun_wellFormed (hpos p hp), rfl⟩

/-- Well-formedness of `(compileLib basicLib, [])`. -/
lemma libTrieOK_basicLib : LibTrieOK (compileLib basicLib) [] :=
  libTrieOK_compileLib basicLib basicLib_pos

lemma ofArcEquivUnit_fin_append {n : ℕ} (u : Fin n → Bool) (v : Fin 0 → Bool)
    (i : Fin (n + 0)) (j : Fin n) (h : (i : ℕ) = j) :
    u j = Fin.append u v i := by
  have hi : i = Fin.castAdd 0 j := Fin.ext h
  rw [hi, Fin.append_left]

lemma ofEquivUnit_μ_map {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (μ₀ : sh'.Pos → SliceMap)
    (hμ₀ : ∀ w, (μ₀ w).InputMap (sh.nBits (e.symm w)) (sh'.nBits w))
    (w : sh'.Pos) (v : {v : sh.Pos // e v = w}) :
    (μ₀ w).InputMap (sh.nBits v.1) (sh'.nBits w + 0) := by
  rcases v with ⟨v, hv⟩
  have hve : v = e.symm w := e.eq_symm_apply.mpr hv
  subst hve
  exact (hμ₀ w).mono (Nat.le_add_right _ 0)

lemma ofArcEquivUnit_κ_map (sh' : FGShape) (pK : sh'.Pos → SymbolicTermProg)
    (hnum : ∀ w, (pK w).numIn = sh'.nBits w) (w : sh'.Pos) :
    (SliceMap.id (sh'.nBits w)).InputMap (pK w).numIn (sh'.nBits w + 0) := by
  rw [hnum w]
  exact SliceMap.id_inputMap (Nat.le_add_right _ 0)

lemma ofArcEquivUnit_κ_eq (sh' : FGShape) (pK : sh'.Pos → SymbolicTermProg)
    (hnum : ∀ w, (pK w).numIn = sh'.nBits w) (w : sh'.Pos)
    (x : sh'.OutLab w) (y : sh'.InLab w) (v : Fin 0 → Bool)
    (hκ : (SliceMap.id (sh'.nBits w)).InputMap (pK w).numIn (sh'.nBits w + 0))
    (j : Fin (pK w).numIn) :
    Fin.append (sh'.enc w (x, y)) v (hκ.toFin j) =
      sh'.enc w (x, y) (Fin.cast (hnum w) j) := by
  exact (ofArcEquivUnit_fin_append (sh'.enc w (x, y)) v (hκ.toFin j) (Fin.cast (hnum w) j) (by
    change (SliceMap.id (sh'.nBits w)).apply j = (j : ℕ)
    exact SliceMap.id_apply (lt_of_lt_of_eq j.isLt (hnum w)))).symm

lemma ofArcEquivUnit_wire {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (subOut : ∀ w, {a : sh.Arc // sh.src a = e.symm w} → SliceMap)
    (subIn : ∀ w, {a : sh.Arc // sh.dst a = e.symm w} → SliceMap)
    (hOut : ∀ w a, (subOut w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hIn : ∀ w a, (subIn w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hwireOut : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aOut w x y a l) = sh'.enc w (x, y)
        ⟨(subOut w a).apply l, SliceMap.apply_lt (hOut w a).2.2.1 ((hOut w a).2.1 l l.isLt)⟩)
    (hwireIn : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aIn w x y a l) = sh'.enc w (x, y)
        ⟨(subIn w a).apply l, SliceMap.apply_lt (hIn w a).2.2.1 ((hIn w a).2.1 l l.isLt)⟩)
    (w : sh'.Pos) (x : sh'.OutLab w) (y : sh'.InLab w) (j : Fin (sh.nBits (e.symm w))) :
    sh.enc (e.symm w) (aOut w x y, aIn w x y) j =
      sh'.enc w (x, y)
        ((sh.arcSliceMap_inputMap (e.symm w) (subOut w) (subIn w) (hOut w) (hIn w)).toFin j) := by
  cases hq : (sh.bitIdxEquiv (e.symm w)).symm j with
  | inl p =>
    rcases p with ⟨a, l⟩
    have hj : (sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩) : ℕ) = (j : ℕ) := by
      rw [← hq, Equiv.apply_symm_apply]
    have hj' : j = sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩) := Fin.ext hj.symm
    rw [hj', sh.enc_out, hwireOut w x y a l]
    refine congrArg (sh'.enc w (x, y)) (Fin.ext ?_)
    change _ = (sh.arcSliceMap (e.symm w) (subOut w) (subIn w)).apply
      (sh.bitIdxEquiv (e.symm w) (Sum.inl ⟨a, l⟩))
    rw [sh.bitIdxEquiv_inl, sh.arcSliceMap_apply_out _ _ _ (hOut w) (hIn w) a l.isLt]
  | inr p =>
    rcases p with ⟨a, l⟩
    have hj : (sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩) : ℕ) = (j : ℕ) := by
      rw [← hq, Equiv.apply_symm_apply]
    have hj' : j = sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩) := Fin.ext hj.symm
    rw [hj', sh.enc_in, hwireIn w x y a l]
    refine congrArg (sh'.enc w (x, y)) (Fin.ext ?_)
    change _ = (sh.arcSliceMap (e.symm w) (subOut w) (subIn w)).apply
      (sh.bitIdxEquiv (e.symm w) (Sum.inr ⟨a, l⟩))
    rw [sh.bitIdxEquiv_inr, sh.arcSliceMap_apply_in _ _ _ (hOut w) (hIn w) a l.isLt]

/-- Explicit equivalence `Unit ≃ (Fin 0 → Bool)`. -/
def unitFin0Equiv : Unit ≃ (Fin 0 → Bool) where
  toFun _ _ := false
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i => i.elim0

lemma ofEquivUnit_wire {sh sh' : FGShape} (e : sh.Pos ≃ sh'.Pos)
    (K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → Unit → ZMod 2)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (μ₀ : sh'.Pos → SliceMap)
    (hμ₀ : ∀ w, (μ₀ w).InputMap (sh.nBits (e.symm w)) (sh'.nBits w))
    (hwire : ∀ w x y (j : Fin (sh.nBits (e.symm w))),
      sh.enc (e.symm w) (aOut w x y, aIn w x y) j = sh'.enc w (x, y) ((hμ₀ w).toFin j))
    (w : sh'.Pos)
    (v : {v : sh.Pos // (LocalData.ofEquivT e (fun _ => Unit) K
      (fun w x y _ => aOut w x y) (fun w x y _ => aIn w x y)).π v = w})
    (x : sh'.OutLab w) (y : sh'.InLab w) (t : Unit) (j : Fin (sh.nBits v.1)) :
    sh.enc v.1
        ((LocalData.ofEquivT e (fun _ => Unit) K (fun w x y _ => aOut w x y)
            (fun w x y _ => aIn w x y)).argOut w v x y t,
         (LocalData.ofEquivT e (fun _ => Unit) K (fun w x y _ => aOut w x y)
            (fun w x y _ => aIn w x y)).argIn w v x y t) j =
      Fin.append (sh'.enc w (x, y)) (unitFin0Equiv t)
        ((ofEquivUnit_μ_map e μ₀ hμ₀ w v).toFin j) := by
  rcases v with ⟨v, hv⟩
  have hve : v = e.symm w := e.eq_symm_apply.mpr hv
  subst hve
  let j' : Fin (sh.nBits (e.symm w)) := j
  have h1 := hwire w x y j'
  change sh.enc (e.symm w)
      (sh.castOut (e.symm_apply_eq.mpr hv.symm) (aOut w x y),
       sh.castIn (e.symm_apply_eq.mpr hv.symm) (aIn w x y)) j' = _
  rw [FGShape.enc_cast (e.symm_apply_eq.mpr hv.symm)]
  have hc : Fin.cast (congrArg sh.nBits (e.symm_apply_eq.mpr hv.symm).symm) j' = j' := rfl
  rw [hc, h1]
  change _ = Fin.append (sh'.enc w (x, y)) (unitFin0Equiv t) (Fin.castAdd 0 ((hμ₀ w).toFin j'))
  rw [Fin.append_left]

/-- `SymWiredLocalData` constructor for `LocalData.ofEquivT` with `T := fun _ => Unit`
and `τ := fun _ => 0` (`κ w := SliceMap.id (sh'.nBits w)`). -/
noncomputable def SymWiredLocalData.ofEquivUnit {sh sh' : FGShape}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (e : sh.Pos ≃ sh'.Pos)
    (K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → Unit → ZMod 2)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (μ₀ : sh'.Pos → SliceMap)
    (hμ₀ : ∀ w, (μ₀ w).InputMap (sh.nBits (e.symm w)) (sh'.nBits w))
    (hwire : ∀ w x y (j : Fin (sh.nBits (e.symm w))),
      sh.enc (e.symm w) (aOut w x y, aIn w x y) j = sh'.enc w (x, y) ((hμ₀ w).toFin j))
    (pK : sh'.Pos → SymbolicTermProg)
    (pK_lib : ∀ w, (pK w).lib = lib)
    (pK_trie : ∀ w, (pK w).trie = trie)
    (pK_wf : ∀ w, (pK w).WellFormed)
    (hnum : ∀ w, (pK w).numIn = sh'.nBits w)
    (pK_ops : ∀ w, ∀ op ∈ (pK w).ops, op.IsAnd ∧ op.SelHid (pK w).numIn (pK w).numHid)
    (pK_parity : ∀ w (x : sh'.OutLab w) (y : sh'.InLab w),
      (pK w).parityAnd (fun j => sh'.enc w (x, y) (Fin.cast (hnum w) j)) = K w x y ()) :
    SymWiredLocalData
      (LocalData.ofEquivT e (fun _ => Unit) K (fun w x y _ => aOut w x y)
        (fun w x y _ => aIn w x y)) lib trie where
  τ _ := 0
  encT _ := unitFin0Equiv
  μ w _ := μ₀ w
  μ_map w v := ofEquivUnit_μ_map e μ₀ hμ₀ w v
  wire := ofEquivUnit_wire e K aOut aIn μ₀ hμ₀ hwire
  pK := pK
  pK_lib := pK_lib
  pK_trie := pK_trie
  pK_wf := pK_wf
  pK_ops := pK_ops
  κ w := SliceMap.id (sh'.nBits w)
  κ_map w := ofArcEquivUnit_κ_map sh' pK hnum w
  pK_parity w x y _ :=
    (congrArg (pK w).parityAnd (funext fun j =>
      ofArcEquivUnit_κ_eq sh' pK hnum w x y (unitFin0Equiv ())
        (ofArcEquivUnit_κ_map sh' pK hnum w) j)).trans (pK_parity w x y)

/-- Arc-blockwise `SymWiredLocalData` constructor for `LocalData.ofEquivT` with `T := fun _ => Unit`
and `τ := fun _ => 0` (`κ w := SliceMap.id (sh'.nBits w)`). -/
noncomputable def SymWiredLocalData.ofArcEquivUnit {sh sh' : FGShape}
    {lib : List TermCircuit} {trie : List PrefixTrieNode}
    (e : sh.Pos ≃ sh'.Pos)
    (K : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → Unit → ZMod 2)
    (aOut : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.OutLab (e.symm w))
    (aIn : (w : sh'.Pos) → sh'.OutLab w → sh'.InLab w → sh.InLab (e.symm w))
    (subOut : ∀ w, {a : sh.Arc // sh.src a = e.symm w} → SliceMap)
    (subIn : ∀ w, {a : sh.Arc // sh.dst a = e.symm w} → SliceMap)
    (hOut : ∀ w a, (subOut w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hIn : ∀ w a, (subIn w a).InputMap (sh.b a.1) (sh'.nBits w))
    (hwireOut : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aOut w x y a l) = sh'.enc w (x, y)
        ⟨(subOut w a).apply l, SliceMap.apply_lt (hOut w a).2.2.1 ((hOut w a).2.1 l l.isLt)⟩)
    (hwireIn : ∀ w x y a (l : Fin (sh.b a.1)),
      zmod2Bool (aIn w x y a l) = sh'.enc w (x, y)
        ⟨(subIn w a).apply l, SliceMap.apply_lt (hIn w a).2.2.1 ((hIn w a).2.1 l l.isLt)⟩)
    (pK : sh'.Pos → SymbolicTermProg)
    (pK_lib : ∀ w, (pK w).lib = lib)
    (pK_trie : ∀ w, (pK w).trie = trie)
    (pK_wf : ∀ w, (pK w).WellFormed)
    (hnum : ∀ w, (pK w).numIn = sh'.nBits w)
    (pK_ops : ∀ w, ∀ op ∈ (pK w).ops, op.IsAnd ∧ op.SelHid (pK w).numIn (pK w).numHid)
    (pK_parity : ∀ w (x : sh'.OutLab w) (y : sh'.InLab w),
      (pK w).parityAnd (fun j => sh'.enc w (x, y) (Fin.cast (hnum w) j)) = K w x y ()) :
    SymWiredLocalData
      (LocalData.ofEquivT e (fun _ => Unit) K (fun w x y _ => aOut w x y)
        (fun w x y _ => aIn w x y)) lib trie :=
  SymWiredLocalData.ofEquivUnit e K aOut aIn
    (fun w => sh.arcSliceMap (e.symm w) (subOut w) (subIn w))
    (fun w => sh.arcSliceMap_inputMap (e.symm w) (subOut w) (subIn w) (hOut w) (hIn w))
    (ofArcEquivUnit_wire e aOut aIn subOut subIn hOut hIn hwireOut hwireIn)
    pK pK_lib pK_trie pK_wf hnum pK_ops pK_parity

private lemma eqBit_iff_eqRangeCon {m₁ m₂ len N : ℕ} {f g : Fin len → ZMod 2}
    {x : Fin N → Bool} {z : Fin 0 → Bool}
    (hf : ∀ k (hk : k < len), ∃ hlt : m₁ + k < N, x ⟨m₁ + k, hlt⟩ = zmod2Bool (f ⟨k, hk⟩))
    (hg : ∀ k (hk : k < len), ∃ hlt : m₂ + k < N, x ⟨m₂ + k, hlt⟩ = zmod2Bool (g ⟨k, hk⟩)) :
    (eqRangeCon m₁ m₂ len).Holds (wiresOf x z) ↔ f = g := by
  rw [eqRangeCon_holds_iff]
  constructor
  · intro h
    funext ⟨k, hk⟩
    obtain ⟨h₁, hx₁⟩ := hf k hk
    obtain ⟨h₂, hx₂⟩ := hg k hk
    have hk' := h k hk
    rw [wiresOf_getD_in x z _ h₁, wiresOf_getD_in x z _ h₂, hx₁, hx₂] at hk'
    exact zmod2Bool.injective hk'
  · rintro rfl k hk
    obtain ⟨h₁, hx₁⟩ := hf k hk
    obtain ⟨h₂, hx₂⟩ := hg k hk
    rw [wiresOf_getD_in x z _ h₁, wiresOf_getD_in x z _ h₂, hx₁, hx₂]

end TieHelpers

namespace RestorationData

private lemma prod_eqBit_eq_ite {ι : Type} [Fintype ι] {β : ι → Type} (f g : (i : ι) → β i)
    [Decidable (∀ i, f i = g i)] :
    (∏ i : ι, eqBit (f i) (g i)) = if (∀ i, f i = g i) then 1 else 0 := by
  by_cases h : ∀ i, f i = g i
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [eqBit, h i]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc
      exact h fun i => by by_contra hi; exact hc ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eqBit, hi])

variable (R : RestorationData) (b : R.G.Arc → ℕ)

/-- Shape of the restoration tie state with widths `b`. -/
noncomputable abbrev tieShape : FGShape := (R.tieState (R.zeroSt b)).shape

/-! ### Sub-slice maps for old incident arcs at `oldPosEquiv p` -/

def tieSubOutArc (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).src e = R.oldPosEquiv.symm.symm p}) :
    {a : (R.tieShape b).Arc // (R.tieShape b).src a = p} :=
  ⟨.inr ((true, (p.1.1, p.2)), (p.1.2, e.1.1.2)), rfl⟩

def tieSubInArc (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).dst e = R.oldPosEquiv.symm.symm p}) :
    {a : (R.tieShape b).Arc // (R.tieShape b).src a = p} :=
  ⟨.inr ((false, (p.1.1, p.2)), (p.1.2, R.G.inSlot e.1.1)), rfl⟩

noncomputable def tieSubOut (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).src e = R.oldPosEquiv.symm.symm p}) : SliceMap :=
  SliceMap.single ((R.tieShape b).outOff p (tieSubOutArc R b p e)) (b e.1)

noncomputable def tieSubIn (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).dst e = R.oldPosEquiv.symm.symm p}) : SliceMap :=
  SliceMap.single ((R.tieShape b).outOff p (tieSubInArc R b p e)) (b e.1)

lemma tieSubOut_inputMap (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).src e = R.oldPosEquiv.symm.symm p}) :
    (tieSubOut R b p e).InputMap ((laneShape R.G b).b e.1) ((R.tieShape b).nBits p) := by
  have ho := (R.tieShape b).outOff_add_le p (tieSubOutArc R b p e)
  have hb : (R.tieShape b).b (tieSubOutArc R b p e).1 = b e.1 :=
    congrArg b (R.G.outArc_eq_of_arcSrc e.2)
  rw [hb] at ho
  exact SliceMap.single_inputMap (ho.trans (Nat.le_add_right _ _))

lemma tieSubIn_inputMap (p : R.NPos)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).dst e = R.oldPosEquiv.symm.symm p}) :
    (tieSubIn R b p e).InputMap ((laneShape R.G b).b e.1) ((R.tieShape b).nBits p) := by
  have ho := (R.tieShape b).outOff_add_le p (tieSubInArc R b p e)
  have hb : (R.tieShape b).b (tieSubInArc R b p e).1 = b e.1 :=
    congrArg b (R.G.inArc_eq_of_arcDst e.2)
  rw [hb] at ho
  exact SliceMap.single_inputMap (ho.trans (Nat.le_add_right _ _))

lemma tie_wireOut (p : R.NPos) (xo : (R.tieShape b).OutLab p)
    (yi : (R.tieShape b).InLab p)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).src e = R.oldPosEquiv.symm.symm p})
    (l : Fin ((laneShape R.G b).b e.1)) :
    zmod2Bool (R.tieOut b p xo yi () e l) = (R.tieShape b).enc p (xo, yi)
      ⟨(tieSubOut R b p e).apply l,
        SliceMap.apply_lt (tieSubOut_inputMap R b p e).2.2.1
          ((tieSubOut_inputMap R b p e).2.1 l l.isLt)⟩ := by
  unfold tieOut
  have hcast : b e.1 = (R.tieShape b).b (tieSubOutArc R b p e).1 :=
    (congrArg b (R.G.outArc_eq_of_arcSrc e.2)).symm
  let l' : Fin ((R.tieShape b).b (tieSubOutArc R b p e).1) := Fin.cast hcast l
  have hap : (tieSubOut R b p e).apply l =
      (R.tieShape b).outOff p (tieSubOutArc R b p e) + l' :=
    SliceMap.single_apply l.isLt
  exact ((R.tieShape b).enc_outOff_eq p xo yi (tieSubOutArc R b p e) l' hap _).symm

lemma tie_wireIn (p : R.NPos) (xo : (R.tieShape b).OutLab p)
    (yi : (R.tieShape b).InLab p)
    (e : {e : (laneShape R.G b).Arc //
      (laneShape R.G b).dst e = R.oldPosEquiv.symm.symm p})
    (l : Fin ((laneShape R.G b).b e.1)) :
    zmod2Bool (R.tieIn b p xo yi () e l) = (R.tieShape b).enc p (xo, yi)
      ⟨(tieSubIn R b p e).apply l,
        SliceMap.apply_lt (tieSubIn_inputMap R b p e).2.2.1
          ((tieSubIn_inputMap R b p e).2.1 l l.isLt)⟩ := by
  unfold tieIn
  have hcast : b e.1 = (R.tieShape b).b (tieSubInArc R b p e).1 :=
    (congrArg b (R.G.inArc_eq_of_arcDst e.2)).symm
  let l' : Fin ((R.tieShape b).b (tieSubInArc R b p e).1) := Fin.cast hcast l
  have hap : (tieSubIn R b p e).apply l =
      (R.tieShape b).outOff p (tieSubInArc R b p e) + l' :=
    SliceMap.single_apply l.isLt
  exact ((R.tieShape b).enc_outOff_eq p xo yi (tieSubInArc R b p e) l' hap _).symm

/-! ### `FCon` equality constraints for `tieK` -/

def tieInOutArc (p : R.NPos) (i : Fin R.G.d) :
    {a : (R.tieShape b).Arc // (R.tieShape b).dst a = p} :=
  ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩

def tieExtOutArc (p : R.NPos) :
    {a : (R.tieShape b).Arc // (R.tieShape b).src a = p} :=
  ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩

def tieInInArc (p : R.NPos) (i : Fin R.G.d) :
    {a : (R.tieShape b).Arc // (R.tieShape b).dst a = p} :=
  ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩

noncomputable def tieExtInArc (p : R.NPos) :
    {a : (R.tieShape b).Arc // (R.tieShape b).dst a = p} :=
  ⟨.inl (R.inExt p), R.tDst_inExt p⟩

/-- Outgoing-slot tie constraint at `p` for site `i`. -/
noncomputable def tieTrueCon (p : R.NPos) (i : Fin R.G.d) : FCon :=
  eqRangeCon
    ((R.tieShape b).inOff p (tieInOutArc R b p i))
    ((R.tieShape b).outOff p (tieExtOutArc R b p) +
      blockOff (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i)
    ((R.tieShape b).b (tieInOutArc R b p i).1)

/-- Incoming-slot tie constraint at `p` for site `i`. -/
noncomputable def tieFalseCon (p : R.NPos) (i : Fin R.G.d) : FCon :=
  eqRangeCon
    ((R.tieShape b).inOff p (tieInInArc R b p i))
    ((R.tieShape b).inOff p (tieExtInArc R b p) +
      blockOff (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
        (R.idxShift (R.inExt p).1 i))
    ((R.tieShape b).b (tieInInArc R b p i).1)

/-- The `2 * R.G.d` equality constraints implementing `R.tieK b p`. -/
noncomputable def tieCons (p : R.NPos) : List FCon :=
  (List.finRange R.G.d).map (R.tieTrueCon b p) ++
    (List.finRange R.G.d).map (R.tieFalseCon b p)

lemma tieCons_length (p : R.NPos) : (R.tieCons b p).length = 2 * R.G.d := by
  simp [tieCons, two_mul]

lemma tieCons_tagged (p : R.NPos) : FCons.Tagged basicLib (R.tieCons b p) := by
  intro C hC
  simp only [tieCons, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact eqRangeCon_tagged _ _ _ _ (List.mem_singleton.mpr rfl)
  · exact eqRangeCon_tagged _ _ _ _ (List.mem_singleton.mpr rfl)

lemma tieCons_inBounds (p : R.NPos) : FCons.InBounds (R.tieCons b p) ((R.tieShape b).nBits p) := by
  intro C hC
  simp only [tieCons, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · refine eqRangeCon_inBounds ((R.tieShape b).inOff_add_le p (tieInOutArc R b p i)) ?_
    have hbo := blockOff_add_le (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i
    have ho := (R.tieShape b).outOff_add_le p (tieExtOutArc R b p)
    have hlen : (R.tieShape b).b (tieInOutArc R b p i).1 =
        R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2 i := rfl
    change _ ≤ (R.tieShape b).b (tieExtOutArc R b p).1 at hbo
    rw [hlen]
    exact le_trans (by omega) (ho.trans (Nat.le_add_right _ _))
  · refine eqRangeCon_inBounds ((R.tieShape b).inOff_add_le p (tieInInArc R b p i)) ?_
    have hbo := blockOff_add_le (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
      (R.idxShift (R.inExt p).1 i)
    have hi := (R.tieShape b).inOff_add_le p (tieExtInArc R b p)
    have hlen : (R.tieShape b).b (tieInInArc R b p i).1 =
        R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2 (R.idxShift (R.inExt p).1 i) :=
      (congrArg b (R.inArc_eq_inExt p i)).symm
    change _ ≤ (R.tieShape b).b (tieExtInArc R b p).1 at hbo
    rw [hlen]
    omega

private lemma tieTrueCon_holds_iff (p : R.NPos) (i : Fin R.G.d)
    (xo : (R.tieShape b).OutLab p) (yi : (R.tieShape b).InLab p) (z : Fin 0 → Bool) :
    (R.tieTrueCon b p i).Holds (wiresOf ((R.tieShape b).enc p (xo, yi)) z) ↔
      yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i := by
  refine eqBit_iff_eqRangeCon (fun k hk => ?_) (fun k hk => ?_)
  · have hlt : (R.tieShape b).inOff p (tieInOutArc R b p i) + k < (R.tieShape b).nBits p :=
      lt_of_lt_of_le (Nat.add_lt_add_left hk _) ((R.tieShape b).inOff_add_le p _)
    exact ⟨hlt, (R.tieShape b).enc_inOff p xo yi (tieInOutArc R b p i) ⟨k, hk⟩ hlt⟩
  · have hb : (R.tieShape b).b (tieInOutArc R b p i).1 =
        R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2 i := rfl
    have hk' : k < R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2 i := hb ▸ hk
    have hij : blockOff (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i + k <
        (R.tieShape b).b (tieExtOutArc R b p).1 := by
      have hbo := blockOff_add_le (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i
      change _ ≤ (R.tieShape b).b (tieExtOutArc R b p).1 at hbo
      omega
    have hlt : (R.tieShape b).outOff p (tieExtOutArc R b p) +
        blockOff (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i + k <
        (R.tieShape b).nBits p := by
      have ho := (R.tieShape b).outOff_add_le p (tieExtOutArc R b p)
      have hn : (R.tieShape b).outOff p (tieExtOutArc R b p) +
          (R.tieShape b).b (tieExtOutArc R b p).1 ≤ (R.tieShape b).nBits p :=
        ho.trans (Nat.le_add_right _ _)
      omega
    refine ⟨hlt, ?_⟩
    rw [(R.tieShape b).enc_outOff_eq p xo yi (tieExtOutArc R b p)
      ⟨blockOff (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) i + k, hij⟩ (Nat.add_assoc _ _ _)
      hlt]
    exact congrArg zmod2Bool (SymWiredLocalData.concatLabelEquiv_apply
      (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl (xo (tieExtOutArc R b p)) i
      ⟨k, hk'⟩ hij).symm

private lemma tieFalseCon_holds_iff (p : R.NPos) (i : Fin R.G.d)
    (xo : (R.tieShape b).OutLab p) (yi : (R.tieShape b).InLab p) (z : Fin 0 → Bool) :
    (R.tieFalseCon b p i).Holds (wiresOf ((R.tieShape b).enc p (xo, yi)) z) ↔
      yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        labelCast b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩) (R.idxShift (R.inExt p).1 i)) := by
  refine eqBit_iff_eqRangeCon (fun k hk => ?_) (fun k hk => ?_)
  · have hlt : (R.tieShape b).inOff p (tieInInArc R b p i) + k < (R.tieShape b).nBits p :=
      lt_of_lt_of_le (Nat.add_lt_add_left hk _) ((R.tieShape b).inOff_add_le p _)
    exact ⟨hlt, (R.tieShape b).enc_inOff p xo yi (tieInInArc R b p i) ⟨k, hk⟩ hlt⟩
  · have hb : (R.tieShape b).b (tieInInArc R b p i).1 =
        R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2 (R.idxShift (R.inExt p).1 i) :=
      (congrArg b (R.inArc_eq_inExt p i)).symm
    have hk' : k < R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2
        (R.idxShift (R.inExt p).1 i) := hb ▸ hk
    have hij : blockOff (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
          (R.idxShift (R.inExt p).1 i) + k <
        (R.tieShape b).b (tieExtInArc R b p).1 := by
      have hbo := blockOff_add_le (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
        (R.idxShift (R.inExt p).1 i)
      change _ ≤ (R.tieShape b).b (tieExtInArc R b p).1 at hbo
      omega
    have hlt : (R.tieShape b).inOff p (tieExtInArc R b p) +
        blockOff (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
          (R.idxShift (R.inExt p).1 i) + k < (R.tieShape b).nBits p := by
      have hi := (R.tieShape b).inOff_add_le p (tieExtInArc R b p)
      omega
    refine ⟨hlt, ?_⟩
    rw [(R.tieShape b).enc_inOff_eq p xo yi (tieExtInArc R b p)
      ⟨blockOff (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2)
        (R.idxShift (R.inExt p).1 i) + k, hij⟩ (Nat.add_assoc _ _ _) hlt]
    exact congrArg zmod2Bool (SymWiredLocalData.concatLabelEquiv_apply
      (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl (yi (tieExtInArc R b p))
      (R.idxShift (R.inExt p).1 i) ⟨k, hk'⟩ hij).symm

/-- Kernel program for the tie state at `p`: `2 * R.G.d` equality constraints over `basicLib`. -/
noncomputable abbrev tieSymK (p : R.NPos) : SymbolicTermProg :=
  progOfFCons ((R.tieShape b).nBits p) 0 basicLib (R.tieCons b p)

lemma tieSymK_ops (p : R.NPos) :
    ∀ op ∈ (R.tieSymK b p).ops,
      op.IsAnd ∧ op.SelHid (R.tieSymK b p).numIn (R.tieSymK b p).numHid := by
  intro op hop
  simp only [tieSymK, progOfFCons_ops, List.mem_map] at hop
  obtain ⟨C, _, rfl⟩ := hop
  exact ⟨rfl, trivial⟩

private lemma ite_one_zero_eq_mul {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : P ↔ Q ∧ R) :
    (if P then (1 : ZMod 2) else 0) =
      (if Q then (1 : ZMod 2) else 0) * (if R then 1 else 0) := by
  by_cases hq : Q <;> by_cases hr : R
  · have hp : P := h.mpr ⟨hq, hr⟩
    rw [if_pos hp, if_pos hq, if_pos hr, mul_one]
  · have hp : ¬P := fun hp => hr (h.mp hp).2
    rw [if_neg hp, if_pos hq, if_neg hr, mul_zero]
  · have hp : ¬P := fun hp => hq (h.mp hp).1
    rw [if_neg hp, if_neg hq, zero_mul]
  · have hp : ¬P := fun hp => hq (h.mp hp).1
    rw [if_neg hp, if_neg hq, zero_mul]

lemma tieSymK_parity (p : R.NPos) (xo : (R.tieShape b).OutLab p)
    (yi : (R.tieShape b).InLab p) :
    (R.tieSymK b p).parityAnd (fun j => (R.tieShape b).enc p (xo, yi) (Fin.cast rfl j)) =
      R.tieK b p xo yi () := by
  rw [← SymbolicTermProg.parity_eq_parityAnd (R.tieSymK b p) _]
  change (∑ z : Fin 0 → Bool,
      if (progOfFCons ((R.tieShape b).nBits p) 0 basicLib (R.tieCons b p)).eval
          ((R.tieShape b).enc p (xo, yi)) z = true
      then (1 : ZMod 2) else 0) = _
  rw [Fintype.sum_unique]
  have hEv : (progOfFCons ((R.tieShape b).nBits p) 0 basicLib (R.tieCons b p)).eval
      ((R.tieShape b).enc p (xo, yi)) default = true ↔
      FCons.Holds (R.tieCons b p)
        (wiresOf ((R.tieShape b).enc p (xo, yi)) (default : Fin 0 → Bool)) :=
    progOfFCons_eval (R.tieCons_tagged b p) _ _
  have hHolds : FCons.Holds (R.tieCons b p)
      (wiresOf ((R.tieShape b).enc p (xo, yi)) (default : Fin 0 → Bool)) ↔
      (∀ i : Fin R.G.d, yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i) ∧
      (∀ i : Fin R.G.d, yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        labelCast b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩) (R.idxShift (R.inExt p).1 i))) := by
    rw [tieCons, FCons.holds_append]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => (R.tieTrueCon_holds_iff b p i xo yi default).mp
          (h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)),
        fun i => (R.tieFalseCon_holds_iff b p i xo yi default).mp
          (h2 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun C hC => ?_, fun C hC => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact (R.tieTrueCon_holds_iff b p i xo yi default).mpr (h1 i)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact (R.tieFalseCon_holds_iff b p i xo yi default).mpr (h2 i)
  classical
  have hK1 : (∏ i : Fin R.G.d,
      eqBit (yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
        (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i)) =
      if (∀ i : Fin R.G.d, yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i) then (1 : ZMod 2) else 0 :=
    prod_eqBit_eq_ite _ _
  have hK2 : (∏ i : Fin R.G.d,
      eqBit (yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩)
        (labelCast b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩)
            (R.idxShift (R.inExt p).1 i)))) =
      if (∀ i : Fin R.G.d, yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        labelCast b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩)
            (R.idxShift (R.inExt p).1 i))) then (1 : ZMod 2) else 0 :=
    prod_eqBit_eq_ite _ _
  have hK : R.tieK b p xo yi () =
      (if (∀ i : Fin R.G.d, yi ⟨.inr ((true, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (p.1.1, p.1.2) p.2) rfl
          (xo ⟨.inl ((p.1.1, p.1.2), p.2), rfl⟩) i) then (1 : ZMod 2) else 0) *
      (if (∀ i : Fin R.G.d, yi ⟨.inr ((false, (p.1.1, p.2)), (i, p.1.2)), rfl⟩ =
        labelCast b (R.inArc_eq_inExt p i)
          (FGState.concatLabelEquiv (R.extParts (R.zeroSt b) (R.inExt p).1 (R.inExt p).2) rfl
            (yi ⟨.inl (R.inExt p), R.tDst_inExt p⟩)
            (R.idxShift (R.inExt p).1 i))) then 1 else 0) := by
    unfold tieK
    rw [hK1, hK2]
  rw [hK]
  exact ite_one_zero_eq_mul (hEv.trans hHolds)

/-! ### `tieSymLocal` and its shifted variant + uniform bounds -/

/-- Slice-wired symbolic local data for `R.tieLocal b` over `(compileLib basicLib, [])`. -/
noncomputable def tieSymLocal :
    SymWiredLocalData (R.tieLocal b) (compileLib basicLib) [] :=
  SymWiredLocalData.ofArcEquivUnit (sh := laneShape R.G b) (sh' := R.tieShape b)
    (lib := compileLib basicLib) (trie := []) R.oldPosEquiv.symm (R.tieK b)
    (fun p xo yi => R.tieOut b p xo yi ()) (fun p xo yi => R.tieIn b p xo yi ())
    (tieSubOut R b) (tieSubIn R b) (tieSubOut_inputMap R b) (tieSubIn_inputMap R b)
    (tie_wireOut R b) (tie_wireIn R b) (R.tieSymK b) (fun _ => rfl) (fun _ => rfl)
    (fun p => progOfFCons_wellFormed (R.tieCons_tagged b p) (R.tieCons_inBounds b p) basicLib_pos)
    (fun _ => rfl) (R.tieSymK_ops b) (R.tieSymK_parity b)

/-- Arbitrary-`(lib', trie')` shifted version of `tieSymLocal`. -/
noncomputable def tieSymLocalShift (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i]) :
    SymWiredLocalData (R.tieLocal b) lib' trie' :=
  (R.tieSymLocal b).shiftLib lib' trie' libOff trieOff hlt' hLib (fun _ hi => by simp at hi)

theorem tieSymLocal_τ (p : R.NPos) : (R.tieSymLocal b).τ p = 0 := rfl

theorem tieSymLocal_μ_length (p : R.NPos)
    (v : {v : (laneShape R.G b).Pos // (R.tieLocal b).π v = p}) :
    ((R.tieSymLocal b).μ p v).length = 2 * R.G.d := by
  change ((laneShape R.G b).arcSliceMap (R.oldPosEquiv.symm.symm p)
    (tieSubOut R b p) (tieSubIn R b p)).length = _
  rw [FGShape.arcSliceMap_length]
  have hOut : ∀ e, (tieSubOut R b p e).length = 1 := fun _ => rfl
  have hIn : ∀ e, (tieSubIn R b p e).length = 1 := fun _ => rfl
  simp only [hOut, hIn, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have c1 : Fintype.card {e : (laneShape R.G b).Arc //
      (laneShape R.G b).src e = R.oldPosEquiv.symm.symm p} = R.G.d := by
    rw [← Fintype.card_congr (R.G.outSlotEquiv (R.oldPosEquiv.symm.symm p)), Fintype.card_fin]
  have c2 : Fintype.card {e : (laneShape R.G b).Arc //
      (laneShape R.G b).dst e = R.oldPosEquiv.symm.symm p} = R.G.d := by
    rw [← Fintype.card_congr (R.G.inSlotEquiv (R.oldPosEquiv.symm.symm p)), Fintype.card_fin]
  rw [c1, c2, two_mul]

theorem tieSymLocal_κ_length (p : R.NPos) : ((R.tieSymLocal b).κ p).length = 1 := rfl

theorem tieSymLocal_pK_ops_length (p : R.NPos) :
    ((R.tieSymLocal b).pK p).ops.length = 2 * R.G.d := by
  change (R.tieSymK b p).ops.length = 2 * R.G.d
  rw [tieSymK, progOfFCons_ops_length, R.tieCons_length]

theorem tieSymLocal_pK_argsLen_le (p : R.NPos) :
    ∀ op ∈ ((R.tieSymLocal b).pK p).ops, op.argsLen ≤ 2 := by
  intro op hop
  change op ∈ (R.tieSymK b p).ops at hop
  simp only [tieSymK, progOfFCons_ops, List.mem_map] at hop
  obtain ⟨C, hC, rfl⟩ := hop
  simp only [tieCons, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
    simp [FCon.toSymOp, SymOp.argsLen, tieTrueCon, tieFalseCon, eqRangeCon]

theorem tieSymLocal_pK_numHid (p : R.NPos) : ((R.tieSymLocal b).pK p).numHid = 0 := rfl

theorem tieSymLocal_pK_maxCount_le (p : R.NPos) :
    ((R.tieSymLocal b).pK p).maxCount ≤ maxWidth b := by
  change (R.tieSymK b p).maxCount ≤ maxWidth b
  unfold SymbolicTermProg.maxCount
  refine foldl_max_le SymOp.repCount _ 0 (maxWidth b) (Nat.zero_le _) fun op hop => ?_
  simp only [tieSymK, progOfFCons_ops, List.mem_map] at hop
  obtain ⟨C, hC, rfl⟩ := hop
  simp only [tieCons, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · change b (R.G.outArc (p.1.1, R.oldLane i p.2) p.1.2) ≤ maxWidth b
    exact Finset.le_sup (Finset.mem_univ _)
  · change b (R.G.inArc (p.1.1, R.oldLane i p.2) p.1.2) ≤ maxWidth b
    exact Finset.le_sup (Finset.mem_univ _)

theorem tieSymLocal_fiberCard (p : R.NPos)
    [DecidablePred (fun v : (laneShape R.G b).Pos => (R.tieLocal b).π v = p)] :
    Fintype.card {v : (laneShape R.G b).Pos // (R.tieLocal b).π v = p} = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨R.oldPosEquiv p, R.oldPosEquiv.symm_apply_apply p⟩,
    fun v => Subtype.ext (R.oldPosEquiv.symm.injective
      (v.2.trans (R.oldPosEquiv.symm_apply_apply p).symm))⟩

theorem tieSymLocalShift_τ (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    (R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).τ p = 0 := rfl

theorem tieSymLocalShift_μ_length (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) (v : {v : (laneShape R.G b).Pos // (R.tieLocal b).π v = p}) :
    ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).μ p v).length = 2 * R.G.d :=
  R.tieSymLocal_μ_length b p v

theorem tieSymLocalShift_κ_length (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).κ p).length = 1 := rfl

theorem tieSymLocalShift_pK_ops_length (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).pK p).ops.length = 2 * R.G.d :=
  (SymbolicTermProg.shiftLib_ops_length _ _ _ _ _).trans (R.tieSymLocal_pK_ops_length b p)

theorem tieSymLocalShift_pK_argsLen_le (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    ∀ op ∈ ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).pK p).ops,
      op.argsLen ≤ 2 := by
  intro op hop
  change op ∈ (((R.tieSymLocal b).pK p).shiftLib lib' trie' libOff trieOff).ops at hop
  simp only [SymbolicTermProg.shiftLib, List.mem_map] at hop
  obtain ⟨op₀, hop₀, rfl⟩ := hop
  rw [SymOp.shiftLib_argsLen]
  exact R.tieSymLocal_pK_argsLen_le b p op₀ hop₀

theorem tieSymLocalShift_pK_numHid (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).pK p).numHid = 0 := rfl

theorem tieSymLocalShift_pK_maxCount_le (lib' : List TermCircuit) (trie' : List PrefixTrieNode)
    (libOff trieOff : ℕ) (hlt' : LibTrieOK lib' trie')
    (hLib : ∀ i (hi : i < (compileLib basicLib).length),
      lib'[libOff + i]? = some (compileLib basicLib)[i])
    (p : R.NPos) :
    ((R.tieSymLocalShift b lib' trie' libOff trieOff hlt' hLib).pK p).maxCount ≤ maxWidth b :=
  (SymbolicTermProg.shiftLib_maxCount _ _ _ _ _).trans_le (R.tieSymLocal_pK_maxCount_le b p)

end RestorationData

end Superlinear.CompressionBridge
