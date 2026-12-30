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

public import ModelTransfer.Circuits
public import Mathlib.Algebra.Polynomial.FieldDivision
import ModelTransfer.Prob
import ModelTransfer.T2Predicate
import ModelTransfer.T3LocalDecode
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Glue chaining `T1`, `T2`, and `T3` into simultaneous `(T5)` decoding

Formalizes the three `T1–T3` glue theorems specified in `Challenge.lean`:
* `t2_correlation_implies_t4_score`
* `t2_block_refresh_to_hybrid_correlation`
* `t3_end_to_end_simultaneous_decoding`
-/

@[expose] public section

namespace ModelTransfer

/-- Existential correlation `(T2)` implies the `(T4)` average Fourier correlation bound. -/
theorem t2_correlation_implies_t4_score {F : Type*} [Field F] [Fintype F] {b : ℕ}
    (lam : F →+ ZMod 2) (P : MvPolynomial (Fin b) F) (U : (Fin b → F) → F → Bool)
    {delta : ℝ}
    (hcorr : delta ≤ |uniformAvg (fun p : (Fin b → F) × F =>
      pmOne (xor (U p.fst p.snd) (decide (lam (p.snd * MvPolynomial.eval p.fst P) = 1))))|) :
    delta ≤ uniformAvg (fun y : Fin b → F => corrScore lam U y (MvPolynomial.eval y P)) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hpm : ∀ (c : Bool) (x : ZMod 2),
      pmOne (xor c (decide (x = 1))) = pmOne c * pmOneZ2 x := by
    intro c x
    rw [pmOne_xor]
    congr 1
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp [pmOne, pmOneZ2, h01]
    · simp [pmOne, pmOneZ2, h10]
  let G : (Fin b → F) → F → ℝ := fun y u =>
    pmOne (U y u) * pmOneZ2 (lam (u * MvPolynomial.eval y P))
  have hsplit : uniformAvg (fun p : (Fin b → F) × F =>
      pmOne (xor (U p.fst p.snd) (decide (lam (p.snd * MvPolynomial.eval p.fst P) = 1)))) =
      uniformAvg (fun y : Fin b → F => uniformAvg (fun u : F => G y u)) := by
    rw [← uniformAvg_prod G]
    congr 1
    funext p
    exact hpm _ _
  rw [hsplit] at hcorr
  exact hcorr.trans (abs_uniformAvg_le _)

/-- End-to-end `T2` composition: `(T3)` block refresh bound feeds directly into `(T2)`
hybrid correlation extraction. -/
theorem t2_block_refresh_to_hybrid_correlation {F FQ : Type*} [Field F] [Fintype F]
    [Field FQ] [Finite FQ] [DecidableEq FQ]
    {N L a wH : ℕ} (hN : 2 ≤ N) (hNL : (N : ℝ) ≤ (2 : ℝ) ^ L)
    (hFq : (N : ℝ) ^ 40 ≤ (Fintype.card F : ℝ))
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0)
    (E : (Fin (N ^ 2) → ZMod 2) → (Fin a → Bool) → Bool)
    (f : (Fin a → Bool) → Bool) (pStar : Fin (N ^ 2) → ZMod 2)
    (hpStar : ∀ y : Fin a → Bool, E pStar y = f y)
    (rowIdx : Fin a → FQ)
    (π : Fin (N ^ 2 + 1) → Fin (32 * L + wH) → Polynomial FQ)
    (decodeHash : (Fin wH → Bool) ≃ F × F × ZMod 2)
    {delta : ℝ}
    (hgap : delta ≤
      2 * (1 / ((N ^ 2 + 1 : ℕ) : ℝ) - 2 / (N : ℝ) ^ 12) / ((32 * L + wH : ℕ) : ℝ)) :
    ∃ (j : Fin (N ^ 2 + 1)) (t : Fin (32 * L + wH)) (c : Bool)
      (rPref : Fin t.val → Bool) (Aext : Fin a → FQ → Bool),
      let i : Fin (N ^ 2 + 2) := if t.val < 32 * L then j.castSucc else j.succ
      let U : (Fin a → Bool) → Bool := fun y =>
        let A' := substPolyAddr rowIdx Aext (π j t) y
        let L' := hybridLbls f rowIdx Aext π j t rPref c y
        letI := Classical.propDecidable
        decide (BStar lam E
          (fun j' k => evalPolyAddr rowIdx A' (π j' (Fin.castAdd wH k)))
          (fun j' k => L' j' (Fin.castAdd wH k))
          (fun j' => decodeHash (fun k => L' j' (Fin.natAdd (32 * L) k))) i)
      delta ≤ |uniformAvg (fun y : Fin a → Bool => pmOne (xor (U y) (f y)))| := by
  let _ : Fintype FQ := Fintype.ofFinite FQ
  let e : (Fin (32 * L + wH) → Bool) ≃ (Fin (32 * L) → Bool) × (F × F × ZMod 2) :=
    ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (Equiv.refl _) decodeHash)
  have he : ∀ r : Fin (32 * L + wH) → Bool,
      e r = (fun k => r (Fin.castAdd wH k), decodeHash (fun k => r (Fin.natAdd (32 * L) k))) := by
    intro r
    simp [e, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr, Function.comp_def]
  have hrefresh : ∀ j : Fin (N ^ 2 + 1),
      uniformAvg (fun p : (Fin a → FQ → Bool) × (Fin (32 * L + wH) → Bool) =>
        WBlock lam E
          (fun j' k => evalPolyAddr rowIdx p.fst (π j' (Fin.castAdd wH k)))
          (fun j' k =>
            if j' = j then p.snd (Fin.castAdd wH k)
            else f (evalPolyAddr rowIdx p.fst (π j' (Fin.castAdd wH k))))
          (fun j' =>
            decodeHash (fun k =>
              if j' = j then p.snd (Fin.natAdd (32 * L) k)
              else f (evalPolyAddr rowIdx p.fst (π j' (Fin.natAdd (32 * L) k))))) j) ≤
        2 / (N : ℝ) ^ 12 := by
    intro j
    let G : (Fin a → FQ → Bool) → (Fin (32 * L + wH) → Bool) → ℝ := fun A r =>
      WBlock lam E
        (fun j' k => evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k)))
        (fun j' k =>
          if j' = j then r (Fin.castAdd wH k)
          else f (evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k))))
        (fun j' =>
          decodeHash (fun k =>
            if j' = j then r (Fin.natAdd (32 * L) k)
            else f (evalPolyAddr rowIdx A (π j' (Fin.natAdd (32 * L) k))))) j
    have hinner : ∀ A : Fin a → FQ → Bool,
        uniformAvg (fun r => G A r) ≤ 2 / (N : ℝ) ^ 12 := by
      intro A
      let addrs : Fin (N ^ 2 + 1) → Fin (32 * L) → (Fin a → Bool) :=
        fun j' k => evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k))
      let trainLbls : Fin (N ^ 2 + 1) → Fin (32 * L) → Bool :=
        fun j' k => f (evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k)))
      let hashParams : Fin (N ^ 2 + 1) → F × F × ZMod 2 :=
        fun j' => decodeHash (fun k => f (evalPolyAddr rowIdx A (π j' (Fin.natAdd (32 * L) k))))
      let g : (Fin (32 * L) → Bool) × (F × F × ZMod 2) → ℝ := fun blk =>
        WBlock lam E addrs (Function.update trainLbls j blk.fst)
          (Function.update hashParams j blk.snd) j
      have hpt : ∀ r, G A r = g (e r) := by
        intro r
        rw [he r]
        have hL : (fun j' k =>
            if j' = j then r (Fin.castAdd wH k)
            else f (evalPolyAddr rowIdx A (π j' (Fin.castAdd wH k)))) =
            Function.update trainLbls j (fun k => r (Fin.castAdd wH k)) := by
          funext j' k
          by_cases h : j' = j
          · subst h
            simp
          · simp [h, trainLbls]
        have hH : (fun j' =>
            decodeHash (fun k =>
              if j' = j then r (Fin.natAdd (32 * L) k)
              else f (evalPolyAddr rowIdx A (π j' (Fin.natAdd (32 * L) k))))) =
            Function.update hashParams j (decodeHash (fun k => r (Fin.natAdd (32 * L) k))) := by
          funext j'
          by_cases h : j' = j
          · subst h
            simp
          · simp [h, hashParams]
        simp only [G, g, addrs, hL, hH]
      calc uniformAvg (fun r => G A r) = uniformAvg (fun r => g (e r)) := by
            simp only [hpt]
        _ = uniformAvg g := uniformAvg_equiv e g
        _ ≤ 2 / (N : ℝ) ^ 12 :=
            block_refresh_bound_T3 hN hNL hFq lam hlam E addrs trainLbls hashParams j
    calc _ = uniformAvg (fun A => uniformAvg (fun r => G A r)) := uniformAvg_prod G
      _ ≤ uniformAvg (fun _ : Fin a → FQ → Bool => 2 / (N : ℝ) ^ 12) :=
          uniformAvg_le_uniformAvg hinner
      _ = 2 / (N : ℝ) ^ 12 := uniformAvg_const _
  obtain ⟨j, t, c, rPref, Aext, h⟩ :=
    hybrid_existential_correlation_T2 (wT := 32 * L) lam E f pStar hpStar rowIdx π decodeHash
      (2 / (N : ℝ) ^ 12) hrefresh
  exact ⟨j, t, c, rPref, Aext, le_trans hgap h⟩

/-- End-to-end `T3` composition: simultaneous majority trials certify every request `(j, x)`
correctly (strict majority for `P_j(x)`, never strict majority for any `v ≠ P_j(x)`). -/
theorem t3_end_to_end_simultaneous_decoding {F : Type*} [Field F] [Fintype F]
    {J b T : ℕ} (hF : 2 ≤ Fintype.card F) (hT : 1 ≤ T)
    (lam : F →+ ZMod 2) (hlam : lam ≠ 0)
    (P : Fin J → MvPolynomial (Fin b) F) (hP : ∀ j : Fin J, (P j).totalDegree ≤ b)
    (U : Fin J → (Fin b → F) → F → Bool) (muHat : Fin J → ℝ)
    {delta : ℝ} (hdelta : 0 < delta)
    (hq1 : (1 : ℝ) / (Fintype.card F : ℝ) ≤ min ((delta / 128) / 2) (delta / 8))
    (hq2 : 2 * (b : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ 2 / 32)
    (ht6 : 4 / ((Fintype.card F : ℝ) * (delta / 128) ^ 2) +
        64 / ((Fintype.card F : ℝ) * delta ^ 2) +
        (32 * delta⁻¹ ^ 2 * (2 * (b : ℝ))) / ((Fintype.card F : ℝ) - 1) ≤ (1 : ℝ) / 64)
    (hunion : (J : ℝ) * (Fintype.card F : ℝ) ^ b * ((2 : ℝ)⁻¹) ^ (2 * T) < 1)
    (hmu1 : ∀ j : Fin J,
      uniformAvg (fun p : (Fin b → F) × F => if U j p.fst p.snd then (1 : ℝ) else 0) -
        delta / 128 ≤ muHat j)
    (hmu2 : ∀ j : Fin J,
      muHat j ≤ uniformAvg (fun p : (Fin b → F) × F => if U j p.fst p.snd then (1 : ℝ) else 0))
    (hT4 : ∀ j : Fin J,
      delta ≤ uniformAvg (fun y : Fin b → F => corrScore lam (U j) y (MvPolynomial.eval y (P j)))) :
    let rho : ℝ := delta / 128
    ∃ trials : Fin T → (Fin J → {a : F // a ≠ 0} × (Fin b → F) × (Fin b → F)),
      ∀ (j : Fin J) (x : Fin b → F),
        T < 2 * (letI := Classical.propDecidable
          (Finset.univ.filter fun t : Fin T =>
            ∃ G tildeU, PassesT5 lam (P j) (U j) x (trials t j).snd.fst (trials t j).snd.snd
              (trials t j).fst.val (muHat j) rho delta (MvPolynomial.eval x (P j)) G tildeU)).card ∧
        ∀ v : F, v ≠ MvPolynomial.eval x (P j) →
          2 * (letI := Classical.propDecidable
            (Finset.univ.filter fun t : Fin T =>
              ∃ G tildeU, PassesT5 lam (P j) (U j) x (trials t j).snd.fst (trials t j).snd.snd
                (trials t j).fst.val (muHat j) rho delta v G tildeU)).card < T := by
  classical
  intro rho
  have hne : Nonempty ({a : F // a ≠ 0} × (Fin b → F) × (Fin b → F)) :=
    ⟨(⟨1, one_ne_zero⟩, 0, 0)⟩
  let eqv := Fintype.equivFin (Fin J × (Fin b → F))
  let BadT : Fin J → (Fin b → F) → {a : F // a ≠ 0} × (Fin b → F) × (Fin b → F) → Prop :=
    fun j x tr =>
      ¬ (∃ G tildeU, PassesT5 lam (P j) (U j) x tr.snd.fst tr.snd.snd tr.fst.val (muHat j) rho
          delta (MvPolynomial.eval x (P j)) G tildeU) ∨
      (∃ v G tildeU, v ≠ MvPolynomial.eval x (P j) ∧
          PassesT5 lam (P j) (U j) x tr.snd.fst tr.snd.snd tr.fst.val (muHat j) rho delta v G
            tildeU)
  let Bad : Fin (Fintype.card (Fin J × (Fin b → F))) →
      {a : F // a ≠ 0} × (Fin b → F) × (Fin b → F) → Prop :=
    fun r tr => BadT (eqv.symm r).fst (eqv.symm r).snd tr
  have hbad : ∀ r, uniformProb (Bad r) ≤ (1 : ℝ) / 64 := fun r =>
    le_trans (single_trial_completeness_and_soundness_T6 hF lam hlam (P _) (hP _) (U _) _
      hdelta hq1 hq2 (hmu1 _) (hmu2 _) (hT4 _)) ht6
  have hR : ((Fintype.card (Fin J × (Fin b → F)) : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (2 * T) < 1 := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hunion
  obtain ⟨trials0, htr⟩ := simultaneous_majority_trials hT Bad hbad hR
  refine ⟨fun t _ => trials0 t, fun j x => ?_⟩
  dsimp only
  have hb := htr (eqv (j, x))
  simp only [Bad, Equiv.symm_apply_apply] at hb
  have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : Fin T => ∃ G tildeU, PassesT5 lam (P j) (U j) x (trials0 t).snd.fst
      (trials0 t).snd.snd (trials0 t).fst.val (muHat j) rho delta
      (MvPolynomial.eval x (P j)) G tildeU)
  rw [Finset.card_univ, Fintype.card_fin] at hcompl
  constructor
  · have hsub : (Finset.univ.filter fun t : Fin T => ¬ ∃ G tildeU, PassesT5 lam (P j) (U j) x
        (trials0 t).snd.fst (trials0 t).snd.snd (trials0 t).fst.val (muHat j) rho delta
        (MvPolynomial.eval x (P j)) G tildeU).card ≤
        (Finset.univ.filter fun t : Fin T => BadT j x (trials0 t)).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact Or.inl ht
    convert (show T < 2 * (Finset.univ.filter fun t : Fin T => ∃ G tildeU,
        PassesT5 lam (P j) (U j) x (trials0 t).snd.fst (trials0 t).snd.snd (trials0 t).fst.val
          (muHat j) rho delta (MvPolynomial.eval x (P j)) G tildeU).card by omega)
  · intro v hv
    have hsub : (Finset.univ.filter fun t : Fin T => ∃ G tildeU, PassesT5 lam (P j) (U j) x
        (trials0 t).snd.fst (trials0 t).snd.snd (trials0 t).fst.val (muHat j) rho delta
        v G tildeU).card ≤
        (Finset.univ.filter fun t : Fin T => BadT j x (trials0 t)).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨G, tildeU, hp⟩ := ht
      exact Or.inr ⟨v, G, tildeU, hv, hp⟩
    convert (show 2 * (Finset.univ.filter fun t : Fin T => ∃ G tildeU,
        PassesT5 lam (P j) (U j) x (trials0 t).snd.fst (trials0 t).snd.snd (trials0 t).fst.val
          (muHat j) rho delta v G tildeU).card < T by omega)

end ModelTransfer
