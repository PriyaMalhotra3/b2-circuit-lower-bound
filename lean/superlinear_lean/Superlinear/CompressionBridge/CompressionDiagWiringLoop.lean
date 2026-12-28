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

public import Superlinear.CompressionBridge.CompressionDiagWiringBudget

/-!
# Compression-to-Diag Parameterized Outer Loop and Assembly (`§4B.4d`)

Builds the complete `CompMemStmtData M C` assembly parameterized over abstract `MemStmt` drivers
(`initStmt`, `packStmt`, `raiseStmt`, `restStmt`) packed in `WiringDrivers`:
1. Single-step unfolding lemmas connecting `wiringStepTapeDecoder` and `canonWSymChainPtw` at
   `k < t * (s₀ + 1)` to `substIterGood`, `canonPackCompileAux`, `canonRaiseCompile`, and
   `canonRestCompilePtw` without unfolding `pairedInitCanonSymFactorsWith`.
2. `WiringPersistentOK` (static tables, `CanonEquivMemOK`, choice tape, persistent scalar slots)
   and `WiringGraphBounds` (uniform prefix-history bounds and post-raise bounds).
3. Good-case and bad-case (first-failure rejection) execution of the `t`-block `hForRange` loop.
4. `wiringMkMs`, `instrCount` independence, `termEmitCost` / `termEmitHeapSz` bounds, and
   `wiring_compMemStmtData_of_drivers`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section WiringStepUnfold

/-! ### 1. Polymorphic step-unfolding and choice-decoding bridges -/

private lemma wl_symGraphMem_ofWidthEq {P Q : CanonCfg → Prop}
    {τ₁ τ₂ : CanonWidthStep P Q} (heq₁ heq₂ : τ₁ = τ₂)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (S : CanonSymStep τ₁ lib Fblk Opos Hc Mc Astep Wstep Dstep)
    (d : WiringOneStepDec τ₁)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ)
    (s : Fin (d.bits cf h b) → Bool) (hs : d.good cf h b s)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm : ℕ → ℕ} {hpLo : ℕ}
    (hM : SymGraphMem wm (τ₁.next cf h b (d.equiv cf h b ⟨s, hs⟩))
      (τ₁.b' cf h b (d.equiv cf h b ⟨s, hs⟩))
      (S.compile cf h b (d.equiv cf h b ⟨s, hs⟩) C) hpLo) :
    SymGraphMem wm (τ₂.next cf h b ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩))
      (τ₂.b' cf h b ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩))
      ((S.ofWidthEq heq₂).compile cf h b ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩) C) hpLo := by
  cases heq₁; exact hM

private lemma wl_symGraphMem_ofWidthEq_ptw {P Q : CanonCfg → Prop}
    {τ₁ τ₂ : CanonWidthStep P Q} (heq₁ heq₂ : τ₁ = τ₂)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ}
    (S : CanonSymStepPtw τ₁ lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw)
    (d : WiringOneStepDec τ₁)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ)
    (s : Fin (d.bits cf h b) → Bool) (hs : d.good cf h b s)
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm : ℕ → ℕ} {hpLo : ℕ}
    (hM : SymGraphMem wm (τ₁.next cf h b (d.equiv cf h b ⟨s, hs⟩))
      (τ₁.b' cf h b (d.equiv cf h b ⟨s, hs⟩))
      (S.toCanonSymStep.compile cf h b (d.equiv cf h b ⟨s, hs⟩) C) hpLo) :
    SymGraphMem wm (τ₂.next cf h b ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩))
      (τ₂.b' cf h b ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩))
      ((S.ofWidthEq heq₂).toCanonSymStep.compile cf h b
        ((d.ofEq heq₁).equiv cf h b ⟨s, hs⟩) C) hpLo := by
  cases heq₁; exact hM

private lemma wl_dec_sym_congr {P Q : CanonCfg → Prop} {τ : CanonWidthStep P Q}
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    {d₁ d₂ : WiringOneStepDec τ} (hd : d₁ = d₂)
    {S₁ S₂ : CanonSymStep τ lib Fblk Opos Hc Mc Astep Wstep Dstep} (hS : S₁ = S₂)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) (bits : ℕ → Bool) (ptr : ℕ)
    (hs₁ : d₁.good cf h b (leBitsSlice bits ptr (d₁.bits cf h b)))
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm : ℕ → ℕ} {hpLo : ℕ}
    (hM : ∀ hs₂ : d₂.good cf h b (leBitsSlice bits ptr (d₂.bits cf h b)),
      SymGraphMem wm (τ.next cf h b (d₂.equiv cf h b ⟨_, hs₂⟩))
        (τ.b' cf h b (d₂.equiv cf h b ⟨_, hs₂⟩))
        (S₂.compile cf h b (d₂.equiv cf h b ⟨_, hs₂⟩) C) hpLo) :
    SymGraphMem wm (τ.next cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (τ.b' cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (S₁.compile cf h b (d₁.equiv cf h b ⟨_, hs₁⟩) C) hpLo := by
  subst hd; subst hS; exact hM hs₁

private lemma wl_dec_good_congr {P Q : CanonCfg → Prop} {τ : CanonWidthStep P Q}
    {d₁ d₂ : WiringOneStepDec τ} (hd : d₁ = d₂)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) (bits : ℕ → Bool) (ptr : ℕ) :
    d₁.bits cf h b = d₂.bits cf h b ∧
    (d₁.good cf h b (leBitsSlice bits ptr (d₁.bits cf h b)) ↔
      d₂.good cf h b (leBitsSlice bits ptr (d₂.bits cf h b))) := by
  subst hd; exact ⟨rfl, Iff.rfl⟩

private lemma wl_substIdx_congr_bits {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : Γ → Nw.I → ℕ) {eS eE bS bE : ℕ} (heS : eS = bS) (heE : eE = bE)
    (bits : ℕ → Bool) (ptr : ℕ) :
    numΓ * (eS + Fintype.card Nw.E * eE) = numΓ * (bS + Fintype.card Nw.E * bE) ∧
    (substIdxGood E cΓ (eIdx Nw) a eS eE
        (leBitsSlice bits ptr (numΓ * (eS + Fintype.card Nw.E * eE))) ↔
      substIdxGood E cΓ (eIdx Nw) a bS bE
        (leBitsSlice bits ptr (numΓ * (bS + Fintype.card Nw.E * bE)))) := by
  subst heS; subst heE; exact ⟨rfl, Iff.rfl⟩

private lemma wl_substIdxEquiv_congr_bits {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : Γ → Nw.I → ℕ) {eS eE bS bE : ℕ} (heS : eS = bS) (heE : eE = bE)
    (hS1 : ∀ γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ eS)
    (hE1 : ∀ γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ eE)
    (hS2 : ∀ γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ bS)
    (hE2 : ∀ γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ bE)
    (bits : ℕ → Bool) (ptr : ℕ)
    (hs1 : substIdxGood E cΓ (eIdx Nw) a eS eE
      (leBitsSlice bits ptr (numΓ * (eS + Fintype.card Nw.E * eE))))
    (hs2 : substIdxGood E cΓ (eIdx Nw) a bS bE
      (leBitsSlice bits ptr (numΓ * (bS + Fintype.card Nw.E * bE)))) :
    substIdxEquiv E cΓ (eIdx Nw) a hS1 hE1 ⟨_, hs1⟩ =
      substIdxEquiv E cΓ (eIdx Nw) a hS2 hE2 ⟨_, hs2⟩ := by
  subst heS; subst heE; rfl

private lemma wl_substIdxEquiv_choiceEq {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} {numΓ : ℕ} (cΓ : Fin numΓ ≃ Γ)
    (a : Γ → Nw.I → ℕ) {N base ptr bS bE : ℕ} {x : Fin N → Bool} {wm : ℕ → ℕ}
    (ht : WiringTapeMem base x wm)
    (hfit : ptr + numΓ * (bS + Fintype.card Nw.E * bE) ≤ N)
    (hS : ∀ γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ bS)
    (hE : ∀ γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ bE)
    (hs : substIdxGood E cΓ (eIdx Nw) a bS bE
      (leBitsSlice (leBitsExtend x) ptr (numΓ * (bS + Fintype.card Nw.E * bE))))
    (γ : Fin numΓ) :
    let p := decodeSubstChoice wm (base + ptr) bS bE (Fintype.card Nw.E) γ.val
    (substIdxEquiv E cΓ (eIdx Nw) a hS hE ⟨_, hs⟩ (cΓ γ)).1 =
      (p.1, fun e => p.2 (eIdx Nw e)) := by
  intro p
  have ha := substIdxEquiv_apply E cΓ (eIdx Nw) a hS hE _ hs (cΓ γ)
  dsimp only at ha
  rw [cΓ.symm_apply_apply] at ha
  have hd := wiring_decodeSubstChoice_eq_leBitsTuple ht hfit γ
  rw [ha, ← hd]

private lemma wl_wchain_dec_lt (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE k : ℕ) (h : k < t * (EB0.s₀ + 1)) :
    wiringWChainOneStepDec EB0 t Lfin bS bE k =
      ((wiringWTauOneStepDec EB0 t Lfin bS bE k h).weaken
        (wiring_trunc_lt_in h) (wiring_trunc_lt_out h)).ofEq
        (by
          have h' : k < t * ((bridge_normalizeExplicitParams EB0).s₀ + 1) := h
          unfold canonWChain truncCanonWidth; rw [dif_pos h']; rfl) := by
  unfold wiringWChainOneStepDec; exact dif_pos h

private lemma wl_wchain_sym_lt (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin k : ℕ) (h : k < t * (EB0.s₀ + 1)) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k =
      ((canonWSymTauPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h).weaken
        (wiring_trunc_lt_in h) (wiring_trunc_lt_out h)).ofWidthEq
        (by
          have h' : k < t * (B.s₀ + 1) := h
          unfold canonWChain truncCanonWidth; rw [dif_pos h']; rfl) := by
  intro B
  have h' : k < t * (B.s₀ + 1) := h
  unfold canonWSymChainPtw; exact dif_pos h'

private lemma wl_wtau_dec_pack (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : k % (EB0.s₀ + 1) < EB0.s₀) :
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    wiringWTauOneStepDec EB0 t Lfin bS bE k h =
      ((wiringPackOneStepDec EB0 (degExp (k % (EB0.s₀ + 1))) L'' bS bE).weaken
        (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk)
        (wiring_pack_hQ EB0.s₀ EB0.kD t Lfin k hk)).ofEq
        (by
          have hk' : k % ((bridge_normalizeExplicitParams EB0).s₀ + 1) <
              (bridge_normalizeExplicitParams EB0).s₀ := hk
          unfold canonWTau; rw [dif_pos hk']; rfl) := by
  unfold wiringWTauOneStepDec; exact dif_pos hk

private lemma wl_wtau_dec_rest (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : ¬ k % (EB0.s₀ + 1) < EB0.s₀) :
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    wiringWTauOneStepDec EB0 t Lfin bS bE k h =
      ((wiringRaiseRestOneStepDec EB0 L'' bS bE).weaken
        (wiring_rest_hP EB0.s₀ EB0.kD t Lfin k h hk)
        (wiring_rest_hQ EB0.s₀ EB0.kD t Lfin k hk)).ofEq
        (by
          have hk' : ¬ k % ((bridge_normalizeExplicitParams EB0).s₀ + 1) <
              (bridge_normalizeExplicitParams EB0).s₀ := hk
          unfold canonWTau; rw [dif_neg hk']; rfl) := by
  unfold wiringWTauOneStepDec; exact dif_neg hk

private lemma wl_wtau_sym_pack (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : k % (EB0.s₀ + 1) < EB0.s₀) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    canonWSymTauPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h =
      canonWSymTauPtwPack B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h hk := by
  intro B
  have hk' : k % (B.s₀ + 1) < B.s₀ := hk
  unfold canonWSymTauPtw; exact dif_pos hk'

private lemma wl_wtau_sym_rest (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : ¬ k % (EB0.s₀ + 1) < EB0.s₀) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    canonWSymTauPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h =
      canonWSymTauPtwRest B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h hk := by
  intro B
  have hk' : ¬ k % (B.s₀ + 1) < B.s₀ := hk
  unfold canonWSymTauPtw; exact dif_neg hk'

private lemma wl_dec_sym_ofEq {P Q : CanonCfg → Prop}
    {τ₀ τ : CanonWidthStep P Q} {heq₁ heq₂ : τ₀ = τ}
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    {d₀ : WiringOneStepDec τ₀} {d₁ : WiringOneStepDec τ} (hd : d₁ = d₀.ofEq heq₁)
    {S₀ : CanonSymStep τ₀ lib Fblk Opos Hc Mc Astep Wstep Dstep}
    {S₁ : CanonSymStep τ lib Fblk Opos Hc Mc Astep Wstep Dstep}
    (hS : S₁ = S₀.ofWidthEq heq₂)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) (bits : ℕ → Bool) (ptr : ℕ)
    (hs₁ : d₁.good cf h b (leBitsSlice bits ptr (d₁.bits cf h b)))
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm : ℕ → ℕ} {hpLo : ℕ}
    (hM : ∀ hs₀ : d₀.good cf h b (leBitsSlice bits ptr (d₀.bits cf h b)),
      SymGraphMem wm (τ₀.next cf h b (d₀.equiv cf h b ⟨_, hs₀⟩))
        (τ₀.b' cf h b (d₀.equiv cf h b ⟨_, hs₀⟩))
        (S₀.compile cf h b (d₀.equiv cf h b ⟨_, hs₀⟩) C) hpLo) :
    SymGraphMem wm (τ.next cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (τ.b' cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (S₁.compile cf h b (d₁.equiv cf h b ⟨_, hs₁⟩) C) hpLo := by
  subst hd; subst hS; cases heq₁; exact hM hs₁

private lemma wl_dec_sym_ofEq_ptw {P Q : CanonCfg → Prop}
    {τ₀ τ : CanonWidthStep P Q} {heq₁ heq₂ : τ₀ = τ}
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw : ℕ}
    {d₀ : WiringOneStepDec τ₀} {d₁ : WiringOneStepDec τ} (hd : d₁ = d₀.ofEq heq₁)
    {S₀ : CanonSymStepPtw τ₀ lib Fblk Opos Hc Mc Astep Wstep Dstep Optw Fptw}
    {S₁ : CanonSymStep τ lib Fblk Opos Hc Mc Astep Wstep Dstep}
    (hS : S₁ = (S₀.ofWidthEq heq₂).toCanonSymStep)
    (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) (bits : ℕ → Bool) (ptr : ℕ)
    (hs₁ : d₁.good cf h b (leBitsSlice bits ptr (d₁.bits cf h b)))
    {F : LaneFactors cf.G b}
    (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    {wm : ℕ → ℕ} {hpLo : ℕ}
    (hM : ∀ hs₀ : d₀.good cf h b (leBitsSlice bits ptr (d₀.bits cf h b)),
      SymGraphMem wm (τ₀.next cf h b (d₀.equiv cf h b ⟨_, hs₀⟩))
        (τ₀.b' cf h b (d₀.equiv cf h b ⟨_, hs₀⟩))
        (S₀.toCanonSymStep.compile cf h b (d₀.equiv cf h b ⟨_, hs₀⟩) C) hpLo) :
    SymGraphMem wm (τ.next cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (τ.b' cf h b (d₁.equiv cf h b ⟨_, hs₁⟩))
      (S₁.compile cf h b (d₁.equiv cf h b ⟨_, hs₁⟩) C) hpLo := by
  subst hd; subst hS; cases heq₁; exact hM hs₁

private lemma wl_wtau_sym_pack_ex (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : k % (EB0.s₀ + 1) < EB0.s₀) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let m := degExp (k % (EB0.s₀ + 1))
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    let τp := canonPackStep m L'' EB.hC₀ (fun a' => (EB0.Esix.R a').toOuterWireRealization)
    let τ₀ := τp.weaken (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk)
      (wiring_pack_hQ EB0.s₀ EB0.kD t Lfin k hk)
    ∃ (S₀ : CanonSymStepPtw τ₀ (B.combLibOf initLib) (canonStepF B) (canonStepO B)
        (canonStepH B) (canonStepM B) (canonStepA B) (canonStepW B) (canonStepD B)
        (canonStepOptw B) (canonStepF B))
      (heq : τ₀ = canonWTau B rfl rfl t Lfin k h),
      canonWSymTauPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h =
        (S₀.ofWidthEq heq).toCanonSymStep ∧
      ∀ (cf : CanonCfg) (hcf : canonChainShp EB0.s₀ EB0.kD t Lfin k cf)
        (b : cf.G.Arc → ℕ)
        (ι : τp.Idx cf (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk cf hcf) b)
        {F : LaneFactors cf.G b}
        (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib)),
        (S₀.toCanonSymStep.compile cf hcf b ι Ccur).p =
          (canonPackCompileAux cf m L''
            (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk cf hcf).1
            (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk cf hcf).2
            b EB0.Esix.R _ rfl ι (B.combLibOf initLib) 2 (initLib.length + basicLibLen)
            (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
            (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur).p := by
  intro EB B m L'' τp τ₀
  have h1 := wl_wtau_sym_pack EB0 t Lfin k h hk
  refine ⟨_, _, h1, fun _ _ _ _ {_} _ => rfl⟩

private lemma wl_raiseRest_compile_p (s₀ kD : ℕ) (Dg : Deg4Graph (2 ^ kD))
    {H' C₀ : ℝ} (hH' : 0 ≤ H') (hC₀ : 0 ≤ C₀) {Csym : ℕ} {libD : List TermCircuit}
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
    (cf : CanonCfg) (hP : cf.G.d = 2 ^ degExp s₀ ∧ cf.G.L = kD + L'')
    (b : cf.G.Arc → ℕ) :
    let hn := le_trans (two_le_degExp s₀) hkD
    let cfR := canonRaiseCfg cf (degExp s₀) kD (kD + L'') hkD hP.1 hP.2
    let bR := canonRaiseWidth cf (degExp s₀) kD (kD + L'') hkD hP.1 hP.2 b
    let Rd := restData kD L'' hn Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → (deg4_matrix_net Dg (two_pow_pos_nat kD)).I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    ∀ (ι : (γ : Rd.TieGrp) → {q // q ∈ (Rzs (a γ)).admitted})
      {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib),
      let CR := canonRaiseCompile (degExp s₀) kD (kD + L'') hkD lib libEq heqLib hLibOK
        cf hP b Ccur
      ((canonRaiseRestSymStepPtwBundle s₀ kD Dg hH' hC₀ Rzs htrieD L'' hkD
          lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD).toCanonSymStep.compile
          cf hP b ⟨(), ι⟩ Ccur).p =
        (canonRestCompilePtw cfR kD L'' hn Dg rfl rfl bR hH' hC₀
          Rzs (fun a' v₀ ι₀ => (Rzs a').Kprog_trie ι₀ v₀)
          (fun a' => (Rzs a').toOuterWireRealization)
          (transportSymRz_toOuter rfl Dg (two_pow_pos_nat kD) Rd.d_pos Rzs)
          ι lib libEq libOffB libOffD heqLib hLibOK hLibB hLibD CR).p := by
  intro hn cfR bR Rd a ι F Ccur CR
  dsimp only [canonRaiseRestSymStepPtwBundle, CanonSymStepPtw.mono, CanonSymStep.mono,
    CanonSymStepPtw.comp, CanonSymStep.comp, CanonSymStep.compCompile,
    CanonSymFactors.congrFactors, canonRestSymStepPtwBundle, canonRaiseSymStep,
    canonRaiseStep]
  rfl

private lemma wl_wtau_sym_rest_ex_gen (B : LaneSymBlockParams)
    (htrie6 : B.trie₆ = []) (htrieD : B.trieD = [])
    (t Lfin k : ℕ) (h : k < t * (B.s₀ + 1)) (hk : ¬ k % (B.s₀ + 1) < B.s₀) :
    let L'' := Lfin + laneRem (chainCons B.s₀ B.kD) (t * (B.s₀ + 1)) (k + 1)
    let Rzs : (a : (deg4_matrix_net B.Dg (two_pow_pos_nat B.kD)).I → ℕ) →
        SymOuterWireRealization (deg4_matrix_net B.Dg (two_pow_pos_nat B.kD))
          a B.H' B.C₀' B.CsymD B.libD [] :=
      fun a => htrieD ▸ B.Rzs a
    let τrr := canonRaiseRestStep B.s₀ B.kD B.Dg B.hH' B.hC₀'
      (fun a' => (Rzs a').toOuterWireRealization) B.hkD L''
    let τ₀ := τrr.weaken (wiring_rest_hP B.s₀ B.kD t Lfin k h hk)
      (wiring_rest_hQ B.s₀ B.kD t Lfin k hk)
    let hn := le_trans (two_le_degExp B.s₀) B.hkD
    ∃ (S₀ : CanonSymStepPtw τ₀ (B.combLibOf initLib) (canonStepF B) (canonStepO B)
        (canonStepH B) (canonStepM B) (canonStepA B) (canonStepW B) (canonStepD B)
        (canonStepOptw B) (canonStepF B))
      (heq : τ₀ = canonWTau B htrie6 htrieD t Lfin k h),
      canonWSymTauPtw B htrie6 htrieD initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h =
        (S₀.ofWidthEq heq).toCanonSymStep ∧
      ∀ (cf : CanonCfg) (hcf : canonChainShp B.s₀ B.kD t Lfin k cf)
        (b : cf.G.Arc → ℕ),
        let hP := wiring_rest_hP B.s₀ B.kD t Lfin k h hk cf hcf
        let cfR := canonRaiseCfg cf (degExp B.s₀) B.kD (B.kD + L'') B.hkD hP.1 hP.2
        let bR := canonRaiseWidth cf (degExp B.s₀) B.kD (B.kD + L'') B.hkD hP.1 hP.2 b
        let Rd := restData B.kD L'' hn B.Dg cfR.G ⟨rfl, rfl⟩
        let a : Rd.TieGrp → (deg4_matrix_net B.Dg (two_pow_pos_nat B.kD)).I → ℕ :=
          fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
        ∀ (ι : (γ : Rd.TieGrp) → {q // q ∈ (Rzs (a γ)).admitted})
          {F : LaneFactors cf.G b}
          (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib)),
          let CR := canonRaiseCompile (degExp B.s₀) B.kD (B.kD + L'') B.hkD
            (B.combLibOf initLib) 2 (combLib_heqLib B initLib 2 wiring_initLib_eq2)
            (B.combLibOf_libTrieOK initLib_trieOK) cf hP b Ccur
          (S₀.toCanonSymStep.compile cf hcf b ⟨(), ι⟩ Ccur).p =
            (canonRestCompilePtw cfR B.kD L'' hn B.Dg rfl rfl bR B.hH' B.hC₀'
              Rzs (fun a' v₀ ι₀ => (Rzs a').Kprog_trie ι₀ v₀)
              (fun a' => (Rzs a').toOuterWireRealization)
              (transportSymRz_toOuter rfl B.Dg (two_pow_pos_nat B.kD) Rd.d_pos Rzs)
              ι (B.combLibOf initLib) 2 initLib.length
              (initLib.length + (compileLib basicLib).length + B.lib₆.length)
              (combLib_heqLib B initLib 2 wiring_initLib_eq2)
              (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
              (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR).p := by
  intro L'' Rzs τrr τ₀ hn
  have h1 : canonWSymTauPtw B htrie6 htrieD initLib initLib_trieOK 2 wiring_initLib_eq2
        t Lfin k h =
      canonWSymTauPtwRest B htrie6 htrieD initLib initLib_trieOK 2 wiring_initLib_eq2
        t Lfin k h hk := by
    unfold canonWSymTauPtw; exact dif_neg hk
  dsimp only [canonWSymTauPtwRest, canonWSymTauPtwRestBundle] at h1
  refine ⟨_, _, h1, fun cf hcf b ι {_} Ccur => ?_⟩
  dsimp only [CanonSymStepPtw.mono, CanonSymStep.mono, CanonSymStepPtw.weaken,
    CanonSymStep.weaken]
  exact wl_raiseRest_compile_p B.s₀ B.kD B.Dg B.hH' B.hC₀' Rzs
    (fun a v₀ ι₀ => SymOuterWireRealization.Kprog_trie (Rzs a) ι₀ v₀)
    L'' B.hkD (B.combLibOf initLib) 2 initLib.length
    (initLib.length + (compileLib basicLib).length + B.lib₆.length)
    (combLib_heqLib B initLib 2 wiring_initLib_eq2)
    (B.combLibOf_libTrieOK initLib_trieOK)
    (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
    (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi)
    cf (wiring_rest_hP B.s₀ B.kD t Lfin k h hk cf hcf) b ι Ccur

private lemma wl_wtau_sym_rest_ex (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin k : ℕ) (h : k < t * (EB0.s₀ + 1)) (hk : ¬ k % (EB0.s₀ + 1) < EB0.s₀) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    let τrr := canonRaiseRestStep EB0.s₀ EB0.kD EB0.Dg EB.hH' EB.hC₀'
      (fun a' => (EB0.ED.R a').toOuterWireRealization) EB0.hkD L''
    let τ₀ := τrr.weaken (wiring_rest_hP EB0.s₀ EB0.kD t Lfin k h hk)
      (wiring_rest_hQ EB0.s₀ EB0.kD t Lfin k hk)
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    ∃ (S₀ : CanonSymStepPtw τ₀ (B.combLibOf initLib) (canonStepF B) (canonStepO B)
        (canonStepH B) (canonStepM B) (canonStepA B) (canonStepW B) (canonStepD B)
        (canonStepOptw B) (canonStepF B))
      (heq : τ₀ = canonWTau B rfl rfl t Lfin k h),
      canonWSymTauPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin k h =
        (S₀.ofWidthEq heq).toCanonSymStep ∧
      ∀ (cf : CanonCfg) (hcf : canonChainShp EB0.s₀ EB0.kD t Lfin k cf)
        (b : cf.G.Arc → ℕ),
        let hP := wiring_rest_hP EB0.s₀ EB0.kD t Lfin k h hk cf hcf
        let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hP.1 hP.2
        let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hP.1 hP.2 b
        let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
        let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
          fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
        ∀ (ι : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted})
          {F : LaneFactors cf.G b}
          (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib)),
          let CR := canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
            (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
            (B.combLibOf_libTrieOK initLib_trieOK) cf hP b Ccur
          (S₀.toCanonSymStep.compile cf hcf b ⟨(), ι⟩ Ccur).p =
            (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
              EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
              (fun a' => (EB0.ED.R a').toOuterWireRealization)
              (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
              ι (B.combLibOf initLib) 2 initLib.length
              (initLib.length + basicLibLen + B.lib₆.length)
              (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
              (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR).p := by
  intro EB B L'' τrr τ₀ hn
  obtain ⟨S₀, heq, h1, h2⟩ := wl_wtau_sym_rest_ex_gen B rfl rfl t Lfin k h hk
  refine ⟨S₀, heq, h1, fun cf hcf b ι {_} Ccur => ?_⟩
  exact h2 cf hcf b ι Ccur

private lemma wl_pack_eff_eq (EB0 : ExplicitLaneSymBlockParams) {Wmax bS bE m L'' : ℕ}
    (hfit : WiringBitsFit EB0 Wmax bS bE) (cf : CanonCfg)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = lanePackBits m + L'')
    (b : cf.G.Arc → ℕ) (hW : maxWidth b ≤ Wmax) :
    let P := canonPackSetup cf.G hd hL cf.eX
    let a := canonPieceDem P (packDummy b)
    (∀ γ, detDepth EB0.Esix.T (a γ) * EB0.Esix.P.W.sm < 2 ^ bS) ∧
    (∀ γ, detDepth EB0.Esix.T (a γ) * EB0.Esix.P.W.Sm < 2 ^ bE) ∧
    wiringEffBitS EB0.Esix a bS = bS ∧
    wiringEffBitE EB0.Esix a bE = bE := by
  intro P a
  have ha : ∀ γ i, a γ i ≤ 2 * Wmax + 1 := fun γ i =>
    (canonPack_pieceDem_le P b γ i).trans (by omega)
  have hS : ∀ γ, detDepth EB0.Esix.T (a γ) * EB0.Esix.P.W.sm < 2 ^ bS := fun γ =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.Esix (a γ) (ha γ))) hfit.1
  have hE : ∀ γ, detDepth EB0.Esix.T (a γ) * EB0.Esix.P.W.Sm < 2 ^ bE := fun γ =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.Esix (a γ) (ha γ))) hfit.2.1
  exact ⟨hS, hE, wiringEffBitS_eq _ _ hS, wiringEffBitE_eq _ _ hE⟩

private lemma wl_rest_eff_eq (EB0 : ExplicitLaneSymBlockParams) {Wmax bS bE L'' : ℕ}
    (hfit : WiringBitsFit EB0 Wmax bS bE) (cf : CanonCfg)
    (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
    (b : cf.G.Arc → ℕ) (hW : maxWidth b ≤ Wmax) :
    let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL
    let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    (∀ γ, detDepth EB0.ED.T (a γ) * EB0.ED.P.W.sm < 2 ^ bS) ∧
    (∀ γ, detDepth EB0.ED.T (a γ) * EB0.ED.P.W.Sm < 2 ^ bE) ∧
    wiringEffBitS EB0.ED a bS = bS ∧
    wiringEffBitE EB0.ED a bE = bE := by
  intro cfR bR hn Rd a
  have hWR : maxWidth bR ≤ Wmax :=
    (maxWidth_le_iff bR Wmax).2 fun f =>
      (canonRaiseWidth_le cf _ _ _ EB0.hkD hd hL b f).trans hW
  have ha : ∀ γ ih, a γ ih ≤ Wmax := fun γ ih => (canonRest_tieWd_le Rd bR γ ih).trans hWR
  have hS : ∀ γ, detDepth EB0.ED.T (a γ) * EB0.ED.P.W.sm < 2 ^ bS := fun γ =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.ED (a γ) (ha γ))) hfit.2.2.1
  have hE : ∀ γ, detDepth EB0.ED.T (a γ) * EB0.ED.P.W.Sm < 2 ^ bE := fun γ =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.ED (a γ) (ha γ))) hfit.2.2.2
  exact ⟨hS, hE, wiringEffBitS_eq _ _ hS, wiringEffBitE_eq _ _ hE⟩

/-- Unfold `wiringStepTapeDecoder` and `canonWSymChainPtw` at a packing step `k % (s₀ + 1) < s₀`.
-/
lemma wiring_pack_step_unfold (EB0 : ExplicitLaneSymBlockParams)
    {t Lfin bS bE Wmax k N ptr : ℕ} (hfit : WiringBitsFit EB0 Wmax bS bE)
    (hk_lt : k < t * (EB0.s₀ + 1)) (hk_mod : k % (EB0.s₀ + 1) < EB0.s₀)
    (cf : CanonCfg)
    (hcf : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) k cf)
    (b : cf.G.Arc → ℕ) (hW : maxWidth b ≤ Wmax)
    {x : Fin N → Bool} {wm : ℕ → ℕ} (ht : WiringTapeMem 300 x wm) (hptr : ptr ≤ N) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin bS bE
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    let m := degExp (k % (EB0.s₀ + 1))
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    let hP := wiring_pack_hP EB0.s₀ EB0.kD t Lfin k hk_lt hk_mod cf
      (wiring_trunc_lt_in hk_lt cf hcf)
    let P := canonPackSetup cf.G hP.1 hP.2 cf.eX
    let a := canonPieceDem P (packDummy b)
    let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
    let len := numΓ * (bS + Fintype.card six_site_net.E * bE)
    let τp := canonPackStep m L'' EB.hC₀ (fun a' => (EB0.Esix.R a').toOuterWireRealization)
    D.stepBits k cf hcf b = len ∧
    ((∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix (packPieceEquiv P cf.eX) a
        wm (300 + ptr) (300 + N) bS bE γ) ↔
      ptr + D.stepBits k cf hcf b ≤ N ∧
      D.stepGood k cf hcf b (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b))) ∧
    (∀ (_hlen : ptr + D.stepBits k cf hcf b ≤ N)
      (hs : D.stepGood k cf hcf b (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b))),
      ∃ ι : τp.Idx cf hP b,
        (∀ γ : Fin numΓ,
          let q := decodeSubstChoice wm (300 + ptr) bS bE (Fintype.card six_site_net.E) γ.val
          (ι (packPieceEquiv P cf.eX γ)).1 = (q.1, fun e => q.2 (eIdx six_site_net e))) ∧
        ∀ {F : LaneFactors cf.G b}
          (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
          {wm' : ℕ → ℕ} {hpLo : ℕ},
          SymGraphMem wm' (τp.next cf hP b ι) (τp.b' cf hP b ι)
            (canonPackCompileAux cf m L'' hP.1 hP.2 b EB0.Esix.R _ rfl ι
              (B.combLibOf initLib) 2 (initLib.length + basicLibLen)
              (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur) hpLo →
          SymGraphMem wm' ((τ k).next cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩))
            ((τ k).b' cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩))
            ((σ k).compile cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩) Ccur) hpLo) := by
  intro EB B τ D σ m L'' hP P a numΓ len τp
  obtain ⟨hS, hE, heS, heE⟩ := wl_pack_eff_eq EB0 hfit cf hP.1 hP.2 b hW
  have hc1 := wl_dec_good_congr (wl_wchain_dec_lt EB0 t Lfin bS bE k hk_lt)
    cf hcf b (leBitsExtend x) ptr
  have hc2 := wl_dec_good_congr (wl_wtau_dec_pack EB0 t Lfin bS bE k hk_lt hk_mod)
    cf (wiring_trunc_lt_in hk_lt cf hcf) b (leBitsExtend x) ptr
  have hc3 := wl_substIdx_congr_bits EB0.Esix (packPieceEquiv P cf.eX) a heS heE
    (leBitsExtend x) ptr
  have hbits : D.stepBits k cf hcf b = len := (hc1.1.trans hc2.1).trans hc3.1
  have hgood_iff : D.stepGood k cf hcf b
        (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b)) ↔
      substIdxGood EB0.Esix (packPieceEquiv P cf.eX) (eIdx six_site_net) a bS bE
        (leBitsSlice (leBitsExtend x) ptr len) :=
    (hc1.2.trans hc2.2).trans hc3.2
  refine ⟨hbits, ?_, fun hlen hs => ?_⟩
  · exact (wiring_substIterGood_all_iff_substIdxGood sixSiteRatSpec EB0.Esix
      (packPieceEquiv P cf.eX) a (bS := bS) (bE := bE) ht hptr).trans
      (and_congr (by rw [hbits]) hgood_iff.symm)
  · have hlen' : ptr + len ≤ N := hbits ▸ hlen
    have hs' := hgood_iff.mp hs
    let ι : τp.Idx cf hP b :=
      substIdxEquiv EB0.Esix (packPieceEquiv P cf.eX) (eIdx six_site_net) a hS hE ⟨_, hs'⟩
    refine ⟨ι, wl_substIdxEquiv_choiceEq EB0.Esix (packPieceEquiv P cf.eX) a ht hlen' hS hE hs',
      fun {_} Ccur {wm' hpLo} hM => ?_⟩
    obtain ⟨S₀, _, hS₀, hcomp⟩ := wl_wtau_sym_pack_ex EB0 t Lfin k hk_lt hk_mod
    refine wl_dec_sym_ofEq (wl_wchain_dec_lt EB0 t Lfin bS bE k hk_lt)
      (wl_wchain_sym_lt EB0 t Lfin k hk_lt) cf hcf b (leBitsExtend x) ptr hs Ccur fun hs1 => ?_
    refine wl_dec_sym_ofEq_ptw (wl_wtau_dec_pack EB0 t Lfin bS bE k hk_lt hk_mod) hS₀
      cf (wiring_trunc_lt_in hk_lt cf hcf) b (leBitsExtend x) ptr hs1 Ccur fun hs2 => ?_
    let ι2 : τp.Idx cf hP b :=
      substIdxEquiv EB0.Esix (packPieceEquiv P cf.eX) (eIdx six_site_net) a
        (wiringEffBitS_lt EB0.Esix a bS) (wiringEffBitE_lt EB0.Esix a bE) ⟨_, hs2⟩
    have hι : ι2 = ι :=
      wl_substIdxEquiv_congr_bits EB0.Esix (packPieceEquiv P cf.eX) a heS heE _ _ hS hE
        (leBitsExtend x) ptr hs2 hs'
    refine wiring_symGraphMem_congr_p
      (hcomp cf (wiring_trunc_lt_in hk_lt cf hcf) b ι2 Ccur).symm ?_
    have haux : ∀ (ι' : τp.Idx cf hP b), ι' = ι →
        SymGraphMem wm' (τp.next cf hP b ι') (τp.b' cf hP b ι')
          (canonPackCompileAux cf m L'' hP.1 hP.2 b EB0.Esix.R _ rfl ι'
            (B.combLibOf initLib) 2 (initLib.length + basicLibLen)
            (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
            (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur) hpLo := by
      rintro _ rfl; exact hM
    exact haux ι2 hι

/-- Unfold `wiringStepTapeDecoder` and `canonWSymChainPtw` at a raise+restoration step
`¬ k % (s₀ + 1) < s₀`. -/
lemma wiring_rest_step_unfold (EB0 : ExplicitLaneSymBlockParams)
    {t Lfin bS bE Wmax k N ptr : ℕ} (hfit : WiringBitsFit EB0 Wmax bS bE)
    (hk_lt : k < t * (EB0.s₀ + 1)) (hk_mod : ¬ k % (EB0.s₀ + 1) < EB0.s₀)
    (cf : CanonCfg)
    (hcf : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) k cf)
    (b : cf.G.Arc → ℕ) (hW : maxWidth b ≤ Wmax)
    {x : Fin N → Bool} {wm : ℕ → ℕ} (ht : WiringTapeMem 300 x wm) (hptr : ptr ≤ N) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin bS bE
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
    let hP := wiring_rest_hP EB0.s₀ EB0.kD t Lfin k hk_lt hk_mod cf
      (wiring_trunc_lt_in hk_lt cf hcf)
    let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hP.1 hP.2
    let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hP.1 hP.2 b
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → Nw.I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    let numΓ := cfR.nX * 2 ^ Rd.L' * 2
    let len := numΓ * (bS + Fintype.card Nw.E * bE)
    let τr := canonRestStep EB0.kD L'' hn EB0.Dg EB.hH' EB.hC₀'
      (fun a' => (EB0.ED.R a').toOuterWireRealization)
    D.stepBits k cf hcf b = len ∧
    ((∀ γ : Fin numΓ, substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX) a
        wm (300 + ptr) (300 + N) bS bE γ) ↔
      ptr + D.stepBits k cf hcf b ≤ N ∧
      D.stepGood k cf hcf b (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b))) ∧
    (∀ (_hlen : ptr + D.stepBits k cf hcf b ≤ N)
      (hs : D.stepGood k cf hcf b (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b))),
      ∃ ι : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted},
        (∀ γ : Fin numΓ,
          let q := decodeSubstChoice wm (300 + ptr) bS bE (Fintype.card Nw.E) γ.val
          (ι (restTieGrpEquiv' Rd cfR.eX γ)).1 = (q.1, fun e => q.2 (eIdx Nw e))) ∧
        ∀ {F : LaneFactors cf.G b}
          (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
          {wm' : ℕ → ℕ} {hpLo : ℕ},
          let CR := canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
            (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
            (B.combLibOf_libTrieOK initLib_trieOK) cf hP b Ccur
          SymGraphMem wm' (τr.next cfR ⟨rfl, rfl⟩ bR ι) (τr.b' cfR ⟨rfl, rfl⟩ bR ι)
            (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
              EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
              (fun a' => (EB0.ED.R a').toOuterWireRealization)
              (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
              ι (B.combLibOf initLib) 2 initLib.length
              (initLib.length + basicLibLen + B.lib₆.length)
              (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
              (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR) hpLo →
          SymGraphMem wm' ((τ k).next cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩))
            ((τ k).b' cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩))
            ((σ k).compile cf hcf b (D.stepEquiv k cf hcf b ⟨_, hs⟩) Ccur) hpLo) := by
  intro EB B τ D σ L'' hP cfR bR hn Nw S_rn Rd a numΓ len τr
  obtain ⟨hS, hE, heS, heE⟩ := wl_rest_eff_eq EB0 hfit cf hP.1 hP.2 b hW
  have hc1 := wl_dec_good_congr (wl_wchain_dec_lt EB0 t Lfin bS bE k hk_lt)
    cf hcf b (leBitsExtend x) ptr
  have hc2 := wl_dec_good_congr (wl_wtau_dec_rest EB0 t Lfin bS bE k hk_lt hk_mod)
    cf (wiring_trunc_lt_in hk_lt cf hcf) b (leBitsExtend x) ptr
  have hc3 := wl_substIdx_congr_bits EB0.ED (restTieGrpEquiv' Rd cfR.eX) a heS heE
    (leBitsExtend x) ptr
  have hbits : D.stepBits k cf hcf b = len := (hc1.1.trans hc2.1).trans hc3.1
  have hgood_iff : D.stepGood k cf hcf b
        (leBitsSlice (leBitsExtend x) ptr (D.stepBits k cf hcf b)) ↔
      substIdxGood EB0.ED (restTieGrpEquiv' Rd cfR.eX) (eIdx Nw) a bS bE
        (leBitsSlice (leBitsExtend x) ptr len) :=
    (hc1.2.trans hc2.2).trans hc3.2
  refine ⟨hbits, ?_, fun hlen hs => ?_⟩
  · exact (wiring_substIterGood_all_iff_substIdxGood S_rn EB0.ED
      (restTieGrpEquiv' Rd cfR.eX) a (bS := bS) (bE := bE) ht hptr).trans
      (and_congr (by rw [hbits]) hgood_iff.symm)
  · have hlen' : ptr + len ≤ N := hbits ▸ hlen
    have hs' := hgood_iff.mp hs
    let ι : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted} :=
      substIdxEquiv EB0.ED (restTieGrpEquiv' Rd cfR.eX) (eIdx Nw) a hS hE ⟨_, hs'⟩
    refine ⟨ι, wl_substIdxEquiv_choiceEq EB0.ED (restTieGrpEquiv' Rd cfR.eX) a
        ht hlen' hS hE hs', fun {_} Ccur {wm' hpLo} hM => ?_⟩
    let CR := canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
      (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
      (B.combLibOf_libTrieOK initLib_trieOK) cf hP b Ccur
    obtain ⟨S₀, _, hS₀, hcomp⟩ := wl_wtau_sym_rest_ex EB0 t Lfin k hk_lt hk_mod
    refine wl_dec_sym_ofEq (wl_wchain_dec_lt EB0 t Lfin bS bE k hk_lt)
      (wl_wchain_sym_lt EB0 t Lfin k hk_lt) cf hcf b (leBitsExtend x) ptr hs Ccur fun hs1 => ?_
    refine wl_dec_sym_ofEq_ptw (wl_wtau_dec_rest EB0 t Lfin bS bE k hk_lt hk_mod) hS₀
      cf (wiring_trunc_lt_in hk_lt cf hcf) b (leBitsExtend x) ptr hs1 Ccur fun hs2 => ?_
    let ι2 : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted} :=
      substIdxEquiv EB0.ED (restTieGrpEquiv' Rd cfR.eX) (eIdx Nw) a
        (wiringEffBitS_lt EB0.ED a bS) (wiringEffBitE_lt EB0.ED a bE) ⟨_, hs2⟩
    have hι : ι2 = ι :=
      wl_substIdxEquiv_congr_bits EB0.ED (restTieGrpEquiv' Rd cfR.eX) a heS heE _ _ hS hE
        (leBitsExtend x) ptr hs2 hs'
    refine wiring_symGraphMem_congr_p
      (hcomp cf (wiring_trunc_lt_in hk_lt cf hcf) b ι2 Ccur).symm ?_
    have haux : ∀ (ι' : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted}), ι' = ι →
        SymGraphMem wm' (τr.next cfR ⟨rfl, rfl⟩ bR ι') (τr.b' cfR ⟨rfl, rfl⟩ bR ι')
          (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
            EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
            (fun a' => (EB0.ED.R a').toOuterWireRealization)
            (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
            ι' (B.combLibOf initLib) 2 initLib.length
            (initLib.length + basicLibLen + B.lib₆.length)
            (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
            (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
            (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR) hpLo := by
      rintro _ rfl; exact hM
    exact haux ι2 hι

end WiringStepUnfold

section WiringStateAndDrivers

/-! ### 2. Persistent memory invariant, graph bounds, and abstract driver contract -/

/-- Dynamic heap base right after choice tape `[300, 300 + N)`, static packing tables, and
`CanonEquiv` tables. -/
noncomputable def wiringHpLo (EB0 : ExplicitLaneSymBlockParams) (N : ℕ) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  diagStaticEnd EB (300 + N) + canonEquivSize EB.kD EB.s₀

/-- Scalar slots that every outer-loop step driver must preserve. -/
def wiringKeepSlots : List ℕ :=
  [dvTblDc0, dvW, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr,
    dvEqTblPtr, dvChoiceEnd, dvStepBnd, dvBlk]

/-- Scalar slots that `initStmt` must preserve (before the loop initializes `dvBlk`/`dvStepBnd`).
-/
def wiringInitKeepSlots : List ℕ :=
  [dvTblDc0, dvW, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr,
    dvEqTblPtr, dvChoicePtr, dvChoiceEnd]

/-- Persistent memory invariant maintained across `initStmt` and every outer-loop step. -/
structure WiringPersistentOK (EB0 : ExplicitLaneSymBlockParams) (N tblDc0 w : ℕ)
    (x : Fin N → Bool) (wm : ℕ → ℕ) : Prop where
  tape : WiringTapeMem 300 x wm
  stat :
    let EB := bridge_normalizeExplicitParams EB0
    let lib0 := 300 + N
    StaticPackMemOK EB lib0 (diagBase6 EB lib0) (diagBaseD EB lib0)
      (diagSixIdxP EB lib0) (diagDIdxP EB lib0) (diagDeg4P EB lib0) wm
  eqTbl :
    let EB := bridge_normalizeExplicitParams EB0
    CanonEquivMemOK EB (diagStaticEnd EB (300 + N)) wm
  hTblDc0 : wm dvTblDc0 = tblDc0
  hW : wm dvW = w
  hLibOff : wm dvLibOff = 300 + N
  hSixTbl : wm dvSixTbl = diagBase6 (bridge_normalizeExplicitParams EB0) (300 + N)
  hDTbl : wm dvDTbl = diagBaseD (bridge_normalizeExplicitParams EB0) (300 + N)
  hSixIdx : wm dvSixIdxPtr = diagSixIdxP (bridge_normalizeExplicitParams EB0) (300 + N)
  hDIdx : wm dvDIdxPtr = diagDIdxP (bridge_normalizeExplicitParams EB0) (300 + N)
  hDeg4 : wm dvDeg4Ptr = diagDeg4P (bridge_normalizeExplicitParams EB0) (300 + N)
  hEqTbl : wm dvEqTblPtr = diagStaticEnd (bridge_normalizeExplicitParams EB0) (300 + N)
  hCE : wm dvChoiceEnd = 300 + N

lemma wiringPersistentOK_frame {EB0 : ExplicitLaneSymBlockParams} {N tblDc0 w : ℕ}
    {x : Fin N → Bool} {wm wm' : ℕ → ℕ}
    (hP : WiringPersistentOK EB0 N tblDc0 w x wm)
    (hSc : ∀ a ∈ [dvTblDc0, dvW, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr,
      dvEqTblPtr, dvChoiceEnd], wm' a = wm a)
    (hMem : ∀ a, 300 ≤ a → a < wiringHpLo EB0 N → wm' a = wm a) :
    WiringPersistentOK EB0 N tblDc0 w x wm' := by
  let EB := bridge_normalizeExplicitParams EB0
  have hlib_le : 300 + N ≤ diagStaticEnd EB (300 + N) := Nat.le_add_right _ _
  have heq_le : diagStaticEnd EB (300 + N) ≤ wiringHpLo EB0 N := Nat.le_add_right _ _
  refine ⟨wiringTapeMem_frame hP.tape fun a h1 h2 => hMem a h1 (lt_of_lt_of_le h2
      (hlib_le.trans heq_le)),
    staticPackMemOK_frame EB (300 + N) (by omega) hP.stat fun a h1 h2 =>
      hMem a (by omega) (lt_of_lt_of_le h2 heq_le),
    canonEquivMemOK_frame hP.eqTbl fun a h1 h2 =>
      hMem a ((Nat.le_add_right 300 N).trans (hlib_le.trans h1)) h2,
    (hSc _ (by simp)).trans hP.hTblDc0, (hSc _ (by simp)).trans hP.hW,
    (hSc _ (by simp)).trans hP.hLibOff, (hSc _ (by simp)).trans hP.hSixTbl,
    (hSc _ (by simp)).trans hP.hDTbl, (hSc _ (by simp)).trans hP.hSixIdx,
    (hSc _ (by simp)).trans hP.hDIdx, (hSc _ (by simp)).trans hP.hDeg4,
    (hSc _ (by simp)).trans hP.hEqTbl, (hSc _ (by simp)).trans hP.hCE⟩

/-- Scalar-slot precondition provided to `initStmt` right after static-table initialization. -/
structure WiringInitScalarsOK (n numGates outWire eBeta eu A L w B0 R u circDc0 hpLo : ℕ)
    (wm : ℕ → ℕ) : Prop where
  hN : wm dvN = n
  hNG : wm dvNumGates = numGates
  hOW : wm dvOutWire = outWire
  hEB : wm dvEBeta = eBeta
  hEu : wm dvEu = eu
  hA : wm dvA = A
  hL : wm dvL = L
  hW : wm dvW = w
  hB0 : wm dvB0 = B0
  hR : wm dvR = R
  hU : wm dvU = u
  hCirc : wm dvCircDc0 = circDc0
  hHp : wm dvHeap = hpLo

/-- Uniform size bounds supplied to each step driver on the current symbolic lane graph. -/
structure WiringGraphBounds {lib : List TermCircuit} (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    {F : LaneFactors cf.G b} (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
    (npCap LCap WCap opsCap argsCap hidCap cntCap : ℕ) : Prop where
  hNumPos : cf.G.numPos ≤ npCap
  hL : cf.G.L ≤ LCap
  hW : maxWidth b ≤ WCap
  hSumOps : ∑ pos : cf.G.Pos, (C.p pos).ops.length ≤ opsCap
  hArgs : ∀ pos, ∀ op ∈ (C.p pos).ops, op.argsLen ≤ argsCap
  hHid : ∀ pos, (C.p pos).numHid ≤ hidCap
  hCnt : ∀ pos, (C.p pos).maxCount ≤ cntCap

/-- Post-raise hidden-wire cap supplied to `restStmt`. -/
def wiringPostRaiseHidCap (EB0 : ExplicitLaneSymBlockParams) (Wmax Hmax : ℕ) : ℕ :=
  2 * 2 ^ EB0.kD * (Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2) +
    (2 * 2 ^ degExp EB0.s₀ * Wmax + Hmax)

/-- Post-raise `maxCount` cap supplied to `restStmt`. -/
def wiringPostRaiseCntCap (Wmax Cmax : ℕ) : ℕ :=
  max ((Wmax + 1) ^ 2 * (Nat.clog 2 (Wmax + 2) + 2)) Cmax

/-- Initial 15 `(slot, value)` pairs written before `hBuildStaticTables`. -/
def wiringInitScalars (n numGates outWire eBeta eu A L w B0 R u
    tblDc0 circDc0 N : ℕ) : List (ℕ × ℕ) :=
  [(dvN, n), (dvNumGates, numGates), (dvOutWire, outWire), (dvEBeta, eBeta),
    (dvEu, eu), (dvA, A), (dvL, L), (dvW, w), (dvB0, B0), (dvR, R), (dvU, u),
    (dvTblDc0, tblDc0), (dvCircDc0, circDc0), (dvChoicePtr, 300), (dvChoiceEnd, 300 + N)]

/-- Single-block body: `s₀` packing steps followed by `.seq raiseStmt restStmt`. -/
def wiringLoopBodyList (s₀ : ℕ) (packStmt : Fin s₀ → MemStmt)
    (raiseStmt restStmt : MemStmt) : List MemStmt :=
  (List.finRange s₀).map packStmt ++ [.seq raiseStmt restStmt]

/-- Outer `t`-block loop statement. -/
def wiringLoopStmt (s₀ t : ℕ) (packStmt : Fin s₀ → MemStmt)
    (raiseStmt restStmt : MemStmt) : MemStmt :=
  hForRange dvBlk dvStepBnd (eC 0) (eC t)
    (mSeqList (wiringLoopBodyList s₀ packStmt raiseStmt restStmt))

/-- Preamble statement: scalars, static packing tables, `CanonEquiv` tables, and `initStmt`. -/
noncomputable def wiringPreStmt (EB0 : ExplicitLaneSymBlockParams)
    (n numGates outWire eBeta eu A L w B0 R u N : ℕ) (initStmt : MemStmt)
    (tblDc0 circDc0 : ℕ) : MemStmt :=
  let EB := bridge_normalizeExplicitParams EB0
  let lib0 := 300 + N
  let eqPtr := diagStaticEnd EB lib0
  .seq (hTermSetConsts (wiringInitScalars n numGates outWire eBeta eu A L w B0 R u
      tblDc0 circDc0 N))
    (.seq (hBuildStaticTables EB lib0)
      (.seq (hBuildCanonEquivTables EB eqPtr) initStmt))

/-- Full compiled `MemStmt` parameterized by `(tblDc0, circDc0)`. -/
noncomputable def wiringMkMs (EB0 : ExplicitLaneSymBlockParams)
    (n numGates outWire eBeta eu A L w B0 R u u16 kQ t N : ℕ)
    (initStmt : MemStmt) (packStmt : Fin EB0.s₀ → MemStmt) (raiseStmt restStmt : MemStmt)
    (tblDc0 circDc0 : ℕ) : MemStmt :=
  let nLib := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib |>.length
  .seq (wiringPreStmt EB0 n numGates outWire eBeta eu A L w B0 R u N initStmt tblDc0 circDc0)
    (.seq (wiringLoopStmt EB0.s₀ t packStmt raiseStmt restStmt)
      (hTermEmit w R u16 kQ nLib))

/-- `EB0`-only instruction-count upper bound for `bridgeWrappedProg` of `wiringMkMs`. -/
noncomputable def wiringProgBound (EB0 : ExplicitLaneSymBlockParams)
    (initIC packSumIC raiseIC restIC : ℕ) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  (bridgeWrappedProg 0 0 0 .nop).instrCount +
    (compileMemStmt 0 (hTermSetConsts (List.replicate 15 (0, 0)))).instrCount +
    (compileMemStmt 0 (hBuildStaticTables EB 0)).instrCount +
    (compileMemStmt 0 (hBuildCanonEquivTables EB 0)).instrCount +
    initIC +
    (compileMemStmt 0 (hForRange dvBlk dvStepBnd (eC 0) (eC 0) .nop)).instrCount +
    packSumIC + raiseIC + restIC +
    (compileMemStmt 0 (hTermEmit 0 0 0 0 0)).instrCount

/-- `EB0`-only preamble fuel (excluding `initStmt`). -/
noncomputable def wiringStaticCostConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  270 + buildStaticCost EB + buildCanonEquivCost EB

/-- `EB0`-only static-table heap size (`wiringHpLo EB0 N - (300 + N)`). -/
noncomputable def wiringStaticHeapConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  diagStaticSize EB + canonEquivSize EB.kD EB.s₀

/-- `EB0`-only minimum `K_const` discharging all static/header/immediate `< 2 ^ w` checks. -/
noncomputable def wiringStaticConstMin (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let EB := bridge_normalizeExplicitParams EB0
  let nLib := (EB.toLaneSymBlockParams.combLibOf initLib).length
  300 + diagStaticSize EB + diagStaticConstMax EB + canonEquivSize EB.kD EB.s₀ +
    nLib + 1241 + 48 * vSymTM * 9 + 10

/-- `EB0`-only coefficient bounding `termEmitCost` by `K * (np0 + R * A + N + 1) * (w + 1) ^ 2`. -/
noncomputable def wiringTermCostConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  let lib := B.combLibOf initLib
  let nLib := lib.length
  let sumG := (lib.map fun c => c.gates.length).sum
  let mA := wiringMaxArgs EB0
  let hdrK := wiringHdrConst EB0
  let K_ops := (EB0.s₀ + 1) * canonStepO B + 5
  40600 + (210000 + 112320 * vSymTM + 3100 * (2 + nLib + sumG)) + 1000 +
    580 * (hdrK + 4 + K_ops * (4 + 2 * mA)) + 3100 * (2 + K_ops * (1 + mA))

/-- Abstract driver contract plugging `hBuildInit`, `hRunCanonPack`, `hRunCanonRaise`, and
`hRunCanonRest` into `wiring_compMemStmtData_of_drivers`. -/
structure WiringDrivers (EB0 : ExplicitLaneSymBlockParams)
    (K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ)
    (C : ModelTransfer.B2Circuit (M / 2))
    (hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C) where
  initStmt : MemStmt
  packStmt : Fin EB0.s₀ → MemStmt
  raiseStmt : MemStmt
  restStmt : MemStmt
  initCost : ℕ
  packCost : ℕ
  raiseCost : ℕ
  restCost : ℕ
  initHeap : ℕ
  packHeap : ℕ
  raiseHeap : ℕ
  restHeap : ℕ
  initIC : ℕ
  packSumIC : ℕ
  raiseIC : ℕ
  restIC : ℕ
  hInitIC : (compileMemStmt 0 initStmt).instrCount ≤ initIC
  hPackIC : ((List.finRange EB0.s₀).map fun r =>
    (compileMemStmt 0 (packStmt r)).instrCount).sum ≤ packSumIC
  hRaiseIC : (compileMemStmt 0 raiseStmt).instrCount ≤ raiseIC
  hRestIC : (compileMemStmt 0 restStmt).instrCount ≤ restIC
  hProgFit : wiringProgBound EB0 initIC packSumIC raiseIC restIC ≤ K_prog
  hInitSlots : initStmt.AllSlotsLt (2 ^ diagSchedW M)
  hPackSlots : ∀ r, (packStmt r).AllSlotsLt (2 ^ diagSchedW M)
  hRaiseSlots : raiseStmt.AllSlotsLt (2 ^ diagSchedW M)
  hRestSlots : restStmt.AllSlotsLt (2 ^ diagSchedW M)
  hInitMC : initStmt.maxConst < 2 ^ diagSchedW M
  hPackMC : ∀ r, (packStmt r).maxConst < 2 ^ diagSchedW M
  hRaiseMC : raiseStmt.maxConst < 2 ^ diagSchedW M
  hRestMC : restStmt.maxConst < 2 ^ diagSchedW M
  hConstFit : wiringStaticConstMin EB0 ≤ K_const
  hdCost1 : 1 ≤ d_cost
  hCostFit :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let R := 2 ^ (diagSchedEBeta M + p.b₀ * t)
    let A := diagSchedA M
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let stepCost := max packCost (raiseCost + restCost)
    wiringStaticCostConst EB0 + initCost + (120 + t * ((EB0.s₀ + 1) * stepCost + 174)) +
      wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2 ≤
      K_cost * (np0 + R * A + N + 1) * (w + 1) ^ d_cost
  hHeapFit :
    let p := canonBlockParams (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let t := diagSchedT p M
    let w := diagSchedW M
    let R := 2 ^ (diagSchedEBeta M + p.b₀ * t)
    let A := diagSchedA M
    let np0 := wiringNumPos0 (M / 2) C.numGates (p.b₀ * t)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let stepHeap := max packHeap (raiseHeap + restHeap)
    wiringStaticHeapConst EB0 + initHeap + t * (EB0.s₀ + 1) * stepHeap + 200 * np0 ≤
      K_heap * (np0 + R * A + N + 1) * (w + 1) ^ d_cost
  init_ok :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let sc := bridgeSchedScalars_of_bounds hb.hs
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let eu := diagSchedEU p M; let A := diagSchedA M
    let L := diagSchedL p M; let R := 2 ^ (eB + eH); let u := 2 ^ eu
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let lib := B.combLibOf initLib
    ∀ (DcFin : Fin (R * A) → ℕ) (circDc0 : ℕ),
      let Dc : ℕ → ℕ := fun a => if h : a < R * A then DcFin ⟨a, h⟩ else 0
      (∀ a, DcFin a < 2 ^ w) →
      circDc0 + (3 + 6 * C.numGates) ≤ R * A →
      (∀ m (hm : m < 3 + 6 * C.numGates),
        Dc (circDc0 + m) = (dcCircuitWords C)[m]'(by rw [dcCircuitWords_length]; exact hm)) →
      300 ≤ hpLo → hpLo + initHeap < 2 ^ (w - 1) →
      ∀ (wm om : ℕ → ℕ) (rem : ℕ),
        (∀ a, wm a < 2 ^ w) →
        WiringInitScalarsOK (M / 2) C.numGates C.out.val eB eu A L w (2 ^ eB) R u
          circDc0 hpLo wm →
        initCost ≤ rem →
        ∃ wm' rem',
          evalMemStmt w R A u Dc initStmt wm om rem = some (wm', om, rem') ∧
          rem - initCost ≤ rem' ∧
          hpLo ≤ wm' dvHeap ∧ wm' dvHeap ≤ hpLo + initHeap ∧
          SymGraphMem wm'
            (pairedInitCanonCfgWith eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C)
            (pairedInitWidthsWith eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C)
            (pairedInitCanonSymFactorsWith M w eB eH eu A L hb.hs.hL_pos sc.hRu hb.hs.hfit
              C DcFin lib (wiring_combLib_pref EB) (B.combLibOf_libTrieOK initLib_trieOK))
            hpLo ∧
          (∀ a, (a ∈ wiringInitKeepSlots ∨ (300 ≤ a ∧ a < hpLo)) → wm' a = wm a)
  pack_ok :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let sOps := wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w)
    let mA := wiringMaxArgs EB0
    let Hmax := wiringMaxHidCap EB0 t eB
    let Cmax := wiringMaxCountCap EB0 t (diagSchedB0 M)
    let lib := B.combLibOf initLib
    ∀ (r : Fin EB0.s₀) (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
      (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp r.val)
      (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
      (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib),
      let P := canonPackSetup cf.G hd hL cf.eX
      let a := canonPieceDem P (packDummy b)
      let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
      let τp := canonPackStep (degExp r.val) L'' EB.hC₀
        (fun a' => (EB0.Esix.R a').toOuterWireRealization)
      ∀ (ι : τp.Idx cf ⟨hd, hL⟩ b) (wm om : ℕ → ℕ) (hp0 ptr rem : ℕ),
        (∀ z, wm z < 2 ^ w) → WiringPersistentOK EB0 N tblDc0 w x wm →
        SymGraphMem wm cf b Ccur hpLo →
        WiringGraphBounds cf b Ccur np0 eH Wmax sOps mA Hmax Cmax →
        wm dvHeap = hp0 → hpLo ≤ hp0 → hp0 + packHeap < 2 ^ (w - 1) →
        wm dvChoicePtr = 300 + ptr → ptr ≤ N →
        (∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix (packPieceEquiv P cf.eX) a
          wm (300 + ptr) (300 + N) (w - 2) (w - 2) γ) →
        (∀ γ : Fin numΓ,
          let q := decodeSubstChoice wm (300 + ptr) (w - 2) (w - 2)
            (Fintype.card six_site_net.E) γ.val
          (ι (packPieceEquiv P cf.eX γ)).1 = (q.1, fun e => q.2 (eIdx six_site_net e))) →
        packCost ≤ rem →
        ∃ wm' rem',
          evalMemStmt w R A u Dc (packStmt r) wm om rem = some (wm', om, rem') ∧
          rem - packCost ≤ rem' ∧
          hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + packHeap ∧
          wm' dvChoicePtr = 300 + ptr +
            numΓ * ((w - 2) + Fintype.card six_site_net.E * (w - 2)) ∧
          SymGraphMem wm' (τp.next cf ⟨hd, hL⟩ b ι) (τp.b' cf ⟨hd, hL⟩ b ι)
            (canonPackCompileAux cf (degExp r.val) L'' hd hL b EB0.Esix.R _ rfl ι
              lib 2 (initLib.length + basicLibLen)
              (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_six initLib B.lib₆ B.libD hi) Ccur) hpLo ∧
          (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z)
  pack_rej :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let sOps := wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w)
    let mA := wiringMaxArgs EB0
    let Hmax := wiringMaxHidCap EB0 t eB
    let Cmax := wiringMaxCountCap EB0 t (diagSchedB0 M)
    ∀ (r : Fin EB0.s₀) (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
      (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp r.val)
      (hL : cf.G.L = lanePackBits (degExp r.val) + L'')
      (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib)),
      let P := canonPackSetup cf.G hd hL cf.eX
      let a := canonPieceDem P (packDummy b)
      let numΓ := cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)
      ∀ (m : SeqMachine) (rk hp0 ptr rem : ℕ),
        m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
        (∀ z, m.workMem z < 2 ^ w) → WiringPersistentOK EB0 N tblDc0 w x m.workMem →
        SymGraphMem m.workMem cf b Ccur hpLo →
        WiringGraphBounds cf b Ccur np0 eH Wmax sOps mA Hmax Cmax →
        m.workMem dvHeap = hp0 → hpLo ≤ hp0 → hp0 + packHeap < 2 ^ (w - 1) →
        m.workMem dvChoicePtr = 300 + ptr → ptr ≤ N →
        ¬ (∀ γ : Fin numΓ, substIterGood sixSiteRatSpec EB0.Esix (packPieceEquiv P cf.eX) a
          m.workMem (300 + ptr) (300 + N) (w - 2) (w - 2) γ) →
        packCost ≤ rem →
        m.pc + 5 * (compileMemStmt w (packStmt r)).instrCount < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (packStmt r)) m rk rem = none
  raise_ok :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let sOps := wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w)
    let mA := wiringMaxArgs EB0
    let Hmax := wiringMaxHidCap EB0 t eB
    let Cmax := wiringMaxCountCap EB0 t (diagSchedB0 M)
    ∀ (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
      (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
      (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) (B.combLibOf initLib))
      (wm om : ℕ → ℕ) (hp0 rem : ℕ),
      (∀ z, wm z < 2 ^ w) → WiringPersistentOK EB0 N tblDc0 w x wm →
      SymGraphMem wm cf b Ccur hpLo →
      WiringGraphBounds cf b Ccur np0 eH Wmax sOps mA Hmax Cmax →
      wm dvHeap = hp0 → hpLo ≤ hp0 → hp0 + raiseHeap < 2 ^ (w - 1) →
      raiseCost ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc raiseStmt wm om rem = some (wm', om, rem') ∧
        rem - raiseCost ≤ rem' ∧
        hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + raiseHeap ∧
        wm' dvChoicePtr = wm dvChoicePtr ∧
        SymGraphMem wm'
          (canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL)
          (canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b)
          (canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
            (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
            (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur) hpLo ∧
        (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z)
  rest_ok :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let sOps := wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w)
    let mA := wiringMaxArgs EB0
    let HmaxR := wiringPostRaiseHidCap EB0 Wmax (wiringMaxHidCap EB0 t eB)
    let CmaxR := wiringPostRaiseCntCap Wmax (wiringMaxCountCap EB0 t (diagSchedB0 M))
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let lib := B.combLibOf initLib
    ∀ (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
      (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
      (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib),
      let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL
      let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b
      let CR := canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
        lib 2 (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur
      let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
      let a : Rd.TieGrp → Nw.I → ℕ :=
        fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
      let numΓ := cfR.nX * 2 ^ Rd.L' * 2
      let τr := canonRestStep EB0.kD L'' hn EB0.Dg EB.hH' EB.hC₀'
        (fun a' => (EB0.ED.R a').toOuterWireRealization)
      ∀ (ι : (γ : Rd.TieGrp) → {q // q ∈ (EB0.ED.R (a γ)).admitted})
        (wm om : ℕ → ℕ) (hp0 ptr rem : ℕ),
        (∀ z, wm z < 2 ^ w) → WiringPersistentOK EB0 N tblDc0 w x wm →
        SymGraphMem wm cfR bR CR hpLo →
        WiringGraphBounds cfR bR CR np0 eH Wmax (4 * 2 ^ EB0.kD * np0 + sOps) mA HmaxR CmaxR →
        wm dvHeap = hp0 → hpLo ≤ hp0 → hp0 + restHeap < 2 ^ (w - 1) →
        wm dvChoicePtr = 300 + ptr → ptr ≤ N →
        (∀ γ : Fin numΓ, substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX) a
          wm (300 + ptr) (300 + N) (w - 2) (w - 2) γ) →
        (∀ γ : Fin numΓ,
          let q := decodeSubstChoice wm (300 + ptr) (w - 2) (w - 2) (Fintype.card Nw.E) γ.val
          (ι (restTieGrpEquiv' Rd cfR.eX γ)).1 = (q.1, fun e => q.2 (eIdx Nw e))) →
        restCost ≤ rem →
        ∃ wm' rem',
          evalMemStmt w R A u Dc restStmt wm om rem = some (wm', om, rem') ∧
          rem - restCost ≤ rem' ∧
          hp0 ≤ wm' dvHeap ∧ wm' dvHeap ≤ hp0 + restHeap ∧
          wm' dvChoicePtr = 300 + ptr + numΓ * ((w - 2) + Fintype.card Nw.E * (w - 2)) ∧
          SymGraphMem wm' (τr.next cfR ⟨rfl, rfl⟩ bR ι) (τr.b' cfR ⟨rfl, rfl⟩ bR ι)
            (canonRestCompilePtw cfR EB0.kD L'' hn EB0.Dg rfl rfl bR EB.hH' EB.hC₀'
              EB0.ED.R (fun a' v₀ ι₀ => (EB0.ED.R a').Kprog_trie ι₀ v₀)
              (fun a' => (EB0.ED.R a').toOuterWireRealization)
              (transportSymRz_toOuter rfl EB0.Dg (two_pow_pos_nat EB0.kD) Rd.d_pos EB0.ED.R)
              ι lib 2 initLib.length (initLib.length + basicLibLen + B.lib₆.length)
              (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK)
              (fun _ hi => combLib_get_basic initLib B.lib₆ B.libD hi)
              (fun _ hi => combLib_get_deg4 initLib B.lib₆ B.libD hi) CR) hpLo ∧
          (∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < hpLo)) → wm' z = wm z)
  rest_rej :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    let p := canonBlockParams B
    let w := diagSchedW M; let eB := diagSchedEBeta M; let t := diagSchedT p M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let hpLo := wiringHpLo EB0 N
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let sOps := wiringSumOpsCap EB0 t np0 (wiringInitSumOpsCap (M / 2) C.numGates eB eH A w)
    let mA := wiringMaxArgs EB0
    let HmaxR := wiringPostRaiseHidCap EB0 Wmax (wiringMaxHidCap EB0 t eB)
    let CmaxR := wiringPostRaiseCntCap Wmax (wiringMaxCountCap EB0 t (diagSchedB0 M))
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Nw := deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)
    let S_rn := deg4RatSpec EB0.Dg (two_pow_pos_nat EB0.kD) EB0.H_nat
    let lib := B.combLibOf initLib
    ∀ (L'' : ℕ) (Dc : ℕ → ℕ) (tblDc0 : ℕ) (x : Fin N → Bool)
      (cf : CanonCfg) (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
      (b : cf.G.Arc → ℕ) {F : LaneFactors cf.G b}
      (Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib),
      let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL
      let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b
      let CR := canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
        lib 2 (wiring_combLib_eq2 EB) (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur
      let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
      let a : Rd.TieGrp → Nw.I → ℕ :=
        fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
      let numΓ := cfR.nX * 2 ^ Rd.L' * 2
      ∀ (m : SeqMachine) (rk hp0 ptr rem : ℕ),
        m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
        (∀ z, m.workMem z < 2 ^ w) → WiringPersistentOK EB0 N tblDc0 w x m.workMem →
        SymGraphMem m.workMem cfR bR CR hpLo →
        WiringGraphBounds cfR bR CR np0 eH Wmax (4 * 2 ^ EB0.kD * np0 + sOps) mA HmaxR CmaxR →
        m.workMem dvHeap = hp0 → hpLo ≤ hp0 → hp0 + restHeap < 2 ^ (w - 1) →
        m.workMem dvChoicePtr = 300 + ptr → ptr ≤ N →
        ¬ (∀ γ : Fin numΓ, substIterGood S_rn EB0.ED (restTieGrpEquiv' Rd cfR.eX) a
          m.workMem (300 + ptr) (300 + N) (w - 2) (w - 2) γ) →
        restCost ≤ rem →
        m.pc + 5 * (compileMemStmt w restStmt).instrCount < 2 ^ w →
        evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w restStmt) m rk rem = none

end WiringStateAndDrivers

section WiringLoopProof

/-! ### 3. Instruction counts, static bounds, preamble, and loop execution -/

private lemma wl_hForRange_instrCount_add (iv bv t : ℕ) (body : MemStmt) :
    (compileMemStmt 0 (hForRange iv bv (eC 0) (eC t) body)).instrCount =
      (compileMemStmt 0 (hForRange iv bv (eC 0) (eC 0) .nop)).instrCount +
        (compileMemStmt 0 body).instrCount := by
  dsimp only [hForRange, mSeqList, compileMemStmt, rSeqList, RStmt.instrCount]
  have h1 : (compileMemStmt 0 (hAssign bv (eC t))).instrCount =
      (compileMemStmt 0 (hAssign bv (eC 0))).instrCount := rfl
  rw [h1]; omega

private lemma wl_initScalars_length (n nG ow eB eu A L w B0 R u t0 c0 N : ℕ) :
    (wiringInitScalars n nG ow eB eu A L w B0 R u t0 c0 N).length = 15 := rfl

private lemma wl_initScalars_fst (n nG ow eB eu A L w B0 R u t0 c0 N : ℕ) :
    (wiringInitScalars n nG ow eB eu A L w B0 R u t0 c0 N).map Prod.fst =
      [dvN, dvNumGates, dvOutWire, dvEBeta, dvEu, dvA, dvL, dvW, dvB0, dvR, dvU,
        dvTblDc0, dvCircDc0, dvChoicePtr, dvChoiceEnd] := rfl

private lemma wl_initScalars_nodup (n nG ow eB eu A L w B0 R u t0 c0 N : ℕ) :
    ((wiringInitScalars n nG ow eB eu A L w B0 R u t0 c0 N).map Prod.fst).Nodup := by
  rw [wl_initScalars_fst]; decide

private lemma wl_loopBodyList_length (s₀ : ℕ) (packStmt : Fin s₀ → MemStmt)
    (raiseStmt restStmt : MemStmt) :
    (wiringLoopBodyList s₀ packStmt raiseStmt restStmt).length = s₀ + 1 := by
  simp [wiringLoopBodyList]

private lemma wl_loopBodyList_get_lt (s₀ : ℕ) (packStmt : Fin s₀ → MemStmt)
    (raiseStmt restStmt : MemStmt) {r : ℕ} (hr : r < s₀) :
    (wiringLoopBodyList s₀ packStmt raiseStmt restStmt)[r]'(by
      rw [wl_loopBodyList_length]; omega) = packStmt ⟨r, hr⟩ := by
  refine (List.getElem_append_left (by simp [hr])).trans ?_
  rw [List.getElem_map, List.getElem_finRange]
  rfl

private lemma wl_loopBodyList_get_last (s₀ : ℕ) (packStmt : Fin s₀ → MemStmt)
    (raiseStmt restStmt : MemStmt) :
    (wiringLoopBodyList s₀ packStmt raiseStmt restStmt)[s₀]'(by
      rw [wl_loopBodyList_length]; omega) = .seq raiseStmt restStmt :=
  (List.getElem_append_right (by simp)).trans (by simp)

private lemma wl_mkMs_instrCount (EB0 : ExplicitLaneSymBlockParams)
    (n nG ow eB eu A L w B0 R u u16 kQ t N : ℕ)
    (initStmt : MemStmt) (packStmt : Fin EB0.s₀ → MemStmt) (raiseStmt restStmt : MemStmt)
    (t0 c0 : ℕ) :
    let EB := bridge_normalizeExplicitParams EB0
    (compileMemStmt 0 (wiringMkMs EB0 n nG ow eB eu A L w B0 R u u16 kQ t N
        initStmt packStmt raiseStmt restStmt t0 c0)).instrCount =
      (compileMemStmt 0 (hTermSetConsts (List.replicate 15 (0, 0)))).instrCount +
      (compileMemStmt 0 (hBuildStaticTables EB 0)).instrCount +
      (compileMemStmt 0 (hBuildCanonEquivTables EB 0)).instrCount +
      (compileMemStmt 0 initStmt).instrCount +
      (compileMemStmt 0 (hForRange dvBlk dvStepBnd (eC 0) (eC 0) .nop)).instrCount +
      ((List.finRange EB0.s₀).map fun r => (compileMemStmt 0 (packStmt r)).instrCount).sum +
      (compileMemStmt 0 raiseStmt).instrCount +
      (compileMemStmt 0 restStmt).instrCount +
      (compileMemStmt 0 (hTermEmit 0 0 0 0 0)).instrCount := by
  intro EB
  dsimp only [wiringMkMs, wiringPreStmt, wiringLoopStmt, compileMemStmt, RStmt.instrCount]
  have hsc := wiring_hTermSetConsts_instrCount 0
    (wiringInitScalars n nG ow eB eu A L w B0 R u t0 c0 N) (List.replicate 15 (0, 0))
    (by rw [wl_initScalars_length, List.length_replicate])
  have hst := wiring_hBuildStaticTables_instrCount 0 EB (300 + N)
  have heq := wiring_hBuildCanonEquivTables_instrCount 0 EB (diagStaticEnd EB (300 + N))
  have hlp := wl_hForRange_instrCount_add dvBlk dvStepBnd t
    (mSeqList (wiringLoopBodyList EB0.s₀ packStmt raiseStmt restStmt))
  have hbd : (compileMemStmt 0
        (mSeqList (wiringLoopBodyList EB0.s₀ packStmt raiseStmt restStmt))).instrCount =
      ((List.finRange EB0.s₀).map fun r => (compileMemStmt 0 (packStmt r)).instrCount).sum +
        ((compileMemStmt 0 raiseStmt).instrCount + (compileMemStmt 0 restStmt).instrCount) := by
    rw [wiring_mSeqList_instrCount]
    simp only [wiringLoopBodyList, List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def,
      wiring_compileMemStmt_seq_instrCount]
  have hte := wiring_hTermEmit_instrCount 0 w R u16 kQ
    (EB.toLaneSymBlockParams.combLibOf initLib).length
  rw [hsc, hst, heq, hlp, hbd, hte]
  omega

private lemma wl_progLen_le (EB0 : ExplicitLaneSymBlockParams)
    (n nG ow eB eu A L w B0 R u u16 kQ t N : ℕ)
    (initStmt : MemStmt) (packStmt : Fin EB0.s₀ → MemStmt) (raiseStmt restStmt : MemStmt)
    {initIC packSumIC raiseIC restIC : ℕ}
    (h1 : (compileMemStmt 0 initStmt).instrCount ≤ initIC)
    (h2 : ((List.finRange EB0.s₀).map fun r =>
      (compileMemStmt 0 (packStmt r)).instrCount).sum ≤ packSumIC)
    (h3 : (compileMemStmt 0 raiseStmt).instrCount ≤ raiseIC)
    (h4 : (compileMemStmt 0 restStmt).instrCount ≤ restIC) :
    wiringProgLen (wiringMkMs EB0 n nG ow eB eu A L w B0 R u u16 kQ t N
      initStmt packStmt raiseStmt restStmt) ≤
      wiringProgBound EB0 initIC packSumIC raiseIC restIC := by
  dsimp only [wiringProgLen, wiringProgBound]
  rw [wiring_bridgeWrappedProg_instrCount 0 0 0, wl_mkMs_instrCount]
  omega

private lemma wl_loopBodyList_allSlotsLt {s₀ B : ℕ} {packStmt : Fin s₀ → MemStmt}
    {raiseStmt restStmt : MemStmt}
    (hp : ∀ r, (packStmt r).AllSlotsLt B) (hr : raiseStmt.AllSlotsLt B)
    (hs : restStmt.AllSlotsLt B) :
    ∀ s ∈ wiringLoopBodyList s₀ packStmt raiseStmt restStmt, s.AllSlotsLt B := by
  intro s hm
  simp only [wiringLoopBodyList, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with ⟨r, _, rfl⟩ | rfl
  · exact hp r
  · exact ⟨hr, hs⟩

private lemma wl_mkMs_allSlotsLt (EB0 : ExplicitLaneSymBlockParams)
    (n nG ow eB eu A L w B0 R u u16 kQ t N t0 c0 : ℕ)
    (initStmt : MemStmt) (packStmt : Fin EB0.s₀ → MemStmt) (raiseStmt restStmt : MemStmt)
    (hw12 : 12 ≤ w)
    (hi : initStmt.AllSlotsLt (2 ^ w)) (hp : ∀ r, (packStmt r).AllSlotsLt (2 ^ w))
    (hr : raiseStmt.AllSlotsLt (2 ^ w)) (hs : restStmt.AllSlotsLt (2 ^ w)) :
    (wiringMkMs EB0 n nG ow eB eu A L w B0 R u u16 kQ t N
      initStmt packStmt raiseStmt restStmt t0 c0).AllSlotsLt (2 ^ w) := by
  have h4096 : 4096 ≤ 2 ^ w := by
    calc 4096 = 2 ^ 12 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw12
  refine ⟨⟨?_, ?_, ?_, hi⟩, ?_, hTermEmit_allSlotsLt w w R u16 kQ _ (by omega)⟩
  · refine wiring_hTermSetConsts_allSlotsLt _ fun p hpm => ?_
    have hmem : p.1 ∈ [dvN, dvNumGates, dvOutWire, dvEBeta, dvEu, dvA, dvL, dvW, dvB0, dvR, dvU,
        dvTblDc0, dvCircDc0, dvChoicePtr, dvChoiceEnd] := by
      rw [← wl_initScalars_fst n nG ow eB eu A L w B0 R u t0 c0 N]
      exact List.mem_map_of_mem hpm
    have hlt : ∀ z ∈ [dvN, dvNumGates, dvOutWire, dvEBeta, dvEu, dvA, dvL, dvW, dvB0, dvR, dvU,
        dvTblDc0, dvCircDc0, dvChoicePtr, dvChoiceEnd], z < 300 := by decide
    exact lt_of_lt_of_le (hlt p.1 hmem) (by omega)
  · exact hBuildStaticTables_allSlotsLt _ _ w (by omega) (by omega)
  · exact hBuildCanonEquivTables_allSlotsLt w (by omega) (by omega) _ _
  · exact hForRange_allSlotsLt w dvBlk dvStepBnd (eC 0) (eC t) _ (by omega)
      ⟨by decide, by dsimp [dvBlk]; omega⟩ (by dsimp [dvStepBnd]; omega)
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial trivial
      (hAllSlotsLt_mSeqList _ (wl_loopBodyList_allSlotsLt hp hr hs))

private lemma wl_mkMs_maxConst_lt (EB0 : ExplicitLaneSymBlockParams)
    (n nG ow eB eu A L w B0 R u u16 kQ t N t0 c0 : ℕ)
    (initStmt : MemStmt) (packStmt : Fin EB0.s₀ → MemStmt) (raiseStmt restStmt : MemStmt)
    (hw12 : 12 ≤ w)
    (hvals : n < 2 ^ w ∧ nG < 2 ^ w ∧ ow < 2 ^ w ∧ eB < 2 ^ w ∧ eu < 2 ^ w ∧ A < 2 ^ w ∧
      L < 2 ^ w ∧ w < 2 ^ w ∧ B0 < 2 ^ w ∧ R < 2 ^ w ∧ u < 2 ^ w ∧ u16 < 2 ^ w ∧
      t < 2 ^ w ∧ t0 < 2 ^ w ∧ c0 < 2 ^ w ∧ 300 + N < 2 ^ w)
    (hst : diagStaticEnd (bridge_normalizeExplicitParams EB0) (300 + N) +
      diagStaticConstMax (bridge_normalizeExplicitParams EB0) < 2 ^ w)
    (heq : max 1240 (wiringHpLo EB0 N) < 2 ^ w)
    (hv : vSymTM < 2 ^ w)
    (hhdr : 3 * Nat.clog 2 (kQ + 2) + (symTableBits kQ).length < 2 ^ w)
    (hlib : ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib).length <
      2 ^ w)
    (hi : initStmt.maxConst < 2 ^ w) (hp : ∀ r, (packStmt r).maxConst < 2 ^ w)
    (hr : raiseStmt.maxConst < 2 ^ w) (hs : restStmt.maxConst < 2 ^ w) :
    (wiringMkMs EB0 n nG ow eB eu A L w B0 R u u16 kQ t N
      initStmt packStmt raiseStmt restStmt t0 c0).maxConst < 2 ^ w := by
  have h4096 : 4096 ≤ 2 ^ w := by
    calc 4096 = 2 ^ 12 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw12
  rcases hvals with ⟨hn, hnG, how, heB, heu, hA, hL, hww, hB0, hR, hu, hu16, ht, ht0, hc0, h3N⟩
  refine max_lt (max_lt ?_ (max_lt ?_ (max_lt ?_ hi))) (max_lt ?_ ?_)
  · refine wiring_hTermSetConsts_maxConst_lt (by omega) _ fun p hpm => ?_
    simp only [wiringInitScalars, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> dsimp only <;> omega
  · exact hBuildStaticTables_maxConst _ _ _ (by omega) hst
  · exact hBuildCanonEquivTables_maxConst _ _ heq
  · dsimp only [wiringLoopStmt]
    rw [hForRange_maxConst]
    refine max_lt (by simp [HExpr.maxConst])
      (max_lt (by simpa [HExpr.maxConst] using ht) (max_lt (by omega) ?_))
    refine mSeqList_maxConst_lt _ (by omega) fun s hm => ?_
    simp only [wiringLoopBodyList, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨r, _, rfl⟩ | rfl
    · exact hp r
    · exact max_lt hr hs
  · exact hTermEmit_maxConst (by omega) hww hR hu16 hv hhdr hlib

private lemma wl_static_lt_w {n nG eH np0 RA N Wmax Hmax w l d_cost K_const
    stSz stCM eqSz nLib vK : ℕ}
    (hw12 : 12 ≤ w) (hl_w : l < w) (hd1 : 1 ≤ d_cost)
    (hnp0 : np0 = (n + 3 * nG + 2) * 2 * 2 ^ eH)
    (hK : 300 + stSz + stCM + eqSz + nLib + 1241 + 48 * vK * 9 + 10 ≤ K_const)
    (hcap : K_const * (np0 + RA + N + Wmax + Hmax + 1) ^ 4 * (w + 1) ^ d_cost < 2 ^ (w - 2)) :
    n + nG + 1 < 2 ^ w ∧
    300 + N + stSz + stCM < 2 ^ w ∧
    max 1240 (300 + N + stSz + eqSz) < 2 ^ w ∧
    3 * l + 48 * vK * (8 + l) < 2 ^ w ∧
    nLib < 2 ^ w := by
  let S := np0 + RA + N + Wmax + Hmax + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hS4 : S ≤ S ^ 4 := Nat.le_self_pow (by decide) S
  have hW1 : w + 1 ≤ (w + 1) ^ d_cost := by
    calc w + 1 = (w + 1) ^ 1 := (pow_one _).symm
      _ ≤ (w + 1) ^ d_cost := Nat.pow_le_pow_right (Nat.succ_pos w) hd1
  have hw2_w : 2 ^ (w - 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hKSW : K_const * S * (w + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left K_const hS4) hW1)
      (lt_of_lt_of_le hcap hw2_w)
  have hKS : K_const * S < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)) hKSW
  have hKW : K_const * (w + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hS1)) hKSW
  have hK_S : K_const ≤ K_const * S := Nat.le_mul_of_pos_right _ hS1
  have hS_KS : S ≤ K_const * S := Nat.le_mul_of_pos_left _ (by omega)
  have hadd : ∀ c, c + 1 ≤ K_const → c + N < 2 ^ w := fun c hc => by
    have h1 : c + N ≤ (c + 1) * S := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hS1) (by dsimp only [S]; omega)
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right S hc)) hKS
  have hn_np : n + nG + 1 ≤ np0 := by
    rw [hnp0]
    exact (show n + nG + 1 ≤ (n + 3 * nG + 2) * 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos eH))
  refine ⟨lt_of_le_of_lt (hn_np.trans (by dsimp only [S]; omega)) (lt_of_le_of_lt hS_KS hKS),
    ?_, max_lt (by omega) ?_, ?_, by omega⟩
  · have := hadd (300 + stSz + stCM) (by omega); omega
  · have := hadd (300 + stSz + eqSz) (by omega); omega
  · have h8 : 8 + l ≤ 9 * (w + 1) := by omega
    have h1 : 3 * l + 48 * vK * (8 + l) ≤ (48 * vK * 9 + 3) * (w + 1) := by
      have ha : 48 * vK * (8 + l) ≤ 48 * vK * (9 * (w + 1)) := Nat.mul_le_mul_left _ h8
      have hb : 48 * vK * (9 * (w + 1)) = 48 * vK * 9 * (w + 1) := by ring
      rw [Nat.add_mul]; omega
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ (by omega))) hKW

private lemma wl_pre_run (EB0 : ExplicitLaneSymBlockParams)
    {w R A u n nG ow eB eu L B0 N tblDc0 circDc0 initCost initHeap : ℕ}
    {Dc : ℕ → ℕ} {x : Fin N → Bool} {initStmt : MemStmt}
    {cf0 : CanonCfg} {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
    {lib : List TermCircuit}
    {Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib}
    (hw12 : 12 ≤ w)
    (hvals : ∀ p ∈ wiringInitScalars n nG ow eB eu A L w B0 R u tblDc0 circDc0 N, p.2 < 2 ^ w)
    (hst : diagStaticEnd (bridge_normalizeExplicitParams EB0) (300 + N) +
      diagStaticConstMax (bridge_normalizeExplicitParams EB0) < 2 ^ w)
    (heq : max 1240 (wiringHpLo EB0 N) < 2 ^ w)
    (hInit : ∀ (wm om : ℕ → ℕ) (rem : ℕ),
      (∀ a, wm a < 2 ^ w) →
      WiringInitScalarsOK n nG ow eB eu A L w B0 R u circDc0 (wiringHpLo EB0 N) wm →
      initCost ≤ rem →
      ∃ wm' rem',
        evalMemStmt w R A u Dc initStmt wm om rem = some (wm', om, rem') ∧
        rem - initCost ≤ rem' ∧
        wiringHpLo EB0 N ≤ wm' dvHeap ∧ wm' dvHeap ≤ wiringHpLo EB0 N + initHeap ∧
        SymGraphMem wm' cf0 b0 Cinit (wiringHpLo EB0 N) ∧
        (∀ a, (a ∈ wiringInitKeepSlots ∨ (300 ≤ a ∧ a < wiringHpLo EB0 N)) → wm' a = wm a))
    (wm0 om : ℕ → ℕ) (rem : ℕ)
    (hwm0 : ∀ a, wm0 a < 2 ^ w) (ht0 : WiringTapeMem 300 x wm0)
    (hrem : wiringStaticCostConst EB0 + initCost ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc
        (wiringPreStmt EB0 n nG ow eB eu A L w B0 R u N initStmt tblDc0 circDc0)
        wm0 om rem = some (wm', om, rem') ∧
      rem - (wiringStaticCostConst EB0 + initCost) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      WiringPersistentOK EB0 N tblDc0 w x wm' ∧
      wm' dvChoicePtr = 300 ∧
      wiringHpLo EB0 N ≤ wm' dvHeap ∧ wm' dvHeap ≤ wiringHpLo EB0 N + initHeap ∧
      SymGraphMem wm' cf0 b0 Cinit (wiringHpLo EB0 N) := by
  let EB := bridge_normalizeExplicitParams EB0
  let lib0 := 300 + N
  let eqPtr := diagStaticEnd EB lib0
  have hw1 : 1 ≤ w := by omega
  have hw9 : 9 ≤ w := by omega
  have hcost_eq : wiringStaticCostConst EB0 = 270 + buildStaticCost EB + buildCanonEquivCost EB :=
    rfl
  obtain ⟨wm1, hev1, hwm1, hset1, hfr1⟩ :=
    wiring_evalMemStmt_hTermSetConsts (R := R) (A := A) (u := u) (Dc := Dc) hw1
      (wiringInitScalars n nG ow eB eu A L w B0 R u tblDc0 circDc0 N) wm0 om rem
      (wl_initScalars_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _) hvals hwm0
      (by rw [wl_initScalars_length]; omega)
  rw [wl_initScalars_length] at hev1
  have ht1 : WiringTapeMem 300 x wm1 := wiringTapeMem_frame ht0 fun a ha _ => by
    refine hfr1 a ?_
    rw [wl_initScalars_fst]
    intro hm
    have hlt : ∀ z ∈ [dvN, dvNumGates, dvOutWire, dvEBeta, dvEu, dvA, dvL, dvW, dvB0, dvR, dvU,
        dvTblDc0, dvCircDc0, dvChoicePtr, dvChoiceEnd], z < 300 := by decide
    have := hlt a hm; omega
  obtain ⟨wm2, rem2, hev2, hr2, hhp2, hlo2, hs6, hsD, hsi, hdi, hd4, hSt2, hfr2⟩ :=
    evalMemStmt_hBuildStaticTables (R := R) (A := A) (u := u) (Dc := Dc) hw9 EB lib0
      (by dsimp [lib0]; omega) hst wm1 om (rem - 18 * 15) hwm1 (by omega)
  have hwm2 := (evalMemStmt_props w R A u Dc hw1 _ _ _ _ _ _ _ hev2 hwm1).2
  have hlib_eq : lib0 ≤ eqPtr := Nat.le_add_right _ _
  obtain ⟨wm3, rem3, hev3, hr3, heq3, hhp3, hEq3, hfr3⟩ :=
    evalMemStmt_hBuildCanonEquivTables (R := R) (A := A) (u := u) (Dc := Dc) hw9 EB eqPtr
      (by dsimp [lib0] at hlib_eq; omega) heq wm2 om rem2 hwm2 hhp2 (by omega)
  have hwm3 := (evalMemStmt_props w R A u Dc hw1 _ _ _ _ _ _ _ hev3 hwm2).2
  have hkeep31 : ∀ a, 32 ≤ a → a < 300 →
      a ∉ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr] →
      a ∉ [dvEqTblPtr, dvHeap] → wm3 a = wm1 a := fun a h32 h300 hn2 hn3 =>
    (hfr3 a h32 hn3 (Or.inl (by dsimp [lib0] at hlib_eq; omega))).trans
      (hfr2 a h32 hn2 (Or.inl (by dsimp [lib0]; omega)))
  have hkeep32 : ∀ a, 32 ≤ a → a < 300 → a ∉ [dvEqTblPtr, dvHeap] → wm3 a = wm2 a :=
    fun a h32 h300 hn3 => hfr3 a h32 hn3 (Or.inl (by dsimp [lib0] at hlib_eq; omega))
  have hsc1 : ∀ (d v : ℕ), (d, v) ∈ wiringInitScalars n nG ow eB eu A L w B0 R u tblDc0 circDc0 N →
      32 ≤ d → d < 300 →
      d ∉ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr] →
      d ∉ [dvEqTblPtr, dvHeap] → wm3 d = v := fun d v hm h1 h2 h3 h4 =>
    (hkeep31 d h1 h2 h3 h4).trans (hset1 (d, v) hm)
  have hIS : WiringInitScalarsOK n nG ow eB eu A L w B0 R u circDc0 (wiringHpLo EB0 N) wm3 :=
    ⟨hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hhp3⟩
  have hnot2 : ∀ a, 300 ≤ a →
      a ∉ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr] := by
    intro a ha hm
    have : ∀ z ∈ [dvHeap, dvLibOff, dvSixTbl, dvDTbl, dvSixIdxPtr, dvDIdxPtr, dvDeg4Ptr],
      z < 300 := by decide
    have := this a hm; omega
  have hnot3 : ∀ a, 300 ≤ a → a ∉ [dvEqTblPtr, dvHeap] := by
    intro a ha hm
    have : ∀ z ∈ [dvEqTblPtr, dvHeap], z < 300 := by decide
    have := this a hm; omega
  have hP3 : WiringPersistentOK EB0 N tblDc0 w x wm3 :=
    ⟨wiringTapeMem_frame ht1 fun a h1 h2 =>
        (hfr3 a (by omega) (hnot3 a h1) (Or.inl (lt_of_lt_of_le h2 hlib_eq))).trans
          (hfr2 a (by omega) (hnot2 a h1) (Or.inl h2)),
     staticPackMemOK_frame EB lib0 (by dsimp [lib0]; omega) hSt2 fun a h1 h2 =>
        hfr3 a (by dsimp [lib0] at h1; omega) (hnot3 a (by dsimp [lib0] at h1; omega)) (Or.inl h2),
     hEq3,
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide),
     hIS.hW,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hlo2,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hs6,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hsD,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hsi,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hdi,
     (hkeep32 _ (by decide) (by decide) (by decide)).trans hd4,
     heq3,
     hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide)⟩
  have hcp3 : wm3 dvChoicePtr = 300 :=
    hsc1 _ _ (by simp [wiringInitScalars]) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨wm4, rem4, hev4, hr4, hhp4_lo, hhp4_hi, hS4, hfr4⟩ :=
    hInit wm3 om rem3 hwm3 hIS (by omega)
  have hwm4 := (evalMemStmt_props w R A u Dc hw1 _ _ _ _ _ _ _ hev4 hwm3).2
  have hP4 : WiringPersistentOK EB0 N tblDc0 w x wm4 :=
    wiringPersistentOK_frame hP3
      (fun a ha => hfr4 a (Or.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wiringInitKeepSlots])))
      (fun a h1 h2 => hfr4 a (Or.inr ⟨h1, h2⟩))
  have hev34 := hMemStmt_seq_eq hw1 hwm2 hev3 hev4
  have hev234 := hMemStmt_seq_eq hw1 hwm1 hev2 hev34
  have hev1234 := hMemStmt_seq_eq hw1 hwm0 hev1 hev234
  exact ⟨wm4, rem4, hev1234, by omega, hwm4, hP4,
    (hfr4 dvChoicePtr (Or.inl (by simp [wiringInitKeepSlots]))).trans hcp3,
    hhp4_lo, hhp4_hi, hS4⟩

private lemma wl_laneRem_le_zero (cons : ℕ → ℕ) (N k : ℕ) :
    laneRem cons N k ≤ laneRem cons N 0 :=
  Finset.sum_le_sum_of_subset fun _ hi => by
    simp only [Finset.mem_Ico] at hi ⊢; omega

private lemma wl_hist_bounds (EB0 : ExplicitLaneSymBlockParams)
    {t Lfin eB eH np0 iOps : ℕ}
    (heH : Lfin + t * blockBits EB0.s₀ EB0.kD = eH)
    {cf0 : CanonCfg}
    (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
    (hnp0 : cf0.G.numPos = np0)
    {b0 : cf0.G.Arc → ℕ} (hW0 : ∀ f, b0 f ≤ 2 ^ eB)
    {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (hSum0 : ∑ v : cf0.G.Pos, (Cinit.p v).ops.length ≤ iOps)
    (hArgs0 : ∀ v, ∀ op ∈ (Cinit.p v).ops, op.argsLen ≤ 3)
    (hHid0 : ∀ v, (Cinit.p v).numIn + (Cinit.p v).numHid ≤ 384 * 2 ^ eB + eB * 2 ^ eB)
    (hCnt0 : ∀ v, (Cinit.p v).maxCount ≤ 2 ^ eB)
    {k : ℕ} (hk : k ≤ t * (EB0.s₀ + 1))
    (h : CanonHistory (canonWChain (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
      rfl rfl t Lfin) k 0 cf0 hcf0 b0) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let τ := canonWChain B rfl rfl t Lfin
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    WiringGraphBounds (h.terminal τ).1 (h.terminal τ).2 (h.symFactors τ σ Cinit)
      np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
      (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)) := by
  intro B τ σ
  let Wk := canonStepW B ^ k * (2 ^ eB + 1)
  let Wmax := wiringMaxWidth EB0 t (2 ^ eB)
  have hW1 : 1 ≤ canonStepW B := one_le_canonStepW B
  have hWk_le : Wk ≤ Wmax :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hW1 hk)
  have hclog_le : Nat.clog 2 (Wk + 1) + 2 ≤ Nat.clog 2 (Wmax + 1) + 2 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hWk_le 1)) 2
  have hsh := h.terminal_shape τ
  have hL_le : (h.terminal τ).1.G.L ≤ eH := by
    have hsh' : canonChainShp EB0.s₀ EB0.kD t Lfin k (h.terminal τ).1 := by
      unfold truncCanonShape at hsh
      have hk' : k ≤ t * (B.s₀ + 1) := hk
      rw [Nat.zero_add, min_eq_left hk'] at hsh
      exact hsh
    rw [hsh'.2, ← heH, ← laneRem_chainCons_zero (s₀ := EB0.s₀) (kD := EB0.kD) (t := t)]
    exact Nat.add_le_add_left (wl_laneRem_le_zero _ _ k) Lfin
  have hMW : maxWidth (h.terminal τ).2 + 1 ≤ Wk :=
    CanonHistory.maxWidth_terminal_le σ hW1 h hW0
  refine ⟨(wiring_hist_numPos_le τ h).trans_eq hnp0, hL_le, by omega, ?_, ?_, ?_, ?_⟩
  · have hs := (CanonHistory.symFactors_sum_ops_le σ h Cinit).trans (Nat.add_le_add_left hSum0 _)
    rw [hnp0] at hs
    exact hs.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)) iOps)
  · intro pos op hop
    exact CanonHistory.symFactors_argsLen_le σ h Cinit hArgs0 pos op hop
  · intro pos
    have hh := CanonHistory.symFactors_numHid_le σ hW1 h Cinit hW0 hHid0 pos
    refine hh.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) hk)
      (Nat.add_le_add_left ?_ _))
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1))
        (Nat.pow_le_pow_left hWk_le 2))
      hclog_le
  · intro pos
    have hc := CanonHistory.symFactors_maxCount_le σ hW1 h Cinit hW0 hCnt0 pos
    exact hc.trans (max_le_max_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWk_le 2)) hclog_le))

private lemma wl_post_raise_bounds (EB0 : ExplicitLaneSymBlockParams)
    {L'' np0 eH Wmax sOps mA Hmax Cmax : ℕ} (hmA2 : 2 ≤ mA)
    {cf : CanonCfg} (hd : cf.G.d = 2 ^ degExp EB0.s₀) (hL : cf.G.L = EB0.kD + L'')
    {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b}
    {Ccur : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib)}
    (hB : WiringGraphBounds cf b Ccur np0 eH Wmax sOps mA Hmax Cmax) :
    let EB := bridge_normalizeExplicitParams EB0
    let B := EB.toLaneSymBlockParams
    WiringGraphBounds
      (canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL)
      (canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b)
      (canonRaiseCompile (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD
        (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
        (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur)
      np0 eH Wmax (4 * 2 ^ EB0.kD * np0 + sOps) mA
      (wiringPostRaiseHidCap EB0 Wmax Hmax) (wiringPostRaiseCntCap Wmax Cmax) := by
  intro EB B
  obtain ⟨hops, hhid, hcnt, hargs⟩ := canonRaiseCompile_bounds (degExp EB0.s₀) EB0.kD
    (EB0.kD + L'') EB0.hkD (B.combLibOf initLib) 2 (wiring_combLib_eq2 EB)
    (B.combLibOf_libTrieOK initLib_trieOK) cf ⟨hd, hL⟩ b Ccur
  have hnpR : (canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL).G.numPos =
      cf.G.numPos := by
    rw [canonCfg_numPos, canonCfg_numPos]
    change cf.nX * 2 ^ (EB0.kD + L'') = cf.nX * 2 ^ cf.G.L
    rw [hL]
  have hsq : (maxWidth b + 1) ^ 2 ≤ (Wmax + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hB.hW 1) 2
  have hcl : Nat.clog 2 (maxWidth b + 2) + 2 ≤ Nat.clog 2 (Wmax + 2) + 2 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hB.hW 2)) 2
  refine ⟨hnpR.le.trans hB.hNumPos, by change EB0.kD + L'' ≤ eH; rw [← hL]; exact hB.hL,
    (maxWidth_le_iff _ _).2 fun f => (canonRaiseWidth_le cf _ _ _ EB0.hkD hd hL b f).trans hB.hW,
    hops.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hB.hNumPos) hB.hSumOps),
    fun pos op hop => (hargs hB.hArgs pos op hop).trans (max_le le_rfl hmA2),
    fun pos => ?_, fun pos => ?_⟩
  · have hsup : (Finset.univ.sup fun v : cf.G.Pos => (Ccur.p v).numIn + (Ccur.p v).numHid) ≤
        2 * 2 ^ degExp EB0.s₀ * Wmax + Hmax := by
      refine Finset.sup_le fun v _ => Nat.add_le_add ?_ (hB.hHid v)
      rw [Ccur.numIn v]
      have hnb := laneCanonSlots_nBits_le cf.G b v
      rw [hd] at hnb
      exact hnb.trans (Nat.mul_le_mul_left _ hB.hW)
    refine (hhid pos).trans ?_
    rw [Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hcl) hsup
  · have hsup : (Finset.univ.sup fun v : cf.G.Pos => (Ccur.p v).maxCount) ≤ Cmax :=
      Finset.sup_le fun v _ => hB.hCnt v
    refine (hcnt pos).trans ?_
    rw [Nat.one_mul]
    exact max_le_max (Nat.mul_le_mul hsq hcl) hsup

private lemma wl_step_good_zero {Shp : ℕ → CanonCfg → Prop}
    {τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))}
    (D : StepTapeDecoder τ) {n j : ℕ} {cf0 : CanonCfg} {hcf0 : Shp 0 cf0}
    {b0 : cf0.G.Arc → ℕ}
    (h : CanonHistory τ n 0 cf0 hcf0 b0) (hj : CanonHistory τ j 0 cf0 hcf0 b0)
    (hsh : Shp j (hj.terminal τ).1) (bits : ℕ → Bool) (N : ℕ)
    (hlt : j < n) (hle : D.histUsedBits h ≤ N)
    (hm : D.histMatchesTape h bits 0) (hmj : D.histMatchesTape hj bits 0) :
    D.histUsedBits hj + D.stepBits j (hj.terminal τ).1 hsh (hj.terminal τ).2 ≤ N ∧
    D.stepGood j (hj.terminal τ).1 hsh (hj.terminal τ).2
      (leBitsSlice bits (D.histUsedBits hj)
        (D.stepBits j (hj.terminal τ).1 hsh (hj.terminal τ).2)) := by
  have hx := wiring_hist_step_good_of_full τ D h hj bits 0 N hlt (by omega) hm hmj
  have haux : ∀ (m : ℕ) (_ : 0 + j = m) (h1 : Shp (0 + j) (hj.terminal τ).1)
      (h2 : Shp m (hj.terminal τ).1) (p1 p2 : ℕ) (_ : p1 = p2),
      (p1 + D.stepBits (0 + j) _ h1 (hj.terminal τ).2 ≤ N ∧
        D.stepGood (0 + j) _ h1 (hj.terminal τ).2
          (leBitsSlice bits p1 (D.stepBits (0 + j) _ h1 (hj.terminal τ).2))) →
      (p2 + D.stepBits m _ h2 (hj.terminal τ).2 ≤ N ∧
        D.stepGood m _ h2 (hj.terminal τ).2
          (leBitsSlice bits p2 (D.stepBits m _ h2 (hj.terminal τ).2))) := by
    rintro _ rfl _ _ _ _ rfl hy; exact hy
  exact haux j (Nat.zero_add j) (hj.terminal_shape τ) hsh _ _ (Nat.zero_add _) hx

private lemma wl_snoc_zero {Shp : ℕ → CanonCfg → Prop}
    {τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))}
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {j : ℕ} {cf0 : CanonCfg} {hcf0 : Shp 0 cf0} {b0 : cf0.G.Arc → ℕ}
    {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
    (hj : CanonHistory τ j 0 cf0 hcf0 b0) (hsh : Shp j (hj.terminal τ).1)
    (bits : ℕ → Bool) (wm : ℕ → ℕ) (hpLo : ℕ)
    (hmj : D.histMatchesTape hj bits 0)
    (hs : D.stepGood j (hj.terminal τ).1 hsh (hj.terminal τ).2
      (leBitsSlice bits (D.histUsedBits hj)
        (D.stepBits j (hj.terminal τ).1 hsh (hj.terminal τ).2)))
    (hS : SymGraphMem wm
      ((τ j).next _ hsh _ (D.stepEquiv j _ hsh _ ⟨_, hs⟩))
      ((τ j).b' _ hsh _ (D.stepEquiv j _ hsh _ ⟨_, hs⟩))
      ((σ j).compile _ hsh _ (D.stepEquiv j _ hsh _ ⟨_, hs⟩) (hj.symFactors τ σ Cinit)) hpLo) :
    ∃ h' : CanonHistory τ (j + 1) 0 cf0 hcf0 b0,
      D.histUsedBits h' = D.histUsedBits hj +
        D.stepBits j (hj.terminal τ).1 hsh (hj.terminal τ).2 ∧
      D.histMatchesTape h' bits 0 ∧
      SymGraphMem wm (h'.terminal τ).1 (h'.terminal τ).2 (h'.symFactors τ σ Cinit) hpLo := by
  have haux : ∀ (m : ℕ) (_ : 0 + j = m) (h1 : Shp (0 + j) (hj.terminal τ).1)
      (h2 : Shp m (hj.terminal τ).1) (p1 p2 : ℕ) (_ : p1 = p2)
      (hs2 : D.stepGood m (hj.terminal τ).1 h2 (hj.terminal τ).2
        (leBitsSlice bits p2 (D.stepBits m (hj.terminal τ).1 h2 (hj.terminal τ).2)))
      (_ : SymGraphMem wm
        ((τ m).next _ h2 _ (D.stepEquiv m _ h2 _ ⟨_, hs2⟩))
        ((τ m).b' _ h2 _ (D.stepEquiv m _ h2 _ ⟨_, hs2⟩))
        ((σ m).compile _ h2 _ (D.stepEquiv m _ h2 _ ⟨_, hs2⟩) (hj.symFactors τ σ Cinit)) hpLo),
      ∃ hs1 : D.stepGood (0 + j) (hj.terminal τ).1 h1 (hj.terminal τ).2
          (leBitsSlice bits p1 (D.stepBits (0 + j) (hj.terminal τ).1 h1 (hj.terminal τ).2)),
        D.stepBits (0 + j) (hj.terminal τ).1 h1 (hj.terminal τ).2 =
          D.stepBits m (hj.terminal τ).1 h2 (hj.terminal τ).2 ∧
        SymGraphMem wm
          ((τ (0 + j)).next _ h1 _ (D.stepEquiv (0 + j) _ h1 _ ⟨_, hs1⟩))
          ((τ (0 + j)).b' _ h1 _ (D.stepEquiv (0 + j) _ h1 _ ⟨_, hs1⟩))
          ((σ (0 + j)).compile _ h1 _ (D.stepEquiv (0 + j) _ h1 _ ⟨_, hs1⟩)
            (hj.symFactors τ σ Cinit)) hpLo := by
    rintro _ rfl _ _ _ _ rfl hs2 hS2; exact ⟨hs2, rfl, hS2⟩
  obtain ⟨hs1, hsb, hS1⟩ := haux j (Nat.zero_add j) (hj.terminal_shape τ) hsh
    (0 + D.histUsedBits hj) (D.histUsedBits hj) (Nat.zero_add _) hs hS
  obtain ⟨h', hu, hm', hS'⟩ :=
    wiring_hist_snoc_step τ D σ Cinit hj bits 0 wm hpLo hmj hs1 hS1
  exact ⟨h', by rw [hu, hsb], hm', hS'⟩

private lemma wl_step_bad_zero {Shp : ℕ → CanonCfg → Prop}
    {τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))}
    (D : StepTapeDecoder τ) {j : ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    (h1 : Shp (0 + j) cf) (h2 : Shp j cf) (bits : ℕ → Bool) (ptr N : ℕ)
    (hbad : ¬ (0 + ptr + D.stepBits (0 + j) cf h1 b ≤ N ∧
      D.stepGood (0 + j) cf h1 b (leBitsSlice bits (0 + ptr) (D.stepBits (0 + j) cf h1 b)))) :
    ¬ (ptr + D.stepBits j cf h2 b ≤ N ∧
      D.stepGood j cf h2 b (leBitsSlice bits ptr (D.stepBits j cf h2 b))) := by
  have haux : ∀ (m : ℕ) (_ : 0 + j = m) (ha : Shp (0 + j) cf) (hb : Shp m cf)
      (p1 p2 : ℕ) (_ : p1 = p2),
      ¬ (p1 + D.stepBits (0 + j) cf ha b ≤ N ∧
        D.stepGood (0 + j) cf ha b (leBitsSlice bits p1 (D.stepBits (0 + j) cf ha b))) →
      ¬ (p2 + D.stepBits m cf hb b ≤ N ∧
        D.stepGood m cf hb b (leBitsSlice bits p2 (D.stepBits m cf hb b))) := by
    rintro _ rfl _ _ _ _ rfl hx; exact hx
  exact haux j (Nat.zero_add j) h1 h2 (0 + ptr) ptr (Nat.zero_add ptr) hbad

private lemma wl_persist_of_keep {EB0 : ExplicitLaneSymBlockParams} {N tblDc0 w : ℕ}
    {x : Fin N → Bool} {wm wm' : ℕ → ℕ}
    (hP : WiringPersistentOK EB0 N tblDc0 w x wm)
    (hfr : ∀ z, (z ∈ wiringKeepSlots ∨ (300 ≤ z ∧ z < wiringHpLo EB0 N)) → wm' z = wm z) :
    WiringPersistentOK EB0 N tblDc0 w x wm' ∧
    wm' dvBlk = wm dvBlk ∧ wm' dvStepBnd = wm dvStepBnd :=
  ⟨wiringPersistentOK_frame hP
      (fun a ha => hfr a (Or.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [wiringKeepSlots])))
      (fun a h1 h2 => hfr a (Or.inr ⟨h1, h2⟩)),
    hfr dvBlk (Or.inl (by simp [wiringKeepSlots])),
    hfr dvStepBnd (Or.inl (by simp [wiringKeepSlots]))⟩

private def WlLoopInv (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin w N tblDc0 initHeap stepHeap : ℕ) (x : Fin N → Bool)
    {cf0 : CanonCfg}
    (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
    {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib))
    (k : ℕ) (wm : ℕ → ℕ) : Prop :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  let τ := canonWChain B rfl rfl t Lfin
  let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
  let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
  let hpLo := wiringHpLo EB0 N
  WiringPersistentOK EB0 N tblDc0 w x wm ∧
  hpLo ≤ wm dvHeap ∧ wm dvHeap ≤ hpLo + initHeap + k * stepHeap ∧
  ∃ h : CanonHistory τ k 0 cf0 hcf0 b0,
    D.histUsedBits h ≤ N ∧
    D.histMatchesTape h (leBitsExtend x) 0 ∧
    wm dvChoicePtr = 300 + D.histUsedBits h ∧
    SymGraphMem wm (h.terminal τ).1 (h.terminal τ).2 (h.symFactors τ σ Cinit) hpLo

private lemma wl_loopInv_frame {EB0 : ExplicitLaneSymBlockParams}
    {t Lfin w N tblDc0 initHeap stepHeap : ℕ} {x : Fin N → Bool}
    {cf0 : CanonCfg}
    {hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0}
    {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
    {Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib)}
    (k : ℕ) (wm₁ wm₂ : ℕ → ℕ)
    (hfe : ∀ a, 32 ≤ a → a ≠ dvBlk → a ≠ dvStepBnd → wm₁ a = wm₂ a)
    (hI : WlLoopInv EB0 t Lfin w N tblDc0 initHeap stepHeap x hcf0 Cinit k wm₁) :
    WlLoopInv EB0 t Lfin w N tblDc0 initHeap stepHeap x hcf0 Cinit k wm₂ := by
  rcases hI with ⟨hP, hlo, hhi, h, hu, hm, hcp, hS⟩
  have hhp : wm₂ dvHeap = wm₁ dvHeap := (hfe _ (by decide) (by decide) (by decide)).symm
  have h300 : 300 ≤ wiringHpLo EB0 N := by
    dsimp [wiringHpLo, diagStaticEnd]; omega
  refine ⟨wiringPersistentOK_frame hP
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hfe _ (by decide) (by decide) (by decide)).symm)
      (fun a ha _ => (hfe a (by omega) (by dsimp [dvBlk]; omega)
        (by dsimp [dvStepBnd]; omega)).symm),
    hhp ▸ hlo, hhp ▸ hhi, h, hu, hm,
    (hfe _ (by decide) (by decide) (by decide)).symm.trans hcp,
    symGraphMem_frame hS hhp.ge
      ⟨(hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm,
       (hfe _ (by decide) (by decide) (by decide)).symm⟩
      (fun a ha _ => (hfe a (by omega) (by dsimp [dvBlk]; omega)
        (by dsimp [dvStepBnd]; omega)).symm)⟩

private lemma wl_4096_le {w : ℕ} (hw : 12 ≤ w) : 4096 ≤ 2 ^ w :=
  le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hw)

private lemma wl_hp_two {a b c d s : ℕ} (h1 : b ≤ a + c) (h2 : c + d ≤ s) : b + d ≤ a + s := by
  omega

private lemma wl_rem_two {c1 c2 s r r1 : ℕ} (hc : c1 + c2 ≤ s) (hr : s ≤ r)
    (h1 : r - c1 ≤ r1) : c2 ≤ r1 := by omega

private lemma wl_rem_two_end {c1 c2 s r r1 r2 : ℕ} (hc : c1 + c2 ≤ s)
    (h1 : r - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) : r - s ≤ r2 := by omega

private lemma wl_pc_seq {pc pc1 a b B : ℕ} (h1 : pc1 = pc + 5 * a)
    (h2 : pc + 5 * (a + b) < B) : pc1 + 5 * b < B := by omega

private lemma wl_pc_left {pc a b B : ℕ} (h : pc + 5 * (a + b) < B) : pc + 5 * a < B := by omega

private lemma wl_inv_congr {P : ℕ → Prop} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h : P k₁) : P k₂ := by
  subst hk; exact h

private lemma wl_one_step_good (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    {hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C}
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    {Lfin tblDc0 : ℕ} {Dc : ℕ → ℕ} :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ (x : Fin N → Bool) {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
          (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)))
      (_hhpCap : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1))
      (blk r : ℕ) (_hblk : blk < t) (hr : r < EB0.s₀ + 1)
      (wm om : ℕ → ℕ) (rem : ℕ) (_hwm : ∀ a, wm a < 2 ^ w)
      (_hI : WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
        (blk * (EB0.s₀ + 1) + r) wm)
      (_hgood : ∀ (hk : CanonHistory τ (blk * (EB0.s₀ + 1) + r) 0 cf0 hcf0 b0)
        (hsh : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1))
          (blk * (EB0.s₀ + 1) + r) (hk.terminal τ).1),
        D.histMatchesTape hk (leBitsExtend x) 0 →
        D.histUsedBits hk + D.stepBits _ (hk.terminal τ).1 hsh (hk.terminal τ).2 ≤ N ∧
        D.stepGood _ (hk.terminal τ).1 hsh (hk.terminal τ).2
          (leBitsSlice (leBitsExtend x) (D.histUsedBits hk)
            (D.stepBits _ (hk.terminal τ).1 hsh (hk.terminal τ).2)))
      (_hrem : stepCost ≤ rem),
      ∃ wm' rem',
        evalMemStmt w R A u Dc
          ((wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt)[r]'(by
            rw [wl_loopBodyList_length]; exact hr)) wm om rem = some (wm', om, rem') ∧
        rem - stepCost ≤ rem' ∧
        wm' dvBlk = wm dvBlk ∧ wm' dvStepBnd = wm dvStepBnd ∧
        WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
          (blk * (EB0.s₀ + 1) + r + 1) wm' := by
  intro B p t w eB eH A R u np0 N iOps stepCost stepHeap τ D σ x cf0 hcf0 b0 F0 Cinit
    hBnd hhpCap blk r hblk hr wm om rem hwm hI hgood hrem
  let k := blk * (EB0.s₀ + 1) + r
  have hk_lt : k < t * (EB0.s₀ + 1) := by
    have h1 : (blk + 1) * (EB0.s₀ + 1) ≤ t * (EB0.s₀ + 1) := Nat.mul_le_mul_right _ hblk
    rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [k]; omega
  have hmod_eq : k % (EB0.s₀ + 1) = r := by
    dsimp only [k]; rw [Nat.mul_comm blk, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rcases hI with ⟨hP, hlo, hhi, hk, hu, hm, hcp, hS⟩
  have hsh : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1))
      k (hk.terminal τ).1 := by
    have hs0 := hk.terminal_shape τ; rwa [Nat.zero_add] at hs0
  obtain ⟨hfit_len, hsg⟩ := hgood hk hsh hm
  have hGB := hBnd hk_lt.le hk
  have hhp_next : wm dvHeap + stepHeap ≤ wiringHpLo EB0 N + drv.initHeap + (k + 1) * stepHeap := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right hhi stepHeap
  have hhp_lt : wm dvHeap + stepHeap < 2 ^ (w - 1) :=
    lt_of_le_of_lt (hhp_next.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_lt) _)) hhpCap
  by_cases hrs : r < EB0.s₀
  · have hk_mod : k % (EB0.s₀ + 1) < EB0.s₀ := hmod_eq.symm ▸ hrs
    obtain ⟨hbits, hiff, hmk⟩ := wiring_pack_step_unfold EB0 hb.hbits_fit hk_lt hk_mod
      (hk.terminal τ).1 hsh (hk.terminal τ).2 hGB.hW hP.tape hu
    obtain ⟨ι, hch, htr⟩ := hmk hfit_len hsg
    have hall := hiff.mpr ⟨hfit_len, hsg⟩
    let r' : Fin EB0.s₀ := ⟨k % (EB0.s₀ + 1), hk_mod⟩
    have hpH : drv.packHeap ≤ stepHeap := le_max_left _ _
    have hpC : drv.packCost ≤ stepCost := le_max_left _ _
    obtain ⟨wm', rem', hev, hr', hhp_lo', hhp_hi', hcp', hS', hfr'⟩ :=
      drv.pack_ok r' _ Dc tblDc0 x (hk.terminal τ).1 _ _ (hk.terminal τ).2
        (hk.symFactors τ σ Cinit) ι wm om (wm dvHeap) (D.histUsedBits hk) rem
        hwm hP hS hGB rfl hlo
        (lt_of_le_of_lt (Nat.add_le_add_left hpH _) hhp_lt)
        hcp hu hall hch (hpC.trans hrem)
    have hr_eq : r' = ⟨r, hrs⟩ := Fin.ext hmod_eq
    rw [hr_eq] at hev
    obtain ⟨hP', hblk', hbnd'⟩ := wl_persist_of_keep hP hfr'
    obtain ⟨h', hu', hm', hS''⟩ :=
      wl_snoc_zero D σ Cinit hk hsh (leBitsExtend x) wm' (wiringHpLo EB0 N) hm hsg
        (htr (hk.symFactors τ σ Cinit) hS')
    refine ⟨wm', rem', ?_, (Nat.sub_le_sub_left hpC rem).trans hr', hblk', hbnd', hP',
      hlo.trans hhp_lo', hhp_hi'.trans ((Nat.add_le_add_left hpH _).trans hhp_next),
      h', hu'.le.trans hfit_len, hm', ?_, hS''⟩
    · rw [wl_loopBodyList_get_lt _ _ _ _ hrs]; exact hev
    · rw [hcp', hu', hbits, Nat.add_assoc]
  · have hreq : r = EB0.s₀ := Nat.le_antisymm (Nat.lt_succ_iff.mp hr) (Nat.le_of_not_lt hrs)
    have hk_mod : ¬ k % (EB0.s₀ + 1) < EB0.s₀ := hmod_eq.symm ▸ hrs
    have hrrH : drv.raiseHeap + drv.restHeap ≤ stepHeap := le_max_right _ _
    have hrrC : drv.raiseCost + drv.restCost ≤ stepCost := le_max_right _ _
    let hPsh := wiring_rest_hP EB0.s₀ EB0.kD t Lfin k hk_lt hk_mod
      (hk.terminal τ).1 (wiring_trunc_lt_in hk_lt _ hsh)
    obtain ⟨wm1, rem1, hev1, hr1, hhp1_lo, hhp1_hi, hcp1, hS1, hfr1⟩ :=
      drv.raise_ok _ Dc tblDc0 x (hk.terminal τ).1 hPsh.1 hPsh.2 (hk.terminal τ).2
        (hk.symFactors τ σ Cinit) wm om (wm dvHeap) rem hwm hP hS hGB rfl hlo
        (lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hrrH) _) hhp_lt)
        (((Nat.le_add_right _ _).trans hrrC).trans hrem)
    have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) hb.hw12
    have hwm1 := (evalMemStmt_props w R A u Dc hw1 _ _ _ _ _ _ _ hev1 hwm).2
    obtain ⟨hP1, hblk1, hbnd1⟩ := wl_persist_of_keep hP hfr1
    obtain ⟨hbits, hiff, hmk⟩ := wiring_rest_step_unfold EB0 hb.hbits_fit hk_lt hk_mod
      (hk.terminal τ).1 hsh (hk.terminal τ).2 hGB.hW hP1.tape hu
    obtain ⟨ι, hch, htr⟩ := hmk hfit_len hsg
    have hall := hiff.mpr ⟨hfit_len, hsg⟩
    have hmA2 : 2 ≤ wiringMaxArgs EB0 := le_trans (by decide : 2 ≤ 3) (le_max_left _ _)
    have hGBR := wl_post_raise_bounds EB0 hmA2 hPsh.1 hPsh.2 hGB
    obtain ⟨wm2, rem2, hev2, hr2, hhp2_lo, hhp2_hi, hcp2, hS2, hfr2⟩ :=
      drv.rest_ok _ Dc tblDc0 x (hk.terminal τ).1 hPsh.1 hPsh.2 (hk.terminal τ).2
        (hk.symFactors τ σ Cinit) ι wm1 om (wm1 dvHeap) (D.histUsedBits hk) rem1
        hwm1 hP1 hS1 hGBR rfl (hlo.trans hhp1_lo)
        (lt_of_le_of_lt (wl_hp_two hhp1_hi hrrH) hhp_lt)
        (hcp1.trans hcp) hu hall hch (wl_rem_two hrrC hrem hr1)
    obtain ⟨hP2, hblk2, hbnd2⟩ := wl_persist_of_keep hP1 hfr2
    obtain ⟨h', hu', hm', hS''⟩ :=
      wl_snoc_zero D σ Cinit hk hsh (leBitsExtend x) wm2 (wiringHpLo EB0 N) hm hsg
        (htr (hk.symFactors τ σ Cinit) hS2)
    refine ⟨wm2, rem2, ?_, wl_rem_two_end hrrC hr1 hr2, hblk2.trans hblk1, hbnd2.trans hbnd1, hP2,
      (hlo.trans hhp1_lo).trans hhp2_lo,
      (hhp2_hi.trans (wl_hp_two hhp1_hi hrrH)).trans hhp_next,
      h', hu'.le.trans hfit_len, hm', ?_, hS''⟩
    · subst hreq; rw [wl_loopBodyList_get_last]
      exact hMemStmt_seq_eq hw1 hwm hev1 hev2
    · rw [hcp2, hu', hbits, Nat.add_assoc]

private lemma wl_one_step_rej (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    {hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C}
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    {Lfin tblDc0 : ℕ} {Dc : ℕ → ℕ} :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ (x : Fin N → Bool) {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
          (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)))
      (_hhpCap : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1))
      (blk r : ℕ) (_hblk : blk < t) (hr : r < EB0.s₀ + 1)
      (m : SeqMachine) (rk rem : ℕ)
      (_hp : m.padded = false) (_hh : m.halted = none) (_hz : m.regs rZeroReg = 0)
      (_hwm : ∀ a, m.workMem a < 2 ^ w)
      (_hI : WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
        (blk * (EB0.s₀ + 1) + r) m.workMem)
      (_hbad : ∀ (hk : CanonHistory τ (blk * (EB0.s₀ + 1) + r) 0 cf0 hcf0 b0)
        (hsh : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1))
          (blk * (EB0.s₀ + 1) + r) (hk.terminal τ).1),
        D.histMatchesTape hk (leBitsExtend x) 0 →
        ¬ (D.histUsedBits hk + D.stepBits _ (hk.terminal τ).1 hsh (hk.terminal τ).2 ≤ N ∧
          D.stepGood _ (hk.terminal τ).1 hsh (hk.terminal τ).2
            (leBitsSlice (leBitsExtend x) (D.histUsedBits hk)
              (D.stepBits _ (hk.terminal τ).1 hsh (hk.terminal τ).2))))
      (_hrem : stepCost ≤ rem)
      (_hpc : m.pc + 5 * (compileMemStmt w
        ((wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt)[r]'(by
          rw [wl_loopBodyList_length]; exact hr))).instrCount < 2 ^ w),
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w
        ((wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt)[r]'(by
          rw [wl_loopBodyList_length]; exact hr))) m rk rem = none := by
  intro B p t w eB eH A R u np0 N iOps stepCost stepHeap τ D σ x cf0 hcf0 b0 F0 Cinit
    hBnd hhpCap blk r hblk hr m rk rem hp hh hz hwm hI hbad hrem hpc
  let k := blk * (EB0.s₀ + 1) + r
  have hk_lt : k < t * (EB0.s₀ + 1) := by
    have h1 : (blk + 1) * (EB0.s₀ + 1) ≤ t * (EB0.s₀ + 1) := Nat.mul_le_mul_right _ hblk
    rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [k]; omega
  have hmod_eq : k % (EB0.s₀ + 1) = r := by
    dsimp only [k]; rw [Nat.mul_comm blk, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rcases hI with ⟨hP, hlo, hhi, hk, hu, hm, hcp, hS⟩
  have hsh : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1))
      k (hk.terminal τ).1 := by
    have hs0 := hk.terminal_shape τ; rwa [Nat.zero_add] at hs0
  have hnb := hbad hk hsh hm
  have hGB := hBnd hk_lt.le hk
  have hhp_lt : m.workMem dvHeap + stepHeap < 2 ^ (w - 1) := by
    have h1 : m.workMem dvHeap + stepHeap ≤
        wiringHpLo EB0 N + drv.initHeap + (k + 1) * stepHeap := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact Nat.add_le_add_right hhi stepHeap
    exact lt_of_le_of_lt (h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_lt) _)) hhpCap
  by_cases hrs : r < EB0.s₀
  · have hk_mod : k % (EB0.s₀ + 1) < EB0.s₀ := hmod_eq.symm ▸ hrs
    obtain ⟨_, hiff, _⟩ := wiring_pack_step_unfold EB0 hb.hbits_fit hk_lt hk_mod
      (hk.terminal τ).1 hsh (hk.terminal τ).2 hGB.hW hP.tape hu
    let r' : Fin EB0.s₀ := ⟨k % (EB0.s₀ + 1), hk_mod⟩
    have hr_eq : r' = ⟨r, hrs⟩ := Fin.ext hmod_eq
    rw [wl_loopBodyList_get_lt _ _ _ _ hrs] at hpc ⊢
    rw [← hr_eq] at hpc ⊢
    have hpH : drv.packHeap ≤ stepHeap := le_max_left _ _
    have hpC : drv.packCost ≤ stepCost := le_max_left _ _
    exact drv.pack_rej r' _ Dc tblDc0 x (hk.terminal τ).1 _ _ (hk.terminal τ).2
      (hk.symFactors τ σ Cinit) m rk (m.workMem dvHeap) (D.histUsedBits hk) rem
      hp hh hz hwm hP hS hGB rfl hlo
      (lt_of_le_of_lt (Nat.add_le_add_left hpH _) hhp_lt)
      hcp hu (fun hall => hnb (hiff.mp hall)) (hpC.trans hrem) hpc
  · have hreq : r = EB0.s₀ := Nat.le_antisymm (Nat.lt_succ_iff.mp hr) (Nat.le_of_not_lt hrs)
    have hk_mod : ¬ k % (EB0.s₀ + 1) < EB0.s₀ := hmod_eq.symm ▸ hrs
    have hrrH : drv.raiseHeap + drv.restHeap ≤ stepHeap := le_max_right _ _
    have hrrC : drv.raiseCost + drv.restCost ≤ stepCost := le_max_right _ _
    let hPsh := wiring_rest_hP EB0.s₀ EB0.kD t Lfin k hk_lt hk_mod
      (hk.terminal τ).1 (wiring_trunc_lt_in hk_lt _ hsh)
    obtain ⟨wm1, rem1, hev1, hr1, hhp1_lo, hhp1_hi, hcp1, hS1, hfr1⟩ :=
      drv.raise_ok _ Dc tblDc0 x (hk.terminal τ).1 hPsh.1 hPsh.2 (hk.terminal τ).2
        (hk.symFactors τ σ Cinit) m.workMem m.outMem (m.workMem dvHeap) rem hwm hP hS hGB
        rfl hlo
        (lt_of_le_of_lt (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hrrH) _) hhp_lt)
        (((Nat.le_add_right _ _).trans hrrC).trans hrem)
    have hw2 : 2 ≤ w := le_trans (by decide : 2 ≤ 12) hb.hw12
    have hwm1 := (evalMemStmt_props w R A u Dc (le_trans (by decide : 1 ≤ 2) hw2)
      _ _ _ _ _ _ _ hev1 hwm).2
    obtain ⟨hP1, _, _⟩ := wl_persist_of_keep hP hfr1
    obtain ⟨_, hiff, _⟩ := wiring_rest_step_unfold EB0 hb.hbits_fit hk_lt hk_mod
      (hk.terminal τ).1 hsh (hk.terminal τ).2 hGB.hW hP1.tape hu
    have hmA2 : 2 ≤ wiringMaxArgs EB0 := le_trans (by decide : 2 ≤ 3) (le_max_left _ _)
    have hGBR := wl_post_raise_bounds EB0 hmA2 hPsh.1 hPsh.2 hGB
    subst hreq
    rw [wl_loopBodyList_get_last] at hpc ⊢
    refine hReject_seq_right hw2 drv.raiseStmt drv.restStmt drv.hRaiseSlots
      m rk rem hwm hp hh hz hpc hev1 ?_
    intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hm1 _ hrem1' _
    have hpc_r : m1.pc + 5 * (compileMemStmt w drv.restStmt).instrCount < 2 ^ w :=
      wl_pc_seq hpc1 hpc
    exact drv.rest_rej _ Dc tblDc0 x (hk.terminal τ).1 hPsh.1 hPsh.2 (hk.terminal τ).2
      (hk.symFactors τ σ Cinit) m1 r1 (wm1 dvHeap) (D.histUsedBits hk) rem1'
      hp1 hh1 hz1 (hm1 ▸ hwm1) (hm1 ▸ hP1) (hm1 ▸ hS1) hGBR
      (by rw [hm1]) (hlo.trans hhp1_lo)
      (lt_of_le_of_lt (wl_hp_two hhp1_hi hrrH) hhp_lt)
      (by rw [hm1]; exact hcp1.trans hcp) hu
      (fun hall => hnb (hiff.mp (hm1 ▸ hall))) (wl_rem_two hrrC hrem (hr1.trans hrem1')) hpc_r

private lemma wl_block_good (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    {hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C}
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    {Lfin tblDc0 : ℕ} {Dc : ℕ → ℕ} :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ (x : Fin N → Bool) {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
          (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)))
      (_hhpCap : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1))
      {nRef : ℕ} (hRef : CanonHistory τ nRef 0 cf0 hcf0 b0)
      (_hRef_le : D.histUsedBits hRef ≤ N) (_hRef_m : D.histMatchesTape hRef (leBitsExtend x) 0)
      (blk : ℕ) (_hblk : blk < t) (_hblk_ref : (blk + 1) * (EB0.s₀ + 1) ≤ nRef)
      (wm om : ℕ → ℕ) (rem : ℕ) (_hwm : ∀ a, wm a < 2 ^ w)
      (_hI : WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
        (blk * (EB0.s₀ + 1)) wm)
      (_hrem : (EB0.s₀ + 1) * stepCost ≤ rem),
      ∃ wm' rem',
        evalMemStmt w R A u Dc
          (mSeqList (wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt))
          wm om rem = some (wm', om, rem') ∧
        rem - (EB0.s₀ + 1) * stepCost ≤ rem' ∧
        wm' dvBlk = wm dvBlk ∧ wm' dvStepBnd = wm dvStepBnd ∧
        WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
          ((blk + 1) * (EB0.s₀ + 1)) wm' := by
  intro B p t w eB eH A R u np0 N iOps stepCost stepHeap τ D σ x cf0 hcf0 b0 F0 Cinit
    hBnd hhpCap nRef hRef hRef_le hRef_m blk hblk hblk_ref wm om rem hwm hI hrem
  let ss := wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt
  let cs := List.replicate (EB0.s₀ + 1) stepCost
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun r wm' =>
    wm' dvBlk = wm dvBlk ∧ wm' dvStepBnd = wm dvStepBnd ∧
    WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
      (blk * (EB0.s₀ + 1) + r) wm'
  have hsum : cs.sum = (EB0.s₀ + 1) * stepCost := by simp [cs]
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) hb.hw12
  obtain ⟨wm', rem', hev, hr', hIf⟩ :=
    wiring_evalMemStmt_mSeqList_list (R := R) (A := A) (u := u) (Dc := Dc) hw1 ss cs Inv
      wm om rem (by simp [ss, cs, wl_loopBodyList_length]) hwm ⟨rfl, rfl, hI⟩
      (by rw [hsum]; exact hrem)
      (fun r hr wm1 rem1 hwm1 ⟨hb1, hs1, hI1⟩ hc1 => by
        have hr_lt : r < EB0.s₀ + 1 := by simpa [ss, wl_loopBodyList_length] using hr
        have hgd : cs.getD r 0 = stepCost := by
          simp [cs, List.getD_eq_getElem?_getD, hr_lt]
        rw [hgd] at hc1 ⊢
        obtain ⟨wm2, rem2, hev2, hr2, hb2, hs2, hI2⟩ :=
          wl_one_step_good EB0 drv x hcf0 Cinit hBnd hhpCap blk r hblk hr_lt wm1 om rem1
            hwm1 hI1 (fun hk hsh hmk => wl_step_good_zero D hRef hk hsh (leBitsExtend x) N
              (by rw [Nat.add_mul, Nat.one_mul] at hblk_ref; omega) hRef_le hRef_m hmk) hc1
        exact ⟨wm2, rem2, hev2, hr2, hb2.trans hb1, hs2.trans hs1, hI2⟩)
  rw [hsum] at hr'
  have hlen : ss.length = EB0.s₀ + 1 := wl_loopBodyList_length _ _ _ _
  rw [hlen] at hIf
  refine ⟨wm', rem', hev, hr', hIf.1, hIf.2.1, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]; exact hIf.2.2

private lemma wl_loop_good (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    {hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C}
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    {Lfin tblDc0 : ℕ} {Dc : ℕ → ℕ} :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ (x : Fin N → Bool) {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
          (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)))
      (_hhpCap : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1))
      (_ht_w : t < 2 ^ w)
      (hFull : CanonHistory τ (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0)
      (_hF_le : D.histUsedBits hFull ≤ N) (_hF_m : D.histMatchesTape hFull (leBitsExtend x) 0)
      (wm om : ℕ → ℕ) (rem : ℕ) (_hwm : ∀ a, wm a < 2 ^ w)
      (_hI0 : WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit 0 wm)
      (_hrem : 120 + t * ((EB0.s₀ + 1) * stepCost + 174) ≤ rem),
      ∃ wm' rem',
        evalMemStmt w R A u Dc
          (wiringLoopStmt EB0.s₀ t drv.packStmt drv.raiseStmt drv.restStmt)
          wm om rem = some (wm', om, rem') ∧
        rem - (120 + t * ((EB0.s₀ + 1) * stepCost + 174)) ≤ rem' ∧
        WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
          (t * (EB0.s₀ + 1)) wm' := by
  intro B p t w eB eH A R u np0 N iOps stepCost stepHeap τ D σ x cf0 hcf0 b0 F0 Cinit
    hBnd hhpCap ht_w hFull hF_le hF_m wm om rem hwm hI0 hrem
  have h4096 : 4096 ≤ 2 ^ w := wl_4096_le hb.hw12
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) hb.hw12
  exact wiring_evalMemStmt_hForRange_zero_om hw1 dvBlk dvStepBnd
    ⟨by decide, lt_of_lt_of_le (by decide : dvBlk < 4096) h4096⟩
    ⟨by decide, lt_of_lt_of_le (by decide : dvStepBnd < 4096) h4096⟩ (by decide)
    t ht_w (mSeqList (wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt))
    ((EB0.s₀ + 1) * stepCost) wm om rem hwm
    (fun j => WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit
      (j * (EB0.s₀ + 1)))
    (fun j => wl_loopInv_frame (j * (EB0.s₀ + 1)))
    (wl_inv_congr (P := fun k =>
      WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit k wm)
      (Nat.zero_mul (EB0.s₀ + 1)).symm hI0)
    (fun j wm' om' rem' hj hIj hwm' hsc =>
      wl_block_good EB0 drv x hcf0 Cinit hBnd hhpCap hFull hF_le hF_m j hj
        (Nat.mul_le_mul_right _ hj) wm' om' rem' hwm' hIj hsc)
    hrem

private lemma wl_loop_bad (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    {hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C}
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    {Lfin tblDc0 : ℕ} {Dc : ℕ → ℕ} :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ (x : Fin N → Bool) {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH (wiringMaxWidth EB0 t (2 ^ eB)) (wiringSumOpsCap EB0 t np0 iOps)
          (wiringMaxArgs EB0) (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (2 ^ eB)))
      (_hhpCap : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1))
      (_ht_w : t < 2 ^ w)
      (j : ℕ) (_hj_lt : j < t * (EB0.s₀ + 1))
      (hj : CanonHistory τ j 0 cf0 hcf0 b0)
      (_hj_le : D.histUsedBits hj ≤ N) (_hj_m : D.histMatchesTape hj (leBitsExtend x) 0)
      (_hbad : ¬ (0 + D.histUsedBits hj +
          D.stepBits (0 + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2 ≤ N ∧
        D.stepGood (0 + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2
          (leBitsSlice (leBitsExtend x) (0 + D.histUsedBits hj)
            (D.stepBits (0 + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2))))
      (m : SeqMachine) (rk rem : ℕ)
      (_hwm : ∀ a, m.workMem a < 2 ^ w) (_hp : m.padded = false) (_hh : m.halted = none)
      (_hz : m.regs rZeroReg = 0)
      (_hI0 : WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit 0 m.workMem)
      (_hrem : 120 + t * ((EB0.s₀ + 1) * stepCost + 174) ≤ rem)
      (_hpc : m.pc + 5 * (compileMemStmt w
        (wiringLoopStmt EB0.s₀ t drv.packStmt drv.raiseStmt drv.restStmt)).instrCount < 2 ^ w),
      evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w
        (wiringLoopStmt EB0.s₀ t drv.packStmt drv.raiseStmt drv.restStmt)) m rk rem = none := by
  intro B p t w eB eH A R u np0 N iOps stepCost stepHeap τ D σ x cf0 hcf0 b0 F0 Cinit
    hBnd hhpCap ht_w j hj_lt hj hj_le hj_m hbad m rk rem hwm hp hh hz hI0 hrem hpc
  have h4096 : 4096 ≤ 2 ^ w := wl_4096_le hb.hw12
  have hw2 : 2 ≤ w := le_trans (by decide : 2 ≤ 12) hb.hw12
  let s1 := EB0.s₀ + 1
  have hs1_pos : 0 < s1 := Nat.succ_pos _
  let blk := j / s1
  let r := j % s1
  have hjeq : blk * s1 + r = j := by
    dsimp only [blk, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod j s1
  have hblk_lt : blk < t := (Nat.div_lt_iff_lt_mul hs1_pos).mpr hj_lt
  have hr_lt : r < s1 := Nat.mod_lt j hs1_pos
  let ss := wiringLoopBodyList EB0.s₀ drv.packStmt drv.raiseStmt drv.restStmt
  have hss_sl := wl_loopBodyList_allSlotsLt drv.hPackSlots drv.hRaiseSlots drv.hRestSlots
  refine wiring_hReject_hForRange_zero hw2 (le_trans (by decide : 32 ≤ 4096) h4096)
    dvBlk dvStepBnd
    ⟨by decide, lt_of_lt_of_le (by decide : dvBlk < 4096) h4096⟩
    ⟨by decide, lt_of_lt_of_le (by decide : dvStepBnd < 4096) h4096⟩ (by decide)
    t blk hblk_lt ht_w (mSeqList ss) (hAllSlotsLt_mSeqList ss hss_sl) (s1 * stepCost)
    m rk rem hwm hp hh hz
    (fun i => WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit (i * s1))
    (fun i => wl_loopInv_frame (i * s1))
    (wl_inv_congr (P := fun k =>
      WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit k m.workMem)
      (Nat.zero_mul s1).symm hI0)
    (fun i wm' om' rem' hi hIi hwm' hsc =>
      wl_block_good EB0 drv x hcf0 Cinit hBnd hhpCap hj hj_le hj_m i (hi.trans hblk_lt)
        ((Nat.mul_le_mul_right s1 hi).trans (hjeq ▸ Nat.le_add_right (blk * s1) r))
        wm' om' rem' hwm' hIi hsc)
    (fun m1 r1 rem1 hp1 hh1 hz1 hwm1 hIb hsc1 hpc1 => ?_) hrem hpc
  let cs := List.replicate s1 stepCost
  have hsum : cs.sum = s1 * stepCost := by simp [cs]
  refine wiring_hReject_mSeqList_at hw2 ss cs r
    (fun i => WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit (blk * s1 + i))
    m1 r1 rem1 (by simp [ss, cs, s1, wl_loopBodyList_length])
    (by simpa [ss, s1, wl_loopBodyList_length] using hr_lt)
    hss_sl hwm1 hp1 hh1 hz1 hIb (by rw [hsum]; exact hsc1) hpc1
    (fun i hi wm' om' rem' hwm' hIi hci => by
      have hi_s1 : i < s1 := hi.trans hr_lt
      have hgd : cs.getD i 0 = stepCost := by
        simp [cs, List.getD_eq_getElem?_getD, hi_s1]
      rw [hgd] at hci ⊢
      obtain ⟨wm2, rem2, hev2, hr2, _, _, hI2⟩ :=
        wl_one_step_good EB0 drv x hcf0 Cinit hBnd hhpCap blk i hblk_lt hi_s1 wm' om' rem'
          hwm' hIi (fun hk hsh hmk => wl_step_good_zero D hj hk hsh (leBitsExtend x) N
            (lt_of_lt_of_eq (Nat.add_lt_add_left hi (blk * s1)) hjeq) hj_le hj_m hmk) hci
      exact ⟨wm2, rem2, hev2, hr2, hI2⟩)
    (fun m2 r2 rem2 hp2 hh2 hz2 hwm2 hIr hcr hpc2 => by
      have hgd : cs.getD r 0 = stepCost := by
        simp [cs, List.getD_eq_getElem?_getD, hr_lt]
      rw [hgd] at hcr
      refine wl_one_step_rej EB0 drv x hcf0 Cinit hBnd hhpCap blk r hblk_lt hr_lt
        m2 r2 rem2 hp2 hh2 hz2 hwm2 hIr (fun hk hsh hmk => ?_) hcr hpc2
      have haux : ∀ (q : ℕ) (_ : q = j) (hq : CanonHistory τ q 0 cf0 hcf0 b0)
          (hshq : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * s1) q
            (hq.terminal τ).1),
          D.histMatchesTape hq (leBitsExtend x) 0 →
          ¬ (D.histUsedBits hq + D.stepBits q (hq.terminal τ).1 hshq (hq.terminal τ).2 ≤ N ∧
            D.stepGood q (hq.terminal τ).1 hshq (hq.terminal τ).2
              (leBitsSlice (leBitsExtend x) (D.histUsedBits hq)
                (D.stepBits q (hq.terminal τ).1 hshq (hq.terminal τ).2))) := by
        rintro _ rfl hq hshq hmq
        have heq := D.histMatchesTape_unique hmq hj_m
        subst heq
        exact wl_step_bad_zero D (hq.terminal_shape τ) hshq (leBitsExtend x) _ N hbad
      exact haux (blk * s1 + r) hjeq hk hsh hmk)

end WiringLoopProof

section WiringAssembly

/-! ### 4. Terminal emission bounds and `wiring_compMemStmtData_of_drivers` -/

private lemma wl_finRange_map_sum : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (wl_finRange_map_sum fun i => f i.succ)

private lemma wl_term_cost_le {w numPos remC l tblLen nLib sumG sumNIn sumJbLen sumOps sumArgs
    np0 RA N tw sOps mA hdrK K_ops vK : ℕ}
    (hl_w : l < w) (hnp : numPos ≤ np0) (hrc : remC ≤ N) (htw_N : tw ≤ N)
    (htbl : tblLen = 48 * vK * (8 + l))
    (hnin : sumNIn ≤ 2 * tw)
    (hops : sumOps ≤ sOps) (hargs : sumArgs ≤ sOps * mA)
    (hsOps : sOps ≤ K_ops * (np0 + RA) * (w + 1))
    (hjb : sumJbLen ≤ np0 * (hdrK * (l + 1)) + 4 * tw + sOps * ((4 + 2 * mA) * (l + 1))) :
    termEmitCost w numPos 64 remC l tblLen nLib sumG sumNIn sumJbLen sumOps sumArgs ≤
      (40600 + (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) + 1000 +
        580 * (hdrK + 4 + K_ops * (4 + 2 * mA)) + 3100 * (2 + K_ops * (1 + mA))) *
        (np0 + RA + N + 1) * (w + 1) ^ 2 := by
  let S := np0 + RA + N + 1
  let W1 := w + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hW1 : 1 ≤ W1 := Nat.succ_pos w
  have hW_sq : W1 ≤ W1 ^ 2 := by rw [sq]; exact Nat.le_mul_self W1
  have h1_sq : 1 ≤ W1 ^ 2 := Nat.one_le_pow _ _ hW1
  have hl1 : l + 1 ≤ W1 := by dsimp only [W1]; omega
  have hnp_S : np0 ≤ S := by dsimp only [S]; omega
  have hN_S : N ≤ S := by dsimp only [S]; omega
  have hnpRA_S : np0 + RA ≤ S := by dsimp only [S]; omega
  have hsOps_S : sOps ≤ K_ops * S * W1 :=
    hsOps.trans (Nat.mul_le_mul_right W1 (Nat.mul_le_mul_left K_ops hnpRA_S))
  have hfac : 100 * w + 1500 * l + 1500 ≤ 3100 * W1 := by dsimp only [W1]; omega
  have ht1 : termEmitRejectCost w (numPos * 64) remC + 600 ≤ 40600 * S * W1 ^ 2 := by
    dsimp only [termEmitRejectCost, termEmitPrefixCost, termEmitValidateCost]
    have ha : 66 * w + 500 + 550 * (numPos * 64) + (600 + 300 * remC) + 600 ≤
        40600 * S * W1 := by
      have h66 : 66 * w ≤ 66 * S * W1 := by
        calc 66 * w ≤ 66 * 1 * W1 := by dsimp only [W1]; omega
          _ ≤ 66 * S * W1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS1)
      have hrest : 500 + 550 * (numPos * 64) + (600 + 300 * remC) + 600 ≤ 40000 * S := by
        dsimp only [S]; omega
      have hrestW : 40000 * S ≤ 40000 * S * W1 := Nat.le_mul_of_pos_right _ hW1
      have hsum : 66 * S * W1 + 40000 * S * W1 ≤ 40600 * S * W1 := by
        rw [show 66 * S * W1 + 40000 * S * W1 = 40066 * (S * W1) by ring,
          show 40600 * S * W1 = 40600 * (S * W1) by ring]
        exact Nat.mul_le_mul_right _ (by decide)
      have hre : 66 * w + 500 + 550 * (numPos * 64) + (600 + 300 * remC) + 600 =
          66 * w + (500 + 550 * (numPos * 64) + (600 + 300 * remC) + 600) := by ring
      rw [hre]
      exact (Nat.add_le_add h66 (hrest.trans hrestW)).trans hsum
    exact ha.trans (Nat.mul_le_mul_left _ hW_sq)
  have ht2 : numPos * (4700 + 700 * w + 64 * (350 * w + 3200) + 260 * tblLen +
      (100 * w + 1500 * l + 1500) * (2 + nLib + sumG)) ≤
      (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * S * W1 ^ 2 := by
    have ha : 4700 + 700 * w + 64 * (350 * w + 3200) ≤ 210000 * W1 := by
      have he : 4700 + 700 * w + 64 * (350 * w + 3200) = 23100 * w + 209500 := by ring
      have hr : 210000 * W1 = 210000 * w + 210000 := by dsimp only [W1]; ring
      rw [he, hr]
      exact Nat.add_le_add (Nat.mul_le_mul_right w (by decide)) (by decide)
    have hb : 260 * tblLen ≤ 112320 * vK * W1 := by
      rw [htbl]
      calc 260 * (48 * vK * (8 + l)) ≤ 260 * (48 * vK * (9 * W1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [W1]; omega))
        _ = 112320 * vK * W1 := by ring
    have hc : (100 * w + 1500 * l + 1500) * (2 + nLib + sumG) ≤
        3100 * (2 + nLib + sumG) * W1 := by
      calc _ ≤ (3100 * W1) * (2 + nLib + sumG) := Nat.mul_le_mul_right _ hfac
        _ = _ := by ring
    have hin : 4700 + 700 * w + 64 * (350 * w + 3200) + 260 * tblLen +
        (100 * w + 1500 * l + 1500) * (2 + nLib + sumG) ≤
        (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * W1 := by
      have heq : (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * W1 =
          210000 * W1 + 112320 * vK * W1 + 3100 * (2 + nLib + sumG) * W1 := by ring
      rw [heq]; exact Nat.add_le_add (Nat.add_le_add ha hb) hc
    calc _ ≤ S * ((210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * W1) :=
          Nat.mul_le_mul (hnp.trans hnp_S) hin
      _ = (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * S * W1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hW_sq
  have ht3 : 500 * sumNIn ≤ 1000 * S * W1 ^ 2 :=
    (show 500 * sumNIn ≤ 1000 * S by omega).trans (Nat.le_mul_of_pos_right _ h1_sq)
  have ht4 : 580 * sumJbLen ≤ 580 * (hdrK + 4 + K_ops * (4 + 2 * mA)) * S * W1 ^ 2 := by
    have hja : np0 * (hdrK * (l + 1)) ≤ hdrK * S * W1 ^ 2 := by
      calc _ ≤ S * (hdrK * W1) := Nat.mul_le_mul hnp_S (Nat.mul_le_mul_left _ hl1)
        _ = hdrK * S * W1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hW_sq
    have hjb' : 4 * tw ≤ 4 * S * W1 ^ 2 :=
      (show 4 * tw ≤ 4 * S by omega).trans (Nat.le_mul_of_pos_right _ h1_sq)
    have hjc : sOps * ((4 + 2 * mA) * (l + 1)) ≤ K_ops * (4 + 2 * mA) * S * W1 ^ 2 := by
      calc _ ≤ (K_ops * S * W1) * ((4 + 2 * mA) * W1) :=
            Nat.mul_le_mul hsOps_S (Nat.mul_le_mul_left _ hl1)
        _ = _ := by ring
    have hjs : sumJbLen ≤ (hdrK + 4 + K_ops * (4 + 2 * mA)) * S * W1 ^ 2 := by
      refine hjb.trans ?_
      have heq : (hdrK + 4 + K_ops * (4 + 2 * mA)) * S * W1 ^ 2 =
          hdrK * S * W1 ^ 2 + 4 * S * W1 ^ 2 + K_ops * (4 + 2 * mA) * S * W1 ^ 2 := by ring
      rw [heq]; exact Nat.add_le_add (Nat.add_le_add hja hjb') hjc
    calc 580 * sumJbLen ≤ 580 * ((hdrK + 4 + K_ops * (4 + 2 * mA)) * S * W1 ^ 2) :=
          Nat.mul_le_mul_left 580 hjs
      _ = _ := by ring
  have ht5 : (100 * w + 1500 * l + 1500) * (sumNIn + sumOps + sumArgs) ≤
      3100 * (2 + K_ops * (1 + mA)) * S * W1 ^ 2 := by
    have ha : sumNIn ≤ 2 * S * W1 :=
      (show sumNIn ≤ 2 * S by omega).trans (Nat.le_mul_of_pos_right _ hW1)
    have hb : sumOps + sumArgs ≤ K_ops * (1 + mA) * S * W1 := by
      calc sumOps + sumArgs ≤ sOps + sOps * mA := Nat.add_le_add hops hargs
        _ = sOps * (1 + mA) := by ring
        _ ≤ (K_ops * S * W1) * (1 + mA) := Nat.mul_le_mul_right _ hsOps_S
        _ = _ := by ring
    have hsm : sumNIn + sumOps + sumArgs ≤ (2 + K_ops * (1 + mA)) * S * W1 := by
      rw [Nat.add_assoc, show (2 + K_ops * (1 + mA)) * S * W1 =
        2 * S * W1 + K_ops * (1 + mA) * S * W1 by ring]
      exact Nat.add_le_add ha hb
    calc _ ≤ (3100 * W1) * ((2 + K_ops * (1 + mA)) * S * W1) := Nat.mul_le_mul hfac hsm
      _ = _ := by ring
  dsimp only [termEmitCost]
  have hrhs : (40600 + (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) + 1000 +
      580 * (hdrK + 4 + K_ops * (4 + 2 * mA)) + 3100 * (2 + K_ops * (1 + mA))) * S * W1 ^ 2 =
      40600 * S * W1 ^ 2 +
      (210000 + 112320 * vK + 3100 * (2 + nLib + sumG)) * S * W1 ^ 2 +
      1000 * S * W1 ^ 2 +
      580 * (hdrK + 4 + K_ops * (4 + 2 * mA)) * S * W1 ^ 2 +
      3100 * (2 + K_ops * (1 + mA)) * S * W1 ^ 2 := by ring
  rw [hrhs]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4) ht5

private structure WlTermOK (EB0 : ExplicitLaneSymBlockParams)
    (w R A u16 kQ np0 N tw Wmax : ℕ)
    (cfT : CanonCfg) (bT : cfT.G.Arc → ℕ) {FT : LaneFactors cfT.G bT}
    (Cterm : CanonSymFactors (laneCanonSlots cfT.G bT) (laneToFG FT)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib)) : Prop where
  hd64 : cfT.G.d = 64
  hnp : cfT.nX * 2 ^ cfT.G.L ≤ np0
  htw : wiringTermBits cfT bT ≤ tw
  hnumIn : ∀ pos, (Cterm.p pos).numIn ≤ 128 * Wmax
  hlen : ∀ pos, symTotalLen (Cterm.p pos) kQ ≤ kQ
  hwork : ∀ pos, symWorkCells (Cterm.p pos) kQ ≤ kQ
  hcnt : ∀ pos, (Cterm.p pos).maxCount ≤ kQ
  htot : (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
    (1 + w + symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ)) + u16 / 2 < R * (u16 - u16 / 2)
  hcost : ∀ remC ≤ N,
    let lib := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib
    termEmitCost w (cfT.nX * 2 ^ cfT.G.L) cfT.G.d remC (Nat.clog 2 (kQ + 2))
      (symTableBits kQ).length lib.length (termEmitLibGates lib)
      (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), (Cterm.p (canonPosEquiv cfT i)).numIn)
      (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ)
      (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), (Cterm.p (canonPosEquiv cfT i)).ops.length)
      (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), termEmitProgArgs (Cterm.p (canonPosEquiv cfT i))) ≤
      wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2

private lemma wl_term_bounds (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    (hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C)
    (Lfin : ℕ) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u16 := 2 ^ diagSchedEU p M / 16; let kQ := natRoot200 M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let tw := wiringTermWidthCap EB0 t np0 (diagSchedB0 M)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ {cf0 : CanonCfg} (hG : cf0.G.d = 64 ∧ cf0.G.L = Lfin + t * B.toLaneBlockParams.b₀)
      (_hnp0 : cf0.G.numPos = np0)
      {b0 : cf0.G.Arc → ℕ} (_hW0 : ∀ f, b0 f ≤ 2 ^ eB)
      (F0 : LaneFactors cf0.G b0)
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) (B.combLibOf initLib))
      (_hSum0 : ∑ v : cf0.G.Pos, (Cinit.p v).ops.length ≤ iOps)
      (_hMax0 : ∀ v, (Cinit.p v).ops.length ≤ 2 * eB + 2 + 2 ^ eB)
      (_hArgs0 : ∀ v, ∀ op ∈ (Cinit.p v).ops, op.argsLen ≤ 3)
      (_hHid0 : ∀ v, (Cinit.p v).numIn + (Cinit.p v).numHid ≤ 384 * 2 ^ eB + eB * 2 ^ eB)
      (_hCnt0 : ∀ v, (Cinit.p v).maxCount ≤ 2 ^ eB)
      (h : CanonHistory τ (t * (EB0.s₀ + 1)) 0 cf0
        (canonChain_shape0 B.s₀ B.kD t Lfin cf0 hG) b0),
      D.histUsedBits h + wiringTermBits (h.terminal τ).1 (h.terminal τ).2 ≤ N ∧
      WlTermOK EB0 w R A u16 kQ np0 N tw Wmax (h.terminal τ).1 (h.terminal τ).2
        (h.symFactors τ σ Cinit) := by
  intro B p t w eB eH A R u16 kQ np0 tw N Wmax iOps τ D σ
    cf0 hG hnp0 b0 hW0 F0 Cinit hSum0 hMax0 hArgs0 hHid0 hCnt0 h
  have hcomp := canonWChainPtw_compression B rfl rfl initLib initLib_trieOK 2
    wiring_initLib_eq2 initLib_wires_le t Lfin cf0 hG b0 hW0 F0 Cinit
    hSum0 hMax0 hArgs0 hHid0 hCnt0
  have hlibW := hcomp.2.2.2.1
  obtain ⟨hd64, _, _, htwR, _, hOps, hOpsPtw, hArgsT, hIn, hHidT, hCntT⟩ :=
    hcomp.2.2.2.2.2 h
  let cfT := (h.terminal τ).1
  let bT := (h.terminal τ).2
  let Cterm := h.symFactors τ σ Cinit
  have hnpT : cfT.nX * 2 ^ cfT.G.L ≤ np0 := by
    rw [← canonCfg_numPos cfT, ← hnp0]; exact wiring_hist_numPos_le τ h
  have htw_le : wiringTermBits cfT bT ≤ tw := by
    rw [wiringTermBits_eq_sum]
    refine Nat.le_floor (htwR.trans ?_)
    rw [hnp0]
    have hsq : Real.sqrt (4 * B.toLaneBlockParams.Eblk /
        (1 - 4 / (B.toLaneBlockParams.κblk : ℝ) ^ 2)) ≤ (wiringTermWidthConst EB0 : ℝ) :=
      Nat.le_ceil _
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t * (np0 : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) t) (Nat.cast_nonneg np0)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hnn
  have hused_le : D.histUsedBits h ≤
      t * (EB0.s₀ + 1) * (wiringStepBitsConst EB0 * (2 * w) * np0) := by
    have hWb0 : maxWidth b0 ≤ 2 ^ eB := (maxWidth_le_iff b0 _).2 hW0
    have h1 := wiring_histUsedBits_le EB0 t Lfin (w - 2) (w - 2) Wmax hb.hbits_fit
      (t * (EB0.s₀ + 1)) 0 cf0 _ b0 h
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hWb0 1)).trans (Nat.le_succ Wmax))
    rw [hnp0] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right np0
      (Nat.mul_le_mul_left _ (by omega))))
  have hOps' : ∑ pos : cfT.G.Pos, (Cterm.p pos).ops.length ≤ wiringSumOpsCap EB0 t np0 iOps := by
    rw [hnp0] at hOps; exact hOps
  have hsum_jb := wiring_sum_symTotalLen_le cfT bT Cterm kQ (wiringMaxArgs EB0) hArgsT
  let l := Nat.clog 2 (kQ + 2)
  let sOps := wiringSumOpsCap EB0 t np0 iOps
  have hsum_b : ∑ f : cfT.G.Arc, bT f ≤ tw := by rwa [← wiringTermBits_eq_sum]
  have hsum_jb_le : ∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
        symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ ≤
      np0 * (wiringHdrConst EB0 * (l + 1)) + 4 * tw +
        sOps * ((4 + 2 * wiringMaxArgs EB0) * (l + 1)) :=
    hsum_jb.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ hnpT) (Nat.mul_le_mul_left 4 hsum_b))
      (Nat.mul_le_mul_right _ hOps'))
  have sc := bridgeSchedScalars_of_bounds hb.hs
  have htot : (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
      (1 + w + symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ)) + u16 / 2 <
      R * (u16 - u16 / 2) := by
    have hsp : (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
        (1 + w + symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ)) =
        (cfT.nX * 2 ^ cfT.G.L) * (1 + w) +
          ∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ := by
      simp [Finset.sum_add_distrib]
    have hle : (cfT.nX * 2 ^ cfT.G.L) * (1 + w) +
        (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L), symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ) ≤
        np0 * (1 + w + wiringHdrConst EB0 * (l + 1)) + 4 * tw +
          sOps * ((4 + 2 * wiringMaxArgs EB0) * (l + 1)) := by
      have h1 := Nat.add_le_add (Nat.mul_le_mul_right (1 + w) hnpT) hsum_jb_le
      have heq : np0 * (1 + w) + (np0 * (wiringHdrConst EB0 * (l + 1)) + 4 * tw +
          sOps * ((4 + 2 * wiringMaxArgs EB0) * (l + 1))) =
          np0 * (1 + w + wiringHdrConst EB0 * (l + 1)) + 4 * tw +
          sOps * ((4 + 2 * wiringMaxArgs EB0) * (l + 1)) := by ring
      exact h1.trans_eq heq
    have hbt := hb.hjb_tot
    dsimp only at hbt
    rw [sc.hR_eq] at hbt
    rw [hsp]
    exact lt_of_le_of_lt (Nat.add_le_add_right hle _) hbt
  refine ⟨Nat.add_le_add hused_le htw_le, hd64, hnpT, htw_le, hIn, ?_, ?_, ?_,
    htot, ?_⟩
  · intro pos
    refine (wiring_symTotalLen_le (Cterm.p pos) kQ (Cterm.lib_eq pos) (Cterm.trie_eq pos)
      (hArgsT pos)).trans ?_
    exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hIn pos)) _)
      (Nat.mul_le_mul_right _ (hOpsPtw pos))).trans hb.hqk_len
  · intro pos
    refine (wiring_symWorkCells_le (Cterm.p pos) kQ (fun c hc =>
      hlibW c (Cterm.lib_eq pos ▸ hc))).trans ?_
    exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hIn pos)) _)
        (Nat.mul_le_mul_left 2 (hHidT pos))) _) _).trans hb.hqk_work
  · intro pos; exact (hCntT pos).trans hb.hqk_cnt
  · intro remC hrc
    dsimp only
    have hd64' : (h.terminal τ).1.G.d = 64 := hd64
    rw [hd64', wiring_termEmitLibGates_eq]
    have hsum_ops_eq : (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
        (Cterm.p (canonPosEquiv cfT i)).ops.length) =
        ∑ pos : cfT.G.Pos, (Cterm.p pos).ops.length :=
      Fintype.sum_equiv (canonPosEquiv cfT) _ _ fun _ => rfl
    have hsum_args : (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
        termEmitProgArgs (Cterm.p (canonPosEquiv cfT i))) ≤ sOps * wiringMaxArgs EB0 := by
      calc _ ≤ ∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
              (Cterm.p (canonPosEquiv cfT i)).ops.length * wiringMaxArgs EB0 :=
            Finset.sum_le_sum fun i _ => wiring_termEmitProgArgs_le _ (hArgsT _)
        _ = (∑ i : Fin (cfT.nX * 2 ^ cfT.G.L),
              (Cterm.p (canonPosEquiv cfT i)).ops.length) * wiringMaxArgs EB0 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ sOps * wiringMaxArgs EB0 :=
            Nat.mul_le_mul_right _ (hsum_ops_eq.le.trans hOps')
    have hsOps_le := wiring_sumOpsCap_le EB0 (n := M / 2) (numGates := C.numGates)
      (eBeta := eB) (eHigh := eH) (A := A) (w := w) (t := t)
      Nat.one_le_two_pow hb.ht_le_w hb.heBeta_le_w
    exact wl_term_cost_le hb.hl_w hnpT hrc (Nat.le_add_left tw _)
      (symTableBits_length kQ)
      (by rw [wiring_sum_numIn_eq]; exact Nat.mul_le_mul_left 2 hsum_b)
      (hsum_ops_eq.le.trans hOps') hsum_args hsOps_le hsum_jb_le

private lemma wl_termAssign_congr {G : LaneBaseGraph} {numA : ℕ}
    {cA₁ cA₂ : Fin numA ≃ G.Arc} (heq : cA₁ = cA₂) (b : G.Arc → ℕ)
    (s₁ : Fin (∑ e, b (cA₁ e)) → Bool) (s₂ : Fin (∑ e, b (cA₂ e)) → Bool)
    (hs : ∀ (j : ℕ) (h1 : j < ∑ e, b (cA₁ e)) (h2 : j < ∑ e, b (cA₂ e)),
      s₁ ⟨j, h1⟩ = s₂ ⟨j, h2⟩) :
    termAssignEquiv cA₁ b s₁ = termAssignEquiv cA₂ b s₂ := by
  subst heq
  congr 1; funext ⟨j, hj⟩; exact hs j hj hj

private lemma wl_term_good (EB0 : ExplicitLaneSymBlockParams)
    {w R A u u16 kQ N tblDc0 np0 tw Wmax used rem : ℕ} {Dc : ℕ → ℕ}
    {x : Fin N → Bool} {wm : ℕ → ℕ}
    {cfT : CanonCfg} {bT : cfT.G.Arc → ℕ} {FT : LaneFactors cfT.G bT}
    {Cterm : CanonSymFactors (laneCanonSlots cfT.G bT) (laneToFG FT)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib)}
    (hT : WlTermOK EB0 w R A u16 kQ np0 N tw Wmax cfT bT Cterm)
    (hu16 : u16 = u / 16) (hR4 : 4 ≤ R) (hRu16 : R * (u16 + 1) < 2 ^ w)
    (hl_w : Nat.clog 2 (kQ + 2) < w) (hv_w : vSymTM < 2 ^ w)
    (hjb_u : 1 + w + kQ ≤ u16 / 2)
    (hDc_fit : tblDc0 + (symTableBits kQ).length ≤ R * A) (hRA_w : R * A < 2 ^ w)
    (hDc_bits : ∀ m < (symTableBits kQ).length,
      Dc (tblDc0 + m) = if (symTableBits kQ).getD m false then 1 else 0)
    (hwm : ∀ a, wm a < 2 ^ w) (hP : WiringPersistentOK EB0 N tblDc0 w x wm)
    (hcp : wm dvChoicePtr = 300 + used)
    (hS : SymGraphMem wm cfT bT Cterm (wiringHpLo EB0 N))
    (hused_fit : used + wiringTermBits cfT bT ≤ N)
    (hpad : ∀ i : Fin N, used + wiringTermBits cfT bT ≤ i.val → x i = false)
    (hhp_w : wm dvHeap + termEmitHeapSz (cfT.nX * 2 ^ cfT.G.L) cfT.G.d (128 * Wmax) kQ < 2 ^ w)
    (hrem : wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2 ≤ rem) :
    let lib := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib
    let assign := termAssignEquiv (canonArcEquivAny cfT) bT
      (leBitsSlice (leBitsExtend x) used (wiringTermBits cfT bT))
    let jobs := (List.finRange (cfT.nX * 2 ^ cfT.G.L)).map fun i =>
      bridgeSymJobBits Cterm kQ (canonPosEquiv cfT i) assign (fun _ => 0)
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hTermEmit w R u16 kQ lib.length) wm (fun _ => 0) rem =
        some (wm', om', rem') ∧
      rem - wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2 ≤ rem' ∧
      (∀ jb ∈ jobs, jb.length ≤ kQ ∧ jb.length < 2 ^ w ∧ 1 + w + jb.length ≤ u16 / 2) ∧
      ((jobs.map fun jb => 1 + w + jb.length).sum + u16 / 2 < R * (u16 - u16 / 2) ∨ jobs = []) ∧
      (∀ i : Fin R, ∀ j < u16,
        om' (i.val + R * j) = if (packJobs w u16 jobs).2.2 i.val j then 1 else 0) := by
  intro lib assign jobs
  have hd_pos : 0 < cfT.G.d := by rw [hT.hd64]; decide
  have hcA_eq := canonArcEquivAny_eq cfT hd_pos
  have hT_eq : (∑ e : Fin (cfT.nX * 2 ^ cfT.G.L * cfT.G.d), bT (canonArcEquiv cfT hd_pos e)) =
      wiringTermBits cfT bT := by
    dsimp only [wiringTermBits]; rw [hcA_eq]
  have h2u16 : 2 * u16 < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.le_succ u16)) hRu16
  have hlib_lo : 300 + N + (flatLibWords lib (300 + N)).length ≤ wiringHpLo EB0 N := by
    rw [flatLibWords_length_eq]
    have h1 : (flatLibWords lib 0).length ≤
        diagStaticSize (bridge_normalizeExplicitParams EB0) := by
      dsimp only [diagStaticSize, diagLibWords, lib]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
    exact (Nat.add_le_add_left h1 (300 + N)).trans (Nat.le_add_right _ _)
  have hass : termAssignEquiv (canonArcEquiv cfT hd_pos) bT
      (fun j => decide (wm (300 + used + j.val) = 1)) = assign := by
    refine wl_termAssign_congr hcA_eq.symm bT _ _ fun j h1 _ => ?_
    have hjN : used + j < N := by rw [hT_eq] at h1; omega
    have hm := hP.tape ⟨used + j, hjN⟩
    rw [show 300 + used + j = 300 + (used + j) by omega, hm]
    dsimp only [leBitsSlice]
    rw [leBitsExtend_of_lt x hjN]
    cases x ⟨used + j, hjN⟩ <;> rfl
  have hpack_fit := termEmit_packJobs_fit_of_symTotalLen (w := w) (u16 := u16) (R := R)
    (kQ := kQ) (by omega) cfT Cterm
    (termAssignEquiv (canonArcEquiv cfT hd_pos) bT
      (fun j => decide (wm (300 + used + j.val) = 1)))
    (fun _ _ => 0) (fun pos => (Nat.add_le_add_left (hT.hlen pos) _).trans hjb_u)
    (Or.inl hT.htot)
  have hcost_le := hT.hcost (300 + N - (300 + used)) (by omega)
  obtain ⟨wm', om', rem', opsArg0, hev, hr', _, _, hom'⟩ :=
    evalMemStmt_hTermEmit (R := R) (A := A) (u := u) (Dc := Dc) (om := fun _ => 0)
      hd_pos hu16 h2u16 hRu16
      (by omega) hl_w hv_w hDc_fit (lt_of_le_of_lt hDc_fit hRA_w) hDc_bits hwm rfl hcp hP.hCE
      hP.hTblDc0 hP.hLibOff (by omega) le_rfl hlib_lo hS hP.stat.combLibOK
      (fun i h1 h2 => wiringTapeMem_lt_two hP.tape (by omega) h2)
      (by rw [hT_eq]; omega)
      (fun i h1 h2 => by
        rw [hT_eq] at h1
        have hm := hP.tape ⟨i - 300, by omega⟩
        rw [show 300 + (i - 300) = i by omega, hpad ⟨i - 300, by omega⟩ (by dsimp; omega)] at hm
        exact hm)
      (fun _ _ _ _ => rfl) hT.hnumIn hT.hlen hhp_w
      (fun pos => ((Nat.add_le_add_left (hT.hlen pos) _).trans hjb_u).trans (Nat.div_le_self _ 2))
      hpack_fit (hcost_le.trans hrem)
  have hjobs_eq : ((List.finRange (cfT.nX * 2 ^ cfT.G.L)).map fun i =>
      bridgeSymJobBits Cterm kQ (canonPosEquiv cfT i)
        (termAssignEquiv (canonArcEquiv cfT hd_pos) bT
          (fun j => decide (wm (300 + used + j.val) = 1)))
        (opsArg0 (canonPosEquiv cfT i))) = jobs := by
    rw [hass]
    exact List.map_congr_left fun i _ => bridgeSymJobBits_congr_opsArg0 _ _ _ _ _ _
  refine ⟨wm', om', rem', hev, (Nat.sub_le_sub_left hcost_le rem).trans hr', ?_, Or.inl ?_,
    fun i j hj => ?_⟩
  · intro jb hjm
    rcases List.mem_map.mp hjm with ⟨i, _, rfl⟩
    rw [bridgeSymJobBits_length]
    have hl := hT.hlen (canonPosEquiv cfT i)
    exact ⟨hl, by omega, by omega⟩
  · dsimp only [jobs]
    rw [List.map_map]
    have hf : ((fun jb : List Bool => 1 + w + jb.length) ∘ fun i =>
        bridgeSymJobBits Cterm kQ (canonPosEquiv cfT i) assign (fun _ => 0)) =
        fun i => 1 + w + symTotalLen (Cterm.p (canonPosEquiv cfT i)) kQ := by
      funext i; simp only [Function.comp_apply, bridgeSymJobBits_length]
    rw [hf, wl_finRange_map_sum]
    exact hT.htot
  · rw [← hjobs_eq]; exact hom' i.val i.isLt j hj

private lemma wl_term_bad (EB0 : ExplicitLaneSymBlockParams)
    {w R A u u16 kQ N tblDc0 np0 tw Wmax used : ℕ} {Dc : ℕ → ℕ}
    {x : Fin N → Bool}
    {cfT : CanonCfg} {bT : cfT.G.Arc → ℕ} {FT : LaneFactors cfT.G bT}
    {Cterm : CanonSymFactors (laneCanonSlots cfT.G bT) (laneToFG FT)
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib)}
    (hT : WlTermOK EB0 w R A u16 kQ np0 N tw Wmax cfT bT Cterm)
    (m : SeqMachine) (rk rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0) (hP : WiringPersistentOK EB0 N tblDc0 w x m.workMem)
    (hcp : m.workMem dvChoicePtr = 300 + used) (hused_le : used ≤ N)
    (hS : SymGraphMem m.workMem cfT bT Cterm (wiringHpLo EB0 N))
    (hhp_w : m.workMem dvHeap + cfT.nX * 2 ^ cfT.G.L * cfT.G.d < 2 ^ w)
    (hN_w : N < 2 ^ w) (htw_N : tw ≤ N)
    (hnot : ¬ (used + wiringTermBits cfT bT ≤ N ∧
      ∀ i : Fin N, used + wiringTermBits cfT bT ≤ i.val → x i = false))
    (hrem : wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2 ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hTermEmit w R u16 kQ
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib).length
      )).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w (hTermEmit w R u16 kQ
      ((bridge_normalizeExplicitParams EB0).toLaneSymBlockParams.combLibOf initLib).length))
      m rk rem = none := by
  have hd_pos : 0 < cfT.G.d := by rw [hT.hd64]; decide
  have hT_eq : (∑ e : Fin (cfT.nX * 2 ^ cfT.G.L * cfT.G.d), bT (canonArcEquiv cfT hd_pos e)) =
      wiringTermBits cfT bT := by
    dsimp only [wiringTermBits]; rw [canonArcEquivAny_eq cfT hd_pos]
  have hce_lo : 300 + N ≤ wiringHpLo EB0 N := by dsimp [wiringHpLo, diagStaticEnd]; omega
  have hrc_le : termEmitRejectCost w (cfT.nX * 2 ^ cfT.G.L * cfT.G.d)
      (300 + N - (300 + used)) ≤ rem :=
    (termEmitRejectCost_le_termEmitCost _ _ _ _ _ _ _ _ _ _ _ _).trans
      ((hT.hcost (300 + N - (300 + used)) (by omega)).trans hrem)
  refine evalRStmt_hTermEmit_reject w R u16 kQ _ hd_pos m rk rem hwm hp hh hz rfl hcp hP.hCE
    (by omega) (by omega) hce_lo hS hhp_w
    (by rw [hT_eq]; exact lt_of_le_of_lt (hT.htw.trans htw_N) hN_w) ?_ hrc_le hpc
  rintro ⟨hfit, hzr⟩
  rw [hT_eq] at hfit hzr
  refine hnot ⟨by omega, fun i hi => ?_⟩
  have hz0 := hzr (300 + i.val) (by omega) (by have := i.isLt; omega)
  rw [hP.tape i] at hz0
  cases hxi : x i
  · rfl
  · simp [hxi] at hz0

private lemma wl_init_wm_lt {w N : ℕ} (hw12 : 12 ≤ w) (x : Fin N → Bool) (a : ℕ) :
    (if h : 300 ≤ a ∧ a < 300 + N then if x ⟨a - 300, by omega⟩ then 1 else 0 else 0) < 2 ^ w := by
  have h2 : 2 ≤ 2 ^ w :=
    (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ w)
  split_ifs <;> omega

private lemma wl_heap_all_lt {N stSz eqSz iH lH tH cap B : ℕ}
    (hfit : (stSz + eqSz) + iH + lH + tH ≤ cap) (hcap : 300 + N + cap < B) :
    (300 + N + stSz + eqSz) + iH + lH + tH < B := by omega

private lemma wl_work_all_le {N c1 c2 c3 cap S : ℕ}
    (hfit : c1 + c2 + c3 ≤ cap) (hcap : 48 + 42 * N + cap + 6 ≤ S) :
    48 + 42 * N + (c1 + c2 + c3) + 6 ≤ S := by omega

private lemma wl_vals_tup_lt {n nG ow eB eH eu A L w B0 R u t t0 c0 N RA B : ℕ}
    (hnC : n + nG + 1 < B) (how : ow < n + nG) (hLsum : eB + eH + eu = L)
    (hLw : L < w - 1) (hww : w < B) (htw : t < B) (hB0R : B0 ≤ R)
    (hRn : R ≤ n) (hAn : A ≤ n) (hun : u ≤ n)
    (ht0 : t0 ≤ c0) (hc0 : c0 + (3 + 6 * nG) ≤ RA) (hRA : RA < B) (h3N : 300 + N < B) :
    n < B ∧ nG < B ∧ ow < B ∧ eB < B ∧ eu < B ∧ A < B ∧ L < B ∧ w < B ∧
    B0 < B ∧ R < B ∧ u < B ∧ u / 16 < B ∧ t < B ∧ t0 < B ∧ c0 < B ∧ 300 + N < B := by
  omega

private lemma wl_vals_mem_lt {n nG ow eB eu A L w B0 R u u16 t t0 c0 N B : ℕ}
    (hv : n < B ∧ nG < B ∧ ow < B ∧ eB < B ∧ eu < B ∧ A < B ∧ L < B ∧ w < B ∧
      B0 < B ∧ R < B ∧ u < B ∧ u16 < B ∧ t < B ∧ t0 < B ∧ c0 < B ∧ 300 + N < B) :
    ∀ q ∈ wiringInitScalars n nG ow eB eu A L w B0 R u t0 c0 N, q.2 < B := by
  rcases hv with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, _, a14, a15, a16⟩
  intro q hq
  simp only [wiringInitScalars, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> dsimp only <;> omega

private lemma wl_term_hp_le {n nG eH np0 numPos Wmax kQ : ℕ}
    (hnp0 : np0 = (n + 3 * nG + 2) * 2 * 2 ^ eH)
    (hnp : numPos ≤ np0) (hWk : Wmax ≤ kQ) (hkn : kQ ≤ n) :
    termEmitHeapSz numPos 64 (128 * Wmax) kQ ≤ 200 * np0 := by
  have hn_np : n ≤ np0 := by
    rw [hnp0]
    exact (show n ≤ (n + 3 * nG + 2) * 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos eH))
  dsimp only [termEmitHeapSz]; omega

private lemma wl_rem_chain {ov c1 c2 c3 S : ℕ} (h : ov + (c1 + c2 + c3) + 6 ≤ S) :
    ov ≤ S ∧ c1 ≤ S - ov ∧
    (∀ r1, S - ov - c1 ≤ r1 → c2 ≤ r1 ∧
      ∀ r2, r1 - c2 ≤ r2 → c3 ≤ r2 ∧ ∀ r3, r2 - c3 ≤ r3 → 6 ≤ r3) := by
  refine ⟨by omega, by omega, fun r1 h1 => ⟨by omega, fun r2 h2 => ⟨by omega, fun r3 h3 => ?_⟩⟩⟩
  omega

private lemma wl_exec_good_and_bad (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    {C : ModelTransfer.B2Circuit (M / 2)}
    (hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C)
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb)
    (Lfin tblDc0 : ℕ) (DcNat : ℕ → ℕ) (preStmt : MemStmt) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let p := canonBlockParams B
    let t := diagSchedT p M; let w := diagSchedW M; let eB := diagSchedEBeta M
    let eH := p.b₀ * t; let A := diagSchedA M; let R := 2 ^ (eB + eH)
    let u := 2 ^ diagSchedEU p M; let u16 := u / 16; let kQ := natRoot200 M
    let np0 := wiringNumPos0 (M / 2) C.numGates eH
    let tw := wiringTermWidthCap EB0 t np0 (diagSchedB0 M)
    let N := wiringChoiceLen EB0 t w np0 (diagSchedB0 M)
    let Wmax := wiringMaxWidth EB0 t (diagSchedB0 M)
    let iOps := wiringInitSumOpsCap (M / 2) C.numGates eB eH A w
    let lib := B.combLibOf initLib
    let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
    let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
    let preCost := wiringStaticCostConst EB0 + drv.initCost
    let loopCost := 120 + t * ((EB0.s₀ + 1) * stepCost + 174)
    let termCost := wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2
    let loopStmt := wiringLoopStmt EB0.s₀ t drv.packStmt drv.raiseStmt drv.restStmt
    let ms := MemStmt.seq preStmt (MemStmt.seq loopStmt (hTermEmit w R u16 kQ lib.length))
    let τ := canonWChain B rfl rfl t Lfin
    let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
    let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
    ∀ {cf0 : CanonCfg}
      (hcf0 : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) 0 cf0)
      {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
      (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
      (_hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
        WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
          np0 eH Wmax (wiringSumOpsCap EB0 t np0 iOps) (wiringMaxArgs EB0)
          (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t (diagSchedB0 M)))
      (_hTB : ∀ h : CanonHistory τ (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0,
        D.histUsedBits h + wiringTermBits (h.terminal τ).1 (h.terminal τ).2 ≤ N ∧
        WlTermOK EB0 w R A u16 kQ np0 N tw Wmax (h.terminal τ).1 (h.terminal τ).2
          (h.symFactors τ σ Cinit))
      (_hR4 : 4 ≤ R) (_hRu16 : R * (u16 + 1) < 2 ^ w) (_hRA_w : R * A < 2 ^ w)
      (_hN_w : N < 2 ^ w) (_ht_w : t < 2 ^ w)
      (_htbl_ra : tblDc0 + (symTableBits kQ).length ≤ R * A)
      (_htbl_bits : ∀ m < (symTableBits kQ).length,
        DcNat (tblDc0 + m) = if (symTableBits kQ).getD m false then 1 else 0)
      (_hpre_sl : preStmt.AllSlotsLt (2 ^ w)) (_hlp_sl : loopStmt.AllSlotsLt (2 ^ w))
      (_hheap_all : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap + 200 * np0 <
        2 ^ (w - 1))
      (_hwork_all : 48 + 42 * N + (preCost + loopCost + termCost) + 6 ≤ ramSeqNumSteps R A u)
      (_hpc_ms : 10 + 5 * (rCollectChoices N 300 bridgeRegIdx bridgeRegBound bridgeRegAddr
          bridgeRegVal bridgeRegOne).instrCount +
        5 * (compileMemStmt w ms).instrCount < 2 ^ w)
      (_hrun_pre : ∀ (x : Fin N → Bool) (om : ℕ → ℕ),
        let wm0 : ℕ → ℕ := fun a => if h : 300 ≤ a ∧ a < 300 + N then
          if x ⟨a - 300, by omega⟩ then 1 else 0 else 0
        let rem0 := ramSeqNumSteps R A u - (48 + 42 * N)
        ∃ wm1 rem1,
          evalMemStmt w R A u DcNat preStmt wm0 om rem0 = some (wm1, om, rem1) ∧
          rem0 - preCost ≤ rem1 ∧ (∀ a, wm1 a < 2 ^ w) ∧
          WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit 0 wm1),
      let good := wiringGoodGen D (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0
      let jobsOf := wiringJobsOfGen τ D σ (t * (EB0.s₀ + 1)) 0 kQ cf0 hcf0 b0 Cinit
      (∀ x : Fin N → Bool, good x = true →
        ∃ wm' om' rem',
          evalMemStmt w R A u DcNat ms
            (fun a => if h : 300 ≤ a ∧ a < 300 + N then
              if x ⟨a - 300, by omega⟩ then 1 else 0 else 0)
            (fun _ => 0) (ramSeqNumSteps R A u - (48 + 42 * N)) = some (wm', om', rem') ∧
          6 ≤ rem' ∧
          (∀ jb ∈ jobsOf x, jb.length ≤ kQ ∧ jb.length < 2 ^ w ∧ 1 + w + jb.length ≤ u16 / 2) ∧
          ((jobsOf x |>.map fun jb => 1 + w + jb.length).sum + u16 / 2 <
            R * (u16 - u16 / 2) ∨ jobsOf x = []) ∧
          (∀ i : Fin R, ∀ j < u16,
            om' (i.val + R * j) = if (packJobs w u16 (jobsOf x)).2.2 i.val j then 1 else 0)) ∧
      (∀ x : Fin N → Bool, ¬ good x = true → ∀ (m : SeqMachine) (rk : ℕ),
        m.padded = false → m.halted = none → m.regs rZeroReg = 0 →
        m.pc = 10 + 5 * (rCollectChoices N 300 bridgeRegIdx bridgeRegBound bridgeRegAddr
          bridgeRegVal bridgeRegOne).instrCount →
        m.workMem = (fun a => if h : 300 ≤ a ∧ a < 300 + N then
          if x ⟨a - 300, by omega⟩ then 1 else 0 else 0) →
        m.outMem = (fun _ => 0) →
        evalRStmt w R A u DcNat (fun _ => false) (compileMemStmt w ms) m rk
          (ramSeqNumSteps R A u - (48 + 42 * N)) = none) := by
  intro B p t w eB eH A R u u16 kQ np0 tw N Wmax iOps lib stepCost stepHeap
    preCost loopCost termCost loopStmt ms τ D σ cf0 hcf0 b0 F0 Cinit
    hBnd hTB hR4 hRu16 hRA_w hN_w ht_w htbl_ra htbl_bits hpre_sl hlp_sl
    hheap_all hwork_all hpc_ms hrun_pre good jobsOf
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) hb.hw12
  have hw2 : 2 ≤ w := le_trans (by decide : 2 ≤ 12) hb.hw12
  have hw1_w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have hhp_loop : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hheap_all
  obtain ⟨_, _, hrem_ch⟩ := wl_rem_chain hwork_all
  constructor
  · intro x hgx
    have hctg : D.choiceTapeGood wiringTermBits (fun _ _ _ => True)
        (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0 x :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hgx
    obtain ⟨hFull, hF_fit, hF_m, _, hF_pad⟩ :=
      (D.choiceTapeGood_iff_exists wiringTermBits (fun _ _ _ => True) x).mp hctg
    obtain ⟨wm1, rem1, hev1, hr1, hwm1, hI0⟩ := hrun_pre x (fun _ => 0)
    obtain ⟨hlp_ok, hrem_ch2⟩ := hrem_ch rem1 hr1
    obtain ⟨wm2, rem2, hev2, hr2, hP2, _, hhi2, h', _, hm', hcp2, hS2⟩ :=
      wl_loop_good EB0 drv x hcf0 Cinit hBnd hhp_loop ht_w hFull
        ((Nat.le_add_right _ _).trans hF_fit) hF_m
        wm1 (fun _ => 0) rem1 hwm1 hI0 hlp_ok
    obtain ⟨htm_ok, hrem_ch3⟩ := hrem_ch2 rem2 hr2
    have hwm2 := (evalMemStmt_props w R A u DcNat hw1 _ _ _ _ _ _ _ hev2 hwm1).2
    have hheq := D.histMatchesTape_unique hm' hF_m
    subst hheq
    have hT := (hTB h').2
    have hthp := wl_term_hp_le (np0 := np0) rfl hT.hnp hb.hWmax_le_kQ hb.hkQ_le_n
    have hd64' : (h'.terminal τ).1.G.d = 64 := hT.hd64
    have hhp_t : wm2 dvHeap + termEmitHeapSz
        ((h'.terminal τ).1.nX * 2 ^ (h'.terminal τ).1.G.L)
        (h'.terminal τ).1.G.d (128 * Wmax) kQ < 2 ^ w := by
      rw [hd64']
      exact lt_of_le_of_lt (Nat.add_le_add hhi2 hthp) (lt_of_lt_of_le hheap_all hw1_w)
    obtain ⟨wm3, om3, rem3, hev3, hr3, hjb_ok, hjb_sum, hom3⟩ :=
      wl_term_good EB0 hT rfl hR4 hRu16 hb.hl_w hb.hv_w hb.hjb_u htbl_ra hRA_w htbl_bits
        hwm2 hP2 hcp2 hS2 hF_fit hF_pad hhp_t htm_ok
    have hjeq : jobsOf x = wiringJobsForHist τ D σ kQ Cinit x h' :=
      wiringJobsOfGen_eq_of_match τ D σ kQ Cinit x h' hm'
    refine ⟨wm3, om3, rem3,
      hMemStmt_seq_eq hw1 (wl_init_wm_lt hb.hw12 x) hev1
        (hMemStmt_seq_eq hw1 hwm1 hev2 hev3),
      hrem_ch3 rem3 hr3, ?_, ?_, ?_⟩
    · rw [hjeq]; exact hjb_ok
    · rw [hjeq]; exact hjb_sum
    · intro i j hj; rw [hjeq]; exact hom3 i j hj
  · intro x hngx m rk hp hh hz hpc hwm_eq _hom_eq
    have hwm0 : ∀ a, m.workMem a < 2 ^ w := hwm_eq ▸ wl_init_wm_lt hb.hw12 x
    obtain ⟨wm1, rem1, hev1, hr1, hwm1, hI0⟩ := hrun_pre x m.outMem
    have hpc0 : m.pc + 5 * (compileMemStmt w ms).instrCount < 2 ^ w := by rw [hpc]; exact hpc_ms
    refine hReject_seq_right hw2 _ _ hpre_sl m rk _ hwm0 hp hh hz hpc0 (hwm_eq ▸ hev1) ?_
    intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hm1 _ hrem1' _
    obtain ⟨hlp_ok, hrem_ch2⟩ := hrem_ch rem1' (hr1.trans hrem1')
    have hpc1_lt : m1.pc + 5 * (compileMemStmt w
        (.seq loopStmt (hTermEmit w R u16 kQ lib.length))).instrCount < 2 ^ w :=
      wl_pc_seq hpc1 hpc0
    rcases wiring_seq_dichotomy τ D (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0
        (leBitsExtend x) 0 N (Nat.zero_le N) with
      ⟨hFull, hF_le, hF_m⟩ | ⟨j, hj_lt, hj, hj_le, hj_m, hbad⟩
    · obtain ⟨wm2, rem2, hev2, hr2, hP2, _, hhi2, h', hu', hm', hcp2, hS2⟩ :=
        wl_loop_good EB0 drv x hcf0 Cinit hBnd hhp_loop ht_w hFull
          ((Nat.zero_add _).symm.le.trans hF_le) hF_m
          m1.workMem m1.outMem rem1' (hm1 ▸ hwm1) (hm1 ▸ hI0) hlp_ok
      have hwm2 := (evalMemStmt_props w R A u DcNat hw1 _ _ _ _ _ _ _ hev2 (hm1 ▸ hwm1)).2
      have hT := (hTB h').2
      refine hReject_seq_right hw2 _ _ hlp_sl m1 r1 rem1' (hm1 ▸ hwm1) hp1 hh1 hz1
        hpc1_lt hev2 ?_
      intro m2 r2 rem2' hp2 hh2 hz2 hpc2 hm2 _ hrem2' _
      have htm_ok := (hrem_ch2 rem2' (hr2.trans hrem2')).1
      have hpc2_lt : m2.pc + 5 * (compileMemStmt w
          (hTermEmit w R u16 kQ lib.length)).instrCount < 2 ^ w :=
        wl_pc_seq hpc2 hpc1_lt
      have hnot : ¬ (D.histUsedBits h' + wiringTermBits (h'.terminal τ).1 (h'.terminal τ).2 ≤ N ∧
          ∀ i : Fin N, D.histUsedBits h' + wiringTermBits (h'.terminal τ).1 (h'.terminal τ).2 ≤
            i.val → x i = false) := by
        rintro ⟨hfit, hpad⟩
        apply hngx
        exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
          ((D.choiceTapeGood_iff_exists wiringTermBits (fun _ _ _ => True) x).mpr
            ⟨h', hfit, hm', trivial, hpad⟩)
      have hd64' : (h'.terminal τ).1.G.d = 64 := hT.hd64
      have hhp_tb : m2.workMem dvHeap +
          (h'.terminal τ).1.nX * 2 ^ (h'.terminal τ).1.G.L * (h'.terminal τ).1.G.d < 2 ^ w := by
        rw [hm2, hd64']
        have h64 : (h'.terminal τ).1.nX * 2 ^ (h'.terminal τ).1.G.L * 64 ≤ 200 * np0 :=
          (Nat.mul_le_mul_right 64 hT.hnp).trans
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right np0 (by decide))
        exact lt_of_le_of_lt (Nat.add_le_add hhi2 h64) (lt_of_lt_of_le hheap_all hw1_w)
      exact wl_term_bad EB0 hT m2 r2 rem2' (hm2 ▸ hwm2) hp2 hh2 hz2 (hm2 ▸ hP2)
        (hm2 ▸ hcp2) hu' (hm2 ▸ hS2) hhp_tb hN_w (Nat.le_add_left tw _) hnot htm_ok hpc2_lt
    · refine wiring_hReject_seq_left _ _ m1 r1 rem1' ?_
      exact wl_loop_bad EB0 drv x hcf0 Cinit hBnd hhp_loop ht_w j hj_lt hj
        ((Nat.zero_add _).symm.le.trans hj_le) hj_m hbad
        m1 r1 rem1' (hm1 ▸ hwm1) hp1 hh1 hz1 (hm1 ▸ hI0) hlp_ok (wl_pc_left hpc1_lt)

/-- Assemble `Nonempty (CompMemStmtData M C)` from `WiringBudgetOK` and `WiringDrivers`. -/
theorem wiring_compMemStmtData_of_drivers (EB0 : ExplicitLaneSymBlockParams)
    {K_prog K_cost K_heap K_const d_cost K_sym d_sym M : ℕ}
    (C : ModelTransfer.B2Circuit (M / 2))
    (hb : WiringBudgetOK EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C)
    (drv : WiringDrivers EB0 K_prog K_cost K_heap K_const d_cost K_sym d_sym M C hb) :
    Nonempty (CompMemStmtData M C) := by
  let EB := bridge_normalizeExplicitParams EB0
  let B := EB.toLaneSymBlockParams
  let p := canonBlockParams B
  let sc := bridgeSchedScalars_of_bounds hb.hs
  let n := M / 2; let w := diagSchedW M; let eB := diagSchedEBeta M
  let t := diagSchedT p M; let eH := bridgeEHigh p M; let eu := diagSchedEU p M
  let A := diagSchedA M; let L := diagSchedL p M; let B0 := diagSchedB0 M
  let R := 2 ^ (eB + eH); let u := 2 ^ eu; let u16 := u / 16; let kQ := natRoot200 M
  let np0 := wiringNumPos0 n C.numGates eH
  let tw := wiringTermWidthCap EB0 t np0 B0
  let N := wiringChoiceLen EB0 t w np0 B0
  let Wmax := wiringMaxWidth EB0 t B0
  let iOps := wiringInitSumOpsCap n C.numGates eB eH A w
  let lib := B.combLibOf initLib
  let Lfin := t * (p.b₀ - B.toLaneBlockParams.b₀)
  let stepCost := max drv.packCost (drv.raiseCost + drv.restCost)
  let stepHeap := max drv.packHeap (drv.raiseHeap + drv.restHeap)
  let mkMs := wiringMkMs EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N
    drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt
  let tblDc0 := wiringTblDc0 mkMs
  let circDc0 := wiringCircDc0 mkMs kQ
  let ms := mkMs tblDc0 circDc0
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 12) hb.hw12
  have hw1_w : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
  have hR_eq : diagSchedR p M = R := sc.hR_eq
  have hRA_half : R * A < 2 ^ (w - 1) := hR_eq ▸ hb.hRA_half
  have hRA_w : R * A < 2 ^ w := lt_of_lt_of_le hRA_half hw1_w
  have hR4 : 4 ≤ R := hR_eq ▸ hb.hR_ge4
  have hRu16 : R * (u16 + 1) < 2 ^ w := hR_eq ▸ hb.hRu16_w
  have hcnt : ∀ t0 c0, (compileMemStmt 0 (mkMs t0 c0)).instrCount =
      (compileMemStmt 0 (mkMs 0 0)).instrCount := fun t0 c0 =>
    (wl_mkMs_instrCount EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N
      drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt t0 c0).trans
    (wl_mkMs_instrCount EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N
      drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt 0 0).symm
  have hplen_le : wiringProgLen mkMs ≤ K_prog :=
    (wl_progLen_le EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N
      drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt
      drv.hInitIC drv.hPackIC drv.hRaiseIC drv.hRestIC).trans drv.hProgFit
  have hfit_ra : circDc0 + (3 + 6 * C.numGates) ≤ R * A := by
    have hdc := hb.hdc_ra; dsimp only at hdc; rw [hR_eq] at hdc
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hplen_le) _) _).trans
      hdc
  obtain ⟨hnC_w, hst_w, heq_w, hhdr_w, hlib_w⟩ :=
    wl_static_lt_w (RA := diagSchedR p M * A) hb.hw12 hb.hl_w drv.hdCost1 rfl
      drv.hConstFit hb.hconst_w2
  have hhdr_w' : 3 * Nat.clog 2 (kQ + 2) + (symTableBits kQ).length < 2 ^ w := by
    rw [symTableBits_length]; exact hhdr_w
  have hheap_all : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap + 200 * np0 <
      2 ^ (w - 1) := by
    have hh := hb.hheap; dsimp only at hh; rw [hR_eq] at hh
    exact wl_heap_all_lt drv.hHeapFit hh
  have h300N_lo : 300 + N ≤ wiringHpLo EB0 N :=
    (Nat.le_add_right (300 + N) _).trans (Nat.le_add_right _ _)
  have h300_lo : 300 ≤ wiringHpLo EB0 N := (Nat.le_add_right 300 N).trans h300N_lo
  have hhp_loop : wiringHpLo EB0 N + drv.initHeap + t * (EB0.s₀ + 1) * stepHeap < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hheap_all
  have hhp_init : wiringHpLo EB0 N + drv.initHeap < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hhp_loop
  have h3N_w : 300 + N < 2 ^ w :=
    lt_of_le_of_lt (h300N_lo.trans (Nat.le_add_right _ _)) (lt_of_lt_of_le hhp_init hw1_w)
  have hN_w : N < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left N 300) h3N_w
  have h300_w : 300 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right 300 N) h3N_w
  have hww : w < 2 ^ w := Nat.lt_two_pow_self
  have hB0_le_R : B0 ≤ R := by
    rw [← hR_eq]; exact Nat.le_mul_of_pos_right B0 (Nat.two_pow_pos _)
  have ht_w : t < 2 ^ w := lt_of_le_of_lt hb.ht_le_w hww
  have hvals_tup := wl_vals_tup_lt hnC_w C.out.isLt sc.hL_sum hb.hL_w hww ht_w hB0_le_R
    sc.hRn sc.hAn sc.hun (Nat.le_add_right tblDc0 _) hfit_ra hRA_w h3N_w
  have hms_lt : ms.AllSlotsLt (2 ^ w) :=
    wl_mkMs_allSlotsLt EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N tblDc0 circDc0
      drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt hb.hw12
      drv.hInitSlots drv.hPackSlots drv.hRaiseSlots drv.hRestSlots
  have hms_mc : ms.maxConst < 2 ^ w :=
    wl_mkMs_maxConst_lt EB0 n C.numGates C.out.val eB eu A L w B0 R u u16 kQ t N tblDc0 circDc0
      drv.initStmt drv.packStmt drv.raiseStmt drv.restStmt hb.hw12 hvals_tup
      hst_w heq_w hb.hv_w hhdr_w' hlib_w drv.hInitMC drv.hPackMC drv.hRaiseMC drv.hRestMC
  obtain ⟨_, hw_pc, hpc_ms, hDc, hprog, htbl_ra, htbl_bits, hcirc_ra, hcirc_words⟩ :=
    wiring_dcPack_spec (w := w) (R := R) (A := A) (N := N) (base := 300) (kQ := kQ)
      C mkMs hcnt (le_trans (by decide : 5 ≤ 12) hb.hw12)
      hN_w h300_w hnC_w hfit_ra hRA_w hms_lt hms_mc
  let Dc := dcPayload R A (compileRStmt 0 (bridgeWrappedProg w N 300 ms)) (symTableBits kQ) C
  let DcNat : ℕ → ℕ := fun a => if h : a < R * A then Dc ⟨a, h⟩ else 0
  let cf0 := pairedInitCanonCfgWith eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C
  let b0 := pairedInitWidthsWith eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C
  let F0 := pairedInitFactorsWith M w eB eH eu A L hb.hs.hL_pos sc.hRu hb.hs.hfit C Dc
  let Cinit := pairedInitCanonSymFactorsWith M w eB eH eu A L hb.hs.hL_pos sc.hRu hb.hs.hfit
    C Dc lib (wiring_combLib_pref EB) (B.combLibOf_libTrieOK initLib_trieOK)
  have heH_eq : Lfin + t * B.toLaneBlockParams.b₀ = eH := by
    dsimp only [Lfin, eH, bridgeEHigh]
    rw [← Nat.mul_add, Nat.sub_add_cancel (canonBlockParams_b0_ge B), Nat.mul_comm]
  have hG0 : cf0.G.d = 64 ∧ cf0.G.L = Lfin + t * B.toLaneBlockParams.b₀ := ⟨rfl, heH_eq.symm⟩
  let hcf0 := canonChain_shape0 B.s₀ B.kD t Lfin cf0 hG0
  have hnp0_eq : cf0.G.numPos = np0 :=
    (wiring_pairedInitCanonCfgWith_spec eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C).2.2.2
  have hW0 : ∀ f, b0 f ≤ 2 ^ eB :=
    pairedInitWidthsWith_le eB eH eu w A L hb.hs.hL_pos hb.hs.hfit C
  have hSum0 : ∑ v : cf0.G.Pos, (Cinit.p v).ops.length ≤ iOps := by
    have hs := wiring_pairedInitCanonSymFactorsWith_sum_ops_le M w eB eH eu A L
      hb.hs.hL_pos sc.hRu hb.hs.hfit C Dc lib (wiring_combLib_pref EB)
      (B.combLibOf_libTrieOK initLib_trieOK)
    dsimp only at hs; rwa [show (pairedInitGraphWith eB eH eu w A L hb.hs.hL_pos hb.hs.hfit
      C).numPos = np0 from hnp0_eq] at hs
  have hMax0 := wiring_pairedInitCanonSymFactorsWith_ops_ptw_le M w eB eH eu A L
    hb.hs.hL_pos sc.hRu hb.hs.hfit C Dc lib (wiring_combLib_pref EB)
    (B.combLibOf_libTrieOK initLib_trieOK)
  have hIb := pairedInitCanonSymFactorsWith_bounds M w eB eH eu A L hw1
    hb.hs.hL_pos sc.hRu hb.hs.hfit C Dc lib (wiring_combLib_pref EB)
    (B.combLibOf_libTrieOK initLib_trieOK)
  let τ := canonWChain B rfl rfl t Lfin
  let D := wiringStepTapeDecoder EB0 t Lfin (w - 2) (w - 2)
  let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
  have hBnd : ∀ {k} (_ : k ≤ t * (EB0.s₀ + 1)) (hk : CanonHistory τ k 0 cf0 hcf0 b0),
      WiringGraphBounds (hk.terminal τ).1 (hk.terminal τ).2 (hk.symFactors τ σ Cinit)
        np0 eH Wmax (wiringSumOpsCap EB0 t np0 iOps) (wiringMaxArgs EB0)
        (wiringMaxHidCap EB0 t eB) (wiringMaxCountCap EB0 t B0) :=
    fun hk_le hk => wl_hist_bounds EB0 heH_eq hcf0 hnp0_eq hW0 Cinit hSum0
      hIb.2.1 hIb.2.2.1 hIb.2.2.2 hk_le hk
  have hTB : ∀ h : CanonHistory τ (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0,
      D.histUsedBits h + wiringTermBits (h.terminal τ).1 (h.terminal τ).2 ≤ N ∧
      WlTermOK EB0 w R A u16 kQ np0 N tw Wmax (h.terminal τ).1 (h.terminal τ).2
        (h.symFactors τ σ Cinit) :=
    wl_term_bounds EB0 hb Lfin hG0 hnp0_eq hW0 F0 Cinit hSum0 hMax0
      hIb.2.1 hIb.2.2.1 hIb.2.2.2
  let preCost := wiringStaticCostConst EB0 + drv.initCost
  let loopCost := 120 + t * ((EB0.s₀ + 1) * stepCost + 174)
  let termCost := wiringTermCostConst EB0 * (np0 + R * A + N + 1) * (w + 1) ^ 2
  have hwork_all : 48 + 42 * N + (preCost + loopCost + termCost) + 6 ≤
      ramSeqNumSteps R A u := by
    have hw := hb.hwork; dsimp only at hw; rw [hR_eq] at hw
    exact wl_work_all_le drv.hCostFit hw
  obtain ⟨hsteps_ok, hpre_ok, _⟩ := wl_rem_chain hwork_all
  have hvals_mem := wl_vals_mem_lt hvals_tup
  have hrun_pre : ∀ (x : Fin N → Bool) (om : ℕ → ℕ),
      let wm0 : ℕ → ℕ := fun a => if h : 300 ≤ a ∧ a < 300 + N then
        if x ⟨a - 300, by omega⟩ then 1 else 0 else 0
      let rem0 := ramSeqNumSteps R A u - (48 + 42 * N)
      ∃ wm1 rem1,
        evalMemStmt w R A u DcNat
          (wiringPreStmt EB0 n C.numGates C.out.val eB eu A L w B0 R u N
            drv.initStmt tblDc0 circDc0) wm0 om rem0 = some (wm1, om, rem1) ∧
        rem0 - preCost ≤ rem1 ∧ (∀ a, wm1 a < 2 ^ w) ∧
        WlLoopInv EB0 t Lfin w N tblDc0 drv.initHeap stepHeap x hcf0 Cinit 0 wm1 := by
    intro x om wm0 rem0
    obtain ⟨wm1, rem1, hev1, hr1, hwm1, hP1, hcp1, hlo1, hhi1, hS1⟩ :=
      wl_pre_run EB0 (Dc := DcNat) hb.hw12 hvals_mem hst_w heq_w
        (drv.init_ok Dc circDc0 hDc hcirc_ra hcirc_words h300_lo hhp_init)
        wm0 om rem0 (wl_init_wm_lt hb.hw12 x) (wiringTapeMem_init 300 x) hpre_ok
    refine ⟨wm1, rem1, hev1, hr1, hwm1, hP1, hlo1,
      by rw [Nat.zero_mul, Nat.add_zero]; exact hhi1,
      (), Nat.zero_le N, trivial, hcp1,
      wiring_symGraphMem_congr_p rfl hS1⟩
  let good : (Fin N → Bool) → Bool :=
    wiringGoodGen D (t * (EB0.s₀ + 1)) 0 cf0 hcf0 b0
  let jobsOf : (Fin N → Bool) → List (List Bool) :=
    wiringJobsOfGen τ D σ (t * (EB0.s₀ + 1)) 0 kQ cf0 hcf0 b0 Cinit
  obtain ⟨hGood, hBad⟩ := wl_exec_good_and_bad EB0 hb drv Lfin tblDc0 DcNat
    (wiringPreStmt EB0 n C.numGates C.out.val eB eu A L w B0 R u N
      drv.initStmt tblDc0 circDc0)
    hcf0 Cinit hBnd hTB hR4 hRu16 hRA_w hN_w ht_w htbl_ra htbl_bits
    hms_lt.1 hms_lt.2.1 hheap_all hwork_all hpc_ms hrun_pre
  have hJobs1 := wiring_hJobs_gen τ D σ (nSteps := t * (EB0.s₀ + 1)) (k0 := 0)
    (N := N) (kQ := kQ) (cf0 := cf0) (hcf0 := hcf0) (b0 := b0) F0 Cinit
    (fun h => (hTB h).1)
    (fun h => ⟨(hTB h).2.hlen, (hTB h).2.hwork, (hTB h).2.hcnt⟩)
  have hJobs2 := pairedInitClosedValWith_eq M w eB eH eu A L hb.hs.hL_pos sc.hRu hb.hs.hfit C Dc
  exact ⟨mkCompMemStmtData_of_sched p M K_sym d_sym hb.hs C N 300 ms Dc good jobsOf
    hDc hms_lt hN_w h3N_w hsteps_ok hprog hw_pc hGood hBad (Eq.trans hJobs1 hJobs2)⟩

end WiringAssembly

end Superlinear.CompressionBridge
