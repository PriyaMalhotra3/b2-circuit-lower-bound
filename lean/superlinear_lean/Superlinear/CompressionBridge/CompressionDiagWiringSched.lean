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

public import Superlinear.CompressionBridge.CompressionDiagWiringAux

/-!
# Compression-to-Diag Tape Decoder and Schedule Budget (`§4B.4b`)

Provides:
1. `CanonHistory` helpers: `numPos` monotonicity, `snoc` (with `SymGraphMem` and
   `histMatchesTape` transport), prefix extraction, and first-failure decomposition
   `wiring_not_choiceTapeGood_cases`.
2. `wiringStepTapeDecoder` instantiating `StepTapeDecoder` for `canonWChain` of a normalized
   `EB := bridge_normalizeExplicitParams EB0`, together with `pack`/`rest` unfolding lemmas,
   `wiring_histUsedBits_le`, `wiringGood`, `wiringJobsOf`, and `wiring_hJobs`.
3. Parametric `DiagScheduleBounds` arithmetic (`wiring_schedule_budget`) discharging all
   asymptotic capacity, fuel, heap, `Q_k`, `packJobs`, `S1EmitOK`, and word-width bounds.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section WiringHistory

/-! ### 1. `CanonHistory` `numPos`, `snoc`, prefix, and first-failure decomposition -/

lemma wiring_seqKappa_pos (κf : ℕ → ℕ) (hκ : ∀ m, 1 ≤ κf m) :
    ∀ k n, 1 ≤ seqKappa κf k n
  | _, 0 => le_rfl
  | k, n + 1 => Nat.mul_pos (hκ k) (wiring_seqKappa_pos κf hκ (k + 1) n)

lemma wiring_hist_numPos_le {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
    (h : CanonHistory τ n k cf hcf b) :
    (h.terminal τ).1.G.numPos ≤ cf.G.numPos := by
  have hp := CanonHistory.terminal_pos τ h
  have hk : 1 ≤ seqKappa (fun m => (τ m).κ) k n :=
    wiring_seqKappa_pos _ (fun m => (τ m).κ_pos) k n
  calc (h.terminal τ).1.G.numPos
      ≤ (h.terminal τ).1.G.numPos * seqKappa (fun m => (τ m).κ) k n :=
        Nat.le_mul_of_pos_right _ hk
    _ = cf.G.numPos := hp

/-- `SymGraphMem` depends only on the `.p` field of `CanonSymFactors`, so it transports across
`congrFactors` and any equality of `p`. -/
lemma wiring_symGraphMem_congr_p {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F₁ F₂ : LaneFactors cf.G b} {lib : List TermCircuit}
    {C₁ : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F₁) lib}
    {C₂ : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F₂) lib}
    {hpLo : ℕ} (hp : C₁.p = C₂.p) (hS : SymGraphMem wm cf b C₁ hpLo) :
    SymGraphMem wm cf b C₂ hpLo := by
  dsimp only [SymGraphMem] at hS ⊢
  rcases hS with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun ix ig => ?_⟩
  have h := h11 ix ig
  simpa only [hp] using h

private lemma ws_compile_congr_p {P Q : CanonCfg → Prop} {τ : CanonWidthStep P Q}
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (S : CanonSymStep τ lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {cf : CanonCfg} (hsh : P cf) {b : cf.G.Arc → ℕ} (ι : τ.Idx cf hsh b)
    {Fa Fb : LaneFactors cf.G b} (hF : Fa = Fb)
    (Ca : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG Fa) lib)
    (Cb : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG Fb) lib)
    (hp : Ca.p = Cb.p) :
    (S.compile cf hsh b ι Ca).p = (S.compile cf hsh b ι Cb).p := by
  subst hF
  have hCeq : Ca = Cb := by
    cases Ca; cases Cb; dsimp only at hp; subst hp; rfl
  rw [hCeq]

/-- Predicate-preserving `snoc` on `CanonHistory`: extending a length-`n` history matching `bits`
at `ptr` by one matching step at index `k + n` yields a length-`n + 1` history matching `bits`
at `ptr` with the expected `histUsedBits` and `SymGraphMem`. -/
lemma wiring_hist_snoc_step {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep) :
    ∀ {n k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
      {F : LaneFactors cf.G b}
      (C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib)
      (h : CanonHistory τ n k cf hcf b)
      (bits : ℕ → Bool) (ptr : ℕ) (wm : ℕ → ℕ) (hpLo : ℕ)
      (_hm : D.histMatchesTape h bits ptr)
      (hs : D.stepGood (k + n) (h.terminal τ).1 (h.terminal_shape τ) (h.terminal τ).2
        (leBitsSlice bits (ptr + D.histUsedBits h)
          (D.stepBits (k + n) (h.terminal τ).1 (h.terminal_shape τ) (h.terminal τ).2))),
      let ι := D.stepEquiv (k + n) (h.terminal τ).1 (h.terminal_shape τ) (h.terminal τ).2
        ⟨_, hs⟩
      SymGraphMem wm ((τ (k + n)).next _ (h.terminal_shape τ) _ ι)
        ((τ (k + n)).b' _ (h.terminal_shape τ) _ ι)
        ((σ (k + n)).compile _ (h.terminal_shape τ) _ ι (h.symFactors τ σ C)) hpLo →
      ∃ h' : CanonHistory τ (n + 1) k cf hcf b,
        D.histUsedBits h' = D.histUsedBits h +
          D.stepBits (k + n) (h.terminal τ).1 (h.terminal_shape τ) (h.terminal τ).2 ∧
        D.histMatchesTape h' bits ptr ∧
        SymGraphMem wm (h'.terminal τ).1 (h'.terminal τ).2 (h'.symFactors τ σ C) hpLo
  | 0, k, cf, hcf, b, F, C, h0, bits, ptr, wm, hpLo, _, hs, hS => by
    dsimp only [CanonHistory.terminal, StepTapeDecoder.histUsedBits, Nat.add_zero] at hs hS ⊢
    let ι := D.stepEquiv k cf hcf b ⟨leBitsSlice bits ptr (D.stepBits k cf hcf b), hs⟩
    refine ⟨⟨ι, ()⟩, by simp, ⟨hs, rfl, trivial⟩, ?_⟩
    have hFeq : laneOfFG ((LocalData.id (laneShape cf.G b)).apply (laneToFG F)) = F := by
      rw [LocalData.apply_id, laneOfFG_laneToFG]
    have hp : ((σ k).compile cf hcf b ι (h0.symFactors τ σ C)).p =
        ((σ k).compile cf hcf b ι C).p :=
      ws_compile_congr_p (σ k) hcf ι hFeq (h0.symFactors τ σ C) C rfl
    exact wiring_symGraphMem_congr_p hp hS
  | n + 1, k, cf, hcf, b, F, C, ⟨ι₀, h2⟩, bits, ptr, wm, hpLo, ⟨hs0, hι0, hm2⟩, hs, hS => by
    have hkeq : k + 1 + n = k + (n + 1) := by omega
    have hpeq : ptr + D.stepBits k cf hcf b + D.histUsedBits h2 =
        ptr + (D.stepBits k cf hcf b + D.histUsedBits h2) := Nat.add_assoc _ _ _
    let C₁ := (σ k).compile cf hcf b ι₀ C
    let hpair : CanonHistory τ (n + 1) k cf hcf b := ⟨ι₀, h2⟩
    have hsh_pair : Shp (k + (n + 1)) (h2.terminal τ).1 :=
      CanonHistory.terminal_shape τ (n := n + 1) hpair
    have hstep_aux : ∀ (m : ℕ) (_hm_eq : k + 1 + n = m)
        (hsh1 : Shp (k + 1 + n) (h2.terminal τ).1) (hsh2 : Shp m (h2.terminal τ).1)
        (p1 p2 : ℕ) (_hp_eq : p1 = p2)
        (hs' : D.stepGood m (h2.terminal τ).1 hsh2 (h2.terminal τ).2
          (leBitsSlice bits p2 (D.stepBits m (h2.terminal τ).1 hsh2 (h2.terminal τ).2)))
        (hS' : SymGraphMem wm
          ((τ m).next _ hsh2 _ (D.stepEquiv m _ hsh2 _ ⟨_, hs'⟩))
          ((τ m).b' _ hsh2 _ (D.stepEquiv m _ hsh2 _ ⟨_, hs'⟩))
          ((σ m).compile _ hsh2 _ (D.stepEquiv m _ hsh2 _ ⟨_, hs'⟩)
            (h2.symFactors τ σ C₁)) hpLo),
        ∃ hs1 : D.stepGood (k + 1 + n) (h2.terminal τ).1 hsh1 (h2.terminal τ).2
            (leBitsSlice bits p1
              (D.stepBits (k + 1 + n) (h2.terminal τ).1 hsh1 (h2.terminal τ).2)),
          D.stepBits (k + 1 + n) (h2.terminal τ).1 hsh1 (h2.terminal τ).2 =
            D.stepBits m (h2.terminal τ).1 hsh2 (h2.terminal τ).2 ∧
          SymGraphMem wm
            ((τ (k + 1 + n)).next _ hsh1 _ (D.stepEquiv (k + 1 + n) _ hsh1 _ ⟨_, hs1⟩))
            ((τ (k + 1 + n)).b' _ hsh1 _ (D.stepEquiv (k + 1 + n) _ hsh1 _ ⟨_, hs1⟩))
            ((σ (k + 1 + n)).compile _ hsh1 _ (D.stepEquiv (k + 1 + n) _ hsh1 _ ⟨_, hs1⟩)
              (h2.symFactors τ σ C₁)) hpLo := by
      rintro _ rfl _ _ _ _ rfl hs' hS'
      exact ⟨hs', rfl, hS'⟩
    have hFeq : laneOfFG ((hpair.local τ).apply (laneToFG F)) =
        laneOfFG ((h2.local τ).apply (laneToFG (laneOfFG
          (((τ k).loc cf hcf b ι₀).apply (laneToFG F))))) := by
      change laneOfFG ((((τ k).loc cf hcf b ι₀).comp (h2.local τ)).apply (laneToFG F)) = _
      rw [laneToFG_laneOfFG]
      exact congrArg laneOfFG (LocalData.apply_comp _ _ _)
    let ι' := D.stepEquiv (k + (n + 1)) (h2.terminal τ).1 hsh_pair (h2.terminal τ).2 ⟨_, hs⟩
    have hp_c1 : ((σ (k + (n + 1))).compile (h2.terminal τ).1 hsh_pair (h2.terminal τ).2 ι'
          (CanonHistory.symFactors τ σ (n := n + 1) hpair C)).p =
        ((σ (k + (n + 1))).compile (h2.terminal τ).1 hsh_pair (h2.terminal τ).2 ι'
          (h2.symFactors τ σ C₁)).p :=
      ws_compile_congr_p (σ (k + (n + 1))) hsh_pair ι' hFeq _ _ rfl
    have hS_c1 := wiring_symGraphMem_congr_p hp_c1 hS
    obtain ⟨hs1, hsb, hS1⟩ := hstep_aux (k + (n + 1)) hkeq (h2.terminal_shape τ)
      hsh_pair _ _ hpeq hs hS_c1
    obtain ⟨h2', hu2, hm2', hS2'⟩ :=
      wiring_hist_snoc_step τ D σ C₁ h2 bits (ptr + D.stepBits k cf hcf b) wm hpLo hm2 hs1 hS1
    refine ⟨⟨ι₀, h2'⟩, ?_, ⟨hs0, hι0, hm2'⟩, wiring_symGraphMem_congr_p rfl hS2'⟩
    change D.stepBits k cf hcf b + D.histUsedBits h2' =
      (D.stepBits k cf hcf b + D.histUsedBits h2) +
        D.stepBits (k + (n + 1)) (h2.terminal τ).1 hsh_pair (h2.terminal τ).2
    rw [hu2, hsb, Nat.add_assoc]

/-- Prefix-extension lemma: if a length-`n` history matches `bits` at `ptr` within `N`, then for
every `j < n` and every length-`j` history `hj` also matching `bits` at `ptr`, step `k + j`
fits in `N` and satisfies `D.stepGood`. -/
lemma wiring_hist_step_good_of_full {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ) :
    ∀ {n j k : ℕ} {cf : CanonCfg} {hcf : Shp k cf} {b : cf.G.Arc → ℕ}
      (h : CanonHistory τ n k cf hcf b) (hj : CanonHistory τ j k cf hcf b)
      (bits : ℕ → Bool) (ptr N : ℕ),
      j < n →
      ptr + D.histUsedBits h ≤ N →
      D.histMatchesTape h bits ptr →
      D.histMatchesTape hj bits ptr →
      ptr + D.histUsedBits hj +
        D.stepBits (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2 ≤ N ∧
      D.stepGood (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2
        (leBitsSlice bits (ptr + D.histUsedBits hj)
          (D.stepBits (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2))
  | 0, _, _, _, _, _, _, _, _, _, _, hlt, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, 0, k, cf, hcf, b, ⟨_, _⟩, _, bits, ptr, N, _, hle, ⟨hs, _, _⟩, _ => by
    dsimp only [StepTapeDecoder.histUsedBits, CanonHistory.terminal, Nat.add_zero] at hle ⊢
    exact ⟨by omega, hs⟩
  | n + 1, j + 1, k, cf, hcf, b, ⟨ι₁, t₁⟩, ⟨ι₂, t₂⟩, bits, ptr, N, hlt, hle,
      ⟨_, hι₁, hm₁⟩, ⟨_, hι₂, hm₂⟩ => by
    dsimp only at hι₁ hι₂
    have hι : ι₁ = ι₂ := hι₁.symm.trans hι₂
    subst hι
    have ih := wiring_hist_step_good_of_full τ D t₁ t₂ bits
      (ptr + D.stepBits k cf hcf b) N (Nat.lt_of_succ_lt_succ hlt)
      (by dsimp only [StepTapeDecoder.histUsedBits] at hle; omega) hm₁ hm₂
    have hkeq : k + 1 + j = k + (j + 1) := by omega
    have hpeq : ptr + D.stepBits k cf hcf b + D.histUsedBits t₂ =
        ptr + (D.stepBits k cf hcf b + D.histUsedBits t₂) := Nat.add_assoc _ _ _
    have haux : ∀ (m : ℕ) (_ : k + 1 + j = m)
        (hsh1 : Shp (k + 1 + j) (t₂.terminal τ).1) (hsh2 : Shp m (t₂.terminal τ).1)
        (p1 p2 : ℕ) (_ : p1 = p2),
        (p1 + D.stepBits (k + 1 + j) _ hsh1 (t₂.terminal τ).2 ≤ N ∧
          D.stepGood (k + 1 + j) _ hsh1 (t₂.terminal τ).2
            (leBitsSlice bits p1 (D.stepBits (k + 1 + j) _ hsh1 (t₂.terminal τ).2))) →
        (p2 + D.stepBits m _ hsh2 (t₂.terminal τ).2 ≤ N ∧
          D.stepGood m _ hsh2 (t₂.terminal τ).2
            (leBitsSlice bits p2 (D.stepBits m _ hsh2 (t₂.terminal τ).2))) := by
      rintro _ rfl _ _ _ _ rfl hx; exact hx
    exact haux _ hkeq _ _ _ _ hpeq ih

/-- First-failure decomposition of `n` sequential steps on `bits` starting at `ptr` within `N`:
either all `n` steps succeed with a matching history, or there is a first failing index `j < n`
with a valid prefix history `hj` of length `j`. -/
lemma wiring_seq_dichotomy {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ) :
    ∀ (n k : ℕ) (cf : CanonCfg) (hcf : Shp k cf) (b : cf.G.Arc → ℕ)
      (bits : ℕ → Bool) (ptr N : ℕ),
      ptr ≤ N →
      (∃ h : CanonHistory τ n k cf hcf b,
        ptr + D.histUsedBits h ≤ N ∧ D.histMatchesTape h bits ptr) ∨
      (∃ (j : ℕ) (_ : j < n) (hj : CanonHistory τ j k cf hcf b),
        ptr + D.histUsedBits hj ≤ N ∧
        D.histMatchesTape hj bits ptr ∧
        ¬ (ptr + D.histUsedBits hj +
            D.stepBits (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2 ≤ N ∧
          D.stepGood (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2
            (leBitsSlice bits (ptr + D.histUsedBits hj)
              (D.stepBits (k + j) (hj.terminal τ).1 (hj.terminal_shape τ) (hj.terminal τ).2))))
  | 0, _, _, _, _, _, ptr, N, hptr =>
    Or.inl ⟨(), by simpa [StepTapeDecoder.histUsedBits] using hptr, trivial⟩
  | n + 1, k, cf, hcf, b, bits, ptr, N, hptr => by
    let sb := D.stepBits k cf hcf b
    by_cases hok : ptr + sb ≤ N ∧ D.stepGood k cf hcf b (leBitsSlice bits ptr sb)
    · rcases hok with ⟨hfit, hs⟩
      let ι := D.stepEquiv k cf hcf b ⟨leBitsSlice bits ptr sb, hs⟩
      rcases wiring_seq_dichotomy τ D n (k + 1) _ ((τ k).hnext cf hcf b ι) _
          bits (ptr + sb) N hfit with ⟨t, ht_le, ht_m⟩ | ⟨j, hj_lt, tj, htj_le, htj_m, hbad⟩
      · exact Or.inl ⟨⟨ι, t⟩, by dsimp only [StepTapeDecoder.histUsedBits]; omega,
          ⟨hs, rfl, ht_m⟩⟩
      · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj_lt, ⟨ι, tj⟩,
          by dsimp only [StepTapeDecoder.histUsedBits]; omega, ⟨hs, rfl, htj_m⟩, ?_⟩
        have haux : ∀ (m : ℕ) (_ : k + 1 + j = m)
            (hsh1 : Shp (k + 1 + j) (tj.terminal τ).1) (hsh2 : Shp m (tj.terminal τ).1)
            (p1 p2 : ℕ) (_ : p1 = p2),
            ¬ (p1 + D.stepBits (k + 1 + j) _ hsh1 (tj.terminal τ).2 ≤ N ∧
              D.stepGood (k + 1 + j) _ hsh1 (tj.terminal τ).2
                (leBitsSlice bits p1 (D.stepBits (k + 1 + j) _ hsh1 (tj.terminal τ).2))) →
            ¬ (p2 + D.stepBits m _ hsh2 (tj.terminal τ).2 ≤ N ∧
              D.stepGood m _ hsh2 (tj.terminal τ).2
                (leBitsSlice bits p2 (D.stepBits m _ hsh2 (tj.terminal τ).2))) := by
          rintro _ rfl _ _ _ _ rfl hx; exact hx
        exact haux _ (by omega) _ _ _ _ (Nat.add_assoc _ _ _) hbad
    · exact Or.inr ⟨0, Nat.succ_pos n, (),
        by simpa [StepTapeDecoder.histUsedBits] using hptr, trivial,
        by simpa [StepTapeDecoder.histUsedBits, CanonHistory.terminal, sb] using hok⟩

end WiringHistory

section WiringTapeDecoder

/-! ### 2. `StepTapeDecoder` for normalized `canonWChain` -/

/-- Single-step decoder bundle, allowing clean `ofEq` and `weaken` transport. -/
structure WiringOneStepDec {P Q : CanonCfg → Prop} (τ : CanonWidthStep P Q) where
  bits : (cf : CanonCfg) → P cf → (cf.G.Arc → ℕ) → ℕ
  good : (cf : CanonCfg) → (h : P cf) → (b : cf.G.Arc → ℕ) →
    (Fin (bits cf h b) → Bool) → Prop
  equiv : (cf : CanonCfg) → (h : P cf) → (b : cf.G.Arc → ℕ) →
    {s : Fin (bits cf h b) → Bool // good cf h b s} ≃ τ.Idx cf h b

def WiringOneStepDec.weaken {P Q P' Q' : CanonCfg → Prop} {τ : CanonWidthStep P Q}
    (d : WiringOneStepDec τ) (hP : ∀ cf, P' cf → P cf) (hQ : ∀ cf, Q cf → Q' cf) :
    WiringOneStepDec (τ.weaken hP hQ) where
  bits cf h b := d.bits cf (hP cf h) b
  good cf h b := d.good cf (hP cf h) b
  equiv cf h b := d.equiv cf (hP cf h) b

def WiringOneStepDec.ofEq {P Q : CanonCfg → Prop} {τ₁ τ₂ : CanonWidthStep P Q}
    (heq : τ₁ = τ₂) (d : WiringOneStepDec τ₁) : WiringOneStepDec τ₂ where
  bits := d.bits
  good := d.good
  equiv cf h b := (d.equiv cf h b).trans (Equiv.cast (congrArg (fun τ => τ.Idx cf h b) heq))

def WiringOneStepDec.idStep (P : CanonCfg → Prop) :
    WiringOneStepDec (CanonWidthStep.idStep P) where
  bits _ _ _ := 0
  good _ _ _ _ := True
  equiv _ _ _ :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun i => Fin.elim0 i, trivial⟩
      left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun () => rfl }

/-- Effective bit width for `s` and `sep` fields: equals `(bS, bE)` whenever all admitted tuples
fit, and falls back to `Nat.clog 2` otherwise so `StepTapeDecoder` is total on all `b`. -/
noncomputable def wiringEffBitS {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) (bS : ℕ) : ℕ :=
  let mS := Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.sm
  max bS (Nat.clog 2 (mS + 1))

noncomputable def wiringEffBitE {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) (bE : ℕ) : ℕ :=
  let mE := Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.Sm
  max bE (Nat.clog 2 (mE + 1))

lemma wiringEffBitS_lt {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) (bS : ℕ) (γ : Γ) :
    detDepth E.T (a γ) * E.P.W.sm < 2 ^ wiringEffBitS E a bS := by
  set mS := Finset.univ.sup fun γ' : Γ => detDepth E.T (a γ') * E.P.W.sm
  have h1 : detDepth E.T (a γ) * E.P.W.sm ≤ mS :=
    Finset.le_sup (f := fun γ' : Γ => detDepth E.T (a γ') * E.P.W.sm) (Finset.mem_univ γ)
  have h2 : mS + 1 ≤ 2 ^ Nat.clog 2 (mS + 1) := Nat.le_pow_clog (by decide) _
  have h3 : 2 ^ Nat.clog 2 (mS + 1) ≤ 2 ^ wiringEffBitS E a bS :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

lemma wiringEffBitE_lt {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) (bE : ℕ) (γ : Γ) :
    detDepth E.T (a γ) * E.P.W.Sm < 2 ^ wiringEffBitE E a bE := by
  set mE := Finset.univ.sup fun γ' : Γ => detDepth E.T (a γ') * E.P.W.Sm
  have h1 : detDepth E.T (a γ) * E.P.W.Sm ≤ mE :=
    Finset.le_sup (f := fun γ' : Γ => detDepth E.T (a γ') * E.P.W.Sm) (Finset.mem_univ γ)
  have h2 : mE + 1 ≤ 2 ^ Nat.clog 2 (mE + 1) := Nat.le_pow_clog (by decide) _
  have h3 : 2 ^ Nat.clog 2 (mE + 1) ≤ 2 ^ wiringEffBitE E a bE :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

lemma wiringEffBitS_eq {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) {bS : ℕ}
    (h : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.sm < 2 ^ bS) :
    wiringEffBitS E a bS = bS := by
  dsimp only [wiringEffBitS]
  have hsup : (Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.sm) ≤ 2 ^ bS - 1 :=
    Finset.sup_le fun γ _ => by have := h γ; omega
  have hpos : 0 < 2 ^ bS := Nat.two_pow_pos bS
  have hc : Nat.clog 2 ((Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.sm) + 1) ≤ bS :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  exact max_eq_left hc

lemma wiringEffBitE_eq {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    {Γ : Type*} [Fintype Γ] (a : Γ → Nw.I → ℕ) {bE : ℕ}
    (h : ∀ γ : Γ, detDepth E.T (a γ) * E.P.W.Sm < 2 ^ bE) :
    wiringEffBitE E a bE = bE := by
  dsimp only [wiringEffBitE]
  have hsup : (Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.Sm) ≤ 2 ^ bE - 1 :=
    Finset.sup_le fun γ _ => by have := h γ; omega
  have hpos : 0 < 2 ^ bE := Nat.two_pow_pos bE
  have hc : Nat.clog 2 ((Finset.univ.sup fun γ : Γ => detDepth E.T (a γ) * E.P.W.Sm) + 1) ≤ bE :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  exact max_eq_left hc

lemma wiring_detDepth_le {Nw : WireNetworkSpec} {H' : ℝ}
    {S_rn : ExactRatNormSpec Nw H'} (E : ExplicitS1Realization Nw H' S_rn)
    (a : Nw.I → ℕ) {maxA : ℕ} (ha : ∀ i, a i ≤ maxA) :
    detDepth E.T a ≤ E.C_d * (maxA + 1) := by
  have hm : maxDem Nw a ≤ maxA := Finset.sup_le fun i _ => ha i
  exact (E.hC_d a).trans (Nat.mul_le_mul_left _ (by omega))

/-- Single-step decoder for `canonPackStep` with `EB.Esix`. -/
noncomputable def wiringPackOneStepDec (EB0 : ExplicitLaneSymBlockParams)
    (m L'' bS bE : ℕ) :
    WiringOneStepDec (canonPackStep m L''
      (bridge_normalizeExplicitParams EB0).hC₀
      (fun a => (EB0.Esix.R a).toOuterWireRealization)) where
  bits cf h b :=
    let P := canonPackSetup cf.G h.1 h.2 cf.eX
    let a := canonPieceDem P (packDummy b)
    (cf.nX * cf.G.d * lanePackJ (2 ^ P.m) * 2 ^ P.L' * lanePackQ (2 ^ P.m)) *
      (wiringEffBitS EB0.Esix a bS +
        Fintype.card six_site_net.E * wiringEffBitE EB0.Esix a bE)
  good cf h b s :=
    let P := canonPackSetup cf.G h.1 h.2 cf.eX
    let a := canonPieceDem P (packDummy b)
    substIdxGood EB0.Esix (packPieceEquiv P cf.eX) (eIdx six_site_net) a
      (wiringEffBitS EB0.Esix a bS) (wiringEffBitE EB0.Esix a bE) s
  equiv cf h b :=
    let P := canonPackSetup cf.G h.1 h.2 cf.eX
    let a := canonPieceDem P (packDummy b)
    substIdxEquiv EB0.Esix (packPieceEquiv P cf.eX) (eIdx six_site_net) a
      (wiringEffBitS_lt EB0.Esix a bS) (wiringEffBitE_lt EB0.Esix a bE)

/-- Single-step decoder for `canonRaiseRestStep` with `EB.ED`.
Because `canonRaiseGraph` has `d = 2 ^ EB0.kD` definitionally, `transportRz rfl` is `id`. -/
noncomputable def wiringRaiseRestOneStepDec (EB0 : ExplicitLaneSymBlockParams)
    (L'' bS bE : ℕ) :
    WiringOneStepDec (canonRaiseRestStep EB0.s₀ EB0.kD EB0.Dg
      (bridge_normalizeExplicitParams EB0).hH'
      (bridge_normalizeExplicitParams EB0).hC₀'
      (fun a => (EB0.ED.R a).toOuterWireRealization) EB0.hkD L'') where
  bits cf h b :=
    let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2
    let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2 b
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    (cfR.nX * 2 ^ Rd.L' * 2) *
      (wiringEffBitS EB0.ED a bS +
        Fintype.card (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).E *
          wiringEffBitE EB0.ED a bE)
  good cf h b s :=
    let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2
    let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2 b
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    substIdxGood EB0.ED (restTieGrpEquiv' Rd cfR.eX)
      (eIdx (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD))) a
      (wiringEffBitS EB0.ED a bS) (wiringEffBitE EB0.ED a bE) s
  equiv cf h b :=
    let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2
    let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD h.1 h.2 b
    let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
    let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
    let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
      fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
    (substIdxEquiv EB0.ED (restTieGrpEquiv' Rd cfR.eX)
      (eIdx (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD))) a
      (wiringEffBitS_lt EB0.ED a bS) (wiringEffBitE_lt EB0.ED a bE)).trans
      { toFun := fun ι => ⟨(), ι⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨(), _⟩ => rfl }

lemma wiring_pack_hP (s₀ kD t Lfin k : ℕ) (h : k < t * (s₀ + 1)) (hk : k % (s₀ + 1) < s₀)
    (cf : CanonCfg) (hG : canonChainShp s₀ kD t Lfin k cf) :
    cf.G.d = 2 ^ degExp (k % (s₀ + 1)) ∧
      cf.G.L = lanePackBits (degExp (k % (s₀ + 1))) +
        (Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) := by
  refine ⟨hG.1, ?_⟩
  have hc : chainCons s₀ kD k = lanePackBits (degExp (k % (s₀ + 1))) := if_pos hk
  rw [hG.2, laneRem_succ _ h, hc]; omega

lemma wiring_pack_hQ (s₀ kD t Lfin k : ℕ) (hk : k % (s₀ + 1) < s₀)
    (cf : CanonCfg)
    (hG : cf.G.d = lanePackDPrime (degExp (k % (s₀ + 1))) ∧
      cf.G.L = Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) :
    canonChainShp s₀ kD t Lfin (k + 1) cf :=
  ⟨by rw [hG.1, lanePackDPrime_eq_pow, ← degExp_succ, mod_succ_of_lt (by omega)], hG.2⟩

lemma wiring_rest_hP (s₀ kD t Lfin k : ℕ) (h : k < t * (s₀ + 1)) (hk : ¬ k % (s₀ + 1) < s₀)
    (cf : CanonCfg) (hG : canonChainShp s₀ kD t Lfin k cf) :
    cf.G.d = 2 ^ degExp s₀ ∧
      cf.G.L = kD + (Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) := by
  have hm : k % (s₀ + 1) = s₀ := by
    have := Nat.mod_lt k (show 0 < s₀ + 1 by omega); omega
  have hc : chainCons s₀ kD k = kD := if_neg hk
  refine ⟨by rw [hG.1, hm], ?_⟩
  rw [hG.2, laneRem_succ _ h, hc]; omega

lemma wiring_rest_hQ (s₀ kD t Lfin k : ℕ) (hk : ¬ k % (s₀ + 1) < s₀)
    (cf : CanonCfg)
    (hG : cf.G.d = 64 ∧ cf.G.L = Lfin + laneRem (chainCons s₀ kD) (t * (s₀ + 1)) (k + 1)) :
    canonChainShp s₀ kD t Lfin (k + 1) cf := by
  have hm : k % (s₀ + 1) + 1 = s₀ + 1 := by
    have := Nat.mod_lt k (show 0 < s₀ + 1 by omega); omega
  refine ⟨?_, hG.2⟩
  rw [hG.1, mod_succ_of_eq hm, degExp_zero]; norm_num

lemma wiring_trunc_lt_in {Shp : ℕ → CanonCfg → Prop} {N k : ℕ} (h : k < N)
    (cf : CanonCfg) (hcf : truncCanonShape Shp N k cf) : Shp k cf := by
  unfold truncCanonShape at hcf; rwa [min_eq_left h.le] at hcf

lemma wiring_trunc_lt_out {Shp : ℕ → CanonCfg → Prop} {N k : ℕ} (h : k < N)
    (cf : CanonCfg) (hcf : Shp (k + 1) cf) : truncCanonShape Shp N (k + 1) cf := by
  unfold truncCanonShape; rwa [min_eq_left (show k + 1 ≤ N by omega)]

lemma wiring_trunc_ge_in {Shp : ℕ → CanonCfg → Prop} {N k : ℕ} (h : ¬ k < N)
    (cf : CanonCfg) (hcf : truncCanonShape Shp N k cf) : Shp N cf := by
  unfold truncCanonShape at hcf; rwa [min_eq_right (show N ≤ k by omega)] at hcf

lemma wiring_trunc_ge_out {Shp : ℕ → CanonCfg → Prop} {N k : ℕ} (h : ¬ k < N)
    (cf : CanonCfg) (hcf : Shp N cf) : truncCanonShape Shp N (k + 1) cf := by
  unfold truncCanonShape; rwa [min_eq_right (show N ≤ k + 1 by omega)]

/-- Single-step decoder for `canonWTau` of `bridge_normalizeExplicitParams EB0`. -/
noncomputable def wiringWTauOneStepDec (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE k : ℕ) (h : k < t * (EB0.s₀ + 1)) :
    WiringOneStepDec (canonWTau (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
      rfl rfl t Lfin k h) :=
  let L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
  if hk : k % (EB0.s₀ + 1) < EB0.s₀ then
    ((wiringPackOneStepDec EB0 (degExp (k % (EB0.s₀ + 1))) L'' bS bE).weaken
      (wiring_pack_hP EB0.s₀ EB0.kD t Lfin k h hk)
      (wiring_pack_hQ EB0.s₀ EB0.kD t Lfin k hk)).ofEq
      (by
        have hk' : k % ((bridge_normalizeExplicitParams EB0).s₀ + 1) <
            (bridge_normalizeExplicitParams EB0).s₀ := hk
        unfold canonWTau; rw [dif_pos hk']; rfl)
  else
    ((wiringRaiseRestOneStepDec EB0 L'' bS bE).weaken
      (wiring_rest_hP EB0.s₀ EB0.kD t Lfin k h hk)
      (wiring_rest_hQ EB0.s₀ EB0.kD t Lfin k hk)).ofEq
      (by
        have hk' : ¬ k % ((bridge_normalizeExplicitParams EB0).s₀ + 1) <
            (bridge_normalizeExplicitParams EB0).s₀ := hk
        unfold canonWTau; rw [dif_neg hk']; rfl)

/-- Single-step decoder for `canonWChain` of `bridge_normalizeExplicitParams EB0`. -/
noncomputable def wiringWChainOneStepDec (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE k : ℕ) :
    WiringOneStepDec (canonWChain (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
      rfl rfl t Lfin k) :=
  let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
  if h : k < t * (EB0.s₀ + 1) then
    let h' : k < t * (B.s₀ + 1) := h
    ((wiringWTauOneStepDec EB0 t Lfin bS bE k h).weaken
      (wiring_trunc_lt_in h') (wiring_trunc_lt_out h')).ofEq
      (by unfold canonWChain truncCanonWidth; rw [dif_pos h'])
  else
    let h' : ¬ k < t * (B.s₀ + 1) := h
    ((WiringOneStepDec.idStep (canonChainShp B.s₀ B.kD t Lfin (t * (B.s₀ + 1)))).weaken
      (wiring_trunc_ge_in h') (wiring_trunc_ge_out h')).ofEq
      (by unfold canonWChain truncCanonWidth; rw [dif_neg h'])

/-- Full `StepTapeDecoder` for `canonWChain` of `bridge_normalizeExplicitParams EB0`. -/
noncomputable def wiringStepTapeDecoder (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE : ℕ) :
    StepTapeDecoder (canonWChain (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
      rfl rfl t Lfin) where
  stepBits k := (wiringWChainOneStepDec EB0 t Lfin bS bE k).bits
  stepGood k := (wiringWChainOneStepDec EB0 t Lfin bS bE k).good
  stepEquiv k := (wiringWChainOneStepDec EB0 t Lfin bS bE k).equiv

private lemma ws_ofEq_bits {P Q : CanonCfg → Prop} {τ₁ τ₂ : CanonWidthStep P Q}
    (heq : τ₁ = τ₂) (d : WiringOneStepDec τ₁) (cf : CanonCfg) (h : P cf) (b : cf.G.Arc → ℕ) :
    (d.ofEq heq).bits cf h b = d.bits cf h b := by
  cases heq; rfl

/-- Constant factor bounding per-step choice bits by `wiringStepBitsConst EB0 * (bS + bE) * numPos`.
-/
noncomputable def wiringStepBitsConst (EB0 : ExplicitLaneSymBlockParams) : ℕ :=
  let nE6 := Fintype.card six_site_net.E
  let nED := Fintype.card (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).E
  let packK := (Finset.range EB0.s₀).sup fun j =>
    let m := degExp j
    2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (1 + nE6)
  max packK (2 * (1 + nED))

/-- Condition guaranteeing that `wiringEffBitS/E` agree with `(bS, bE)` at every step with
`maxWidth b ≤ Wmax`. -/
def WiringBitsFit (EB0 : ExplicitLaneSymBlockParams) (Wmax bS bE : ℕ) : Prop :=
  EB0.Esix.C_d * (2 * Wmax + 2) * EB0.Esix.P.W.sm < 2 ^ bS ∧
  EB0.Esix.C_d * (2 * Wmax + 2) * EB0.Esix.P.W.Sm < 2 ^ bE ∧
  EB0.ED.C_d * (Wmax + 1) * EB0.ED.P.W.sm < 2 ^ bS ∧
  EB0.ED.C_d * (Wmax + 1) * EB0.ED.P.W.Sm < 2 ^ bE

lemma wiring_stepBits_le (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE Wmax k : ℕ) (hfit : WiringBitsFit EB0 Wmax bS bE)
    (cf : CanonCfg)
    (hcf : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) k cf)
    (b : cf.G.Arc → ℕ) (hW : maxWidth b ≤ Wmax) :
    (wiringStepTapeDecoder EB0 t Lfin bS bE).stepBits k cf hcf b ≤
      wiringStepBitsConst EB0 * (bS + bE) * cf.G.numPos := by
  dsimp only [wiringStepTapeDecoder, wiringWChainOneStepDec]
  split_ifs with h
  · dsimp only [WiringOneStepDec.ofEq, WiringOneStepDec.weaken, wiringWTauOneStepDec]
    split_ifs with hk
    · dsimp only [WiringOneStepDec.ofEq, WiringOneStepDec.weaken, wiringPackOneStepDec]
      set m := degExp (k % (EB0.s₀ + 1))
      set L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
      have hG : canonChainShp EB0.s₀ EB0.kD t Lfin k cf := by
        unfold truncCanonShape at hcf; rwa [min_eq_left h.le] at hcf
      have hd : cf.G.d = 2 ^ m := hG.1
      have hL : cf.G.L = lanePackBits m + L'' := by
        have hc : chainCons EB0.s₀ EB0.kD k = lanePackBits m := if_pos hk
        rw [hG.2, laneRem_succ _ h, hc]; dsimp only [L'']; omega
      let P := canonPackSetup cf.G hd hL cf.eX
      let a := canonPieceDem P (packDummy b)
      have ha : ∀ γ i, a γ i ≤ 2 * Wmax + 1 := fun γ i =>
        (canonPack_pieceDem_le P b γ i).trans (by omega)
      have heS : wiringEffBitS EB0.Esix a bS = bS :=
        wiringEffBitS_eq _ _ fun γ =>
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.Esix (a γ) (ha γ)))
            hfit.1
      have heE : wiringEffBitE EB0.Esix a bE = bE :=
        wiringEffBitE_eq _ _ fun γ =>
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.Esix (a γ) (ha γ)))
            hfit.2.1
      change (cf.nX * cf.G.d * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m)) *
          (wiringEffBitS EB0.Esix a bS +
            Fintype.card six_site_net.E * wiringEffBitE EB0.Esix a bE) ≤ _
      rw [heS, heE, hd, canonCfg_numPos cf]
      have hpow : 2 ^ L'' ≤ 2 ^ cf.G.L := Nat.pow_le_pow_right (by decide) (by omega)
      set nE6 := Fintype.card six_site_net.E
      have hstr : bS + nE6 * bE ≤ (1 + nE6) * (bS + bE) := by
        calc bS + nE6 * bE ≤ 1 * (bS + bE) + nE6 * (bS + bE) :=
              Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
          _ = (1 + nE6) * (bS + bE) := (Nat.add_mul _ _ _).symm
      have hK : 2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (1 + nE6) ≤
          wiringStepBitsConst EB0 :=
        le_trans (Finset.le_sup (f := fun j =>
          2 ^ degExp j * lanePackJ (2 ^ degExp j) * lanePackQ (2 ^ degExp j) * (1 + nE6))
          (Finset.mem_range.mpr hk)) (le_max_left _ _)
      calc cf.nX * 2 ^ m * lanePackJ (2 ^ m) * 2 ^ L'' * lanePackQ (2 ^ m) * (bS + nE6 * bE)
          ≤ cf.nX * 2 ^ m * lanePackJ (2 ^ m) * 2 ^ cf.G.L * lanePackQ (2 ^ m) *
              ((1 + nE6) * (bS + bE)) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) hstr
        _ = (2 ^ m * lanePackJ (2 ^ m) * lanePackQ (2 ^ m) * (1 + nE6)) *
              (bS + bE) * (cf.nX * 2 ^ cf.G.L) := by ring
        _ ≤ wiringStepBitsConst EB0 * (bS + bE) * (cf.nX * 2 ^ cf.G.L) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    · dsimp only [WiringOneStepDec.ofEq, WiringOneStepDec.weaken, wiringRaiseRestOneStepDec]
      set L'' := Lfin + laneRem (chainCons EB0.s₀ EB0.kD) (t * (EB0.s₀ + 1)) (k + 1)
      have hG : canonChainShp EB0.s₀ EB0.kD t Lfin k cf := by
        unfold truncCanonShape at hcf; rwa [min_eq_left h.le] at hcf
      have hm : k % (EB0.s₀ + 1) = EB0.s₀ := by
        have := Nat.mod_lt k (show 0 < EB0.s₀ + 1 by omega); omega
      have hd : cf.G.d = 2 ^ degExp EB0.s₀ := by rw [hG.1, hm]
      have hL : cf.G.L = EB0.kD + L'' := by
        have hc : chainCons EB0.s₀ EB0.kD k = EB0.kD := if_neg hk
        rw [hG.2, laneRem_succ _ h, hc]; dsimp only [L'']; omega
      let cfR := canonRaiseCfg cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL
      let bR := canonRaiseWidth cf (degExp EB0.s₀) EB0.kD (EB0.kD + L'') EB0.hkD hd hL b
      let hn := le_trans (two_le_degExp EB0.s₀) EB0.hkD
      let Rd := restData EB0.kD L'' hn EB0.Dg cfR.G ⟨rfl, rfl⟩
      let a : Rd.TieGrp → (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).I → ℕ :=
        fun γ ih => Rd.tieWd (RestorationData.zeroSt Rd bR) γ ih.1 ih.2
      have hWR : maxWidth bR ≤ Wmax :=
        (maxWidth_le_iff bR Wmax).2 fun f =>
          (canonRaiseWidth_le cf _ _ _ EB0.hkD hd hL b f).trans hW
      have ha : ∀ γ ih, a γ ih ≤ Wmax := fun γ ih =>
        (canonRest_tieWd_le Rd bR γ ih).trans hWR
      have heS : wiringEffBitS EB0.ED a bS = bS :=
        wiringEffBitS_eq _ _ fun γ =>
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.ED (a γ) (ha γ)))
            hfit.2.2.1
      have heE : wiringEffBitE EB0.ED a bE = bE :=
        wiringEffBitE_eq _ _ fun γ =>
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (wiring_detDepth_le EB0.ED (a γ) (ha γ)))
            hfit.2.2.2
      set nED := Fintype.card (deg4_matrix_net EB0.Dg (two_pow_pos_nat EB0.kD)).E
      change (cf.nX * 2 ^ L'' * 2) *
          (wiringEffBitS EB0.ED a bS + nED * wiringEffBitE EB0.ED a bE) ≤ _
      rw [heS, heE, canonCfg_numPos cf]
      have hpow : 2 ^ L'' ≤ 2 ^ cf.G.L := Nat.pow_le_pow_right (by decide) (by omega)
      have hstr : bS + nED * bE ≤ (1 + nED) * (bS + bE) := by
        calc bS + nED * bE ≤ 1 * (bS + bE) + nED * (bS + bE) :=
              Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
          _ = (1 + nED) * (bS + bE) := (Nat.add_mul _ _ _).symm
      have hK : 2 * (1 + nED) ≤ wiringStepBitsConst EB0 := le_max_right _ _
      calc cf.nX * 2 ^ L'' * 2 * (bS + nED * bE)
          ≤ cf.nX * 2 ^ cf.G.L * 2 * ((1 + nED) * (bS + bE)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) hstr
        _ = (2 * (1 + nED)) * (bS + bE) * (cf.nX * 2 ^ cf.G.L) := by ring
        _ ≤ wiringStepBitsConst EB0 * (bS + bE) * (cf.nX * 2 ^ cf.G.L) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  · exact Nat.zero_le _

lemma wiring_histUsedBits_le (EB0 : ExplicitLaneSymBlockParams)
    (t Lfin bS bE Wmax : ℕ) (hfit : WiringBitsFit EB0 Wmax bS bE) :
    let B := (bridge_normalizeExplicitParams EB0).toLaneSymBlockParams
    let τ := canonWChain B rfl rfl t Lfin
    ∀ (n k : ℕ) (cf : CanonCfg)
      (hcf : truncCanonShape (canonChainShp EB0.s₀ EB0.kD t Lfin) (t * (EB0.s₀ + 1)) k cf)
      (b : cf.G.Arc → ℕ) (h : CanonHistory τ n k cf hcf b),
      canonStepW B ^ n * (maxWidth b + 1) ≤ Wmax + 1 →
      (wiringStepTapeDecoder EB0 t Lfin bS bE).histUsedBits h ≤
        n * (wiringStepBitsConst EB0 * (bS + bE) * cf.G.numPos) := by
  intro B τ n
  let σ := canonWSymChainPtw B rfl rfl initLib initLib_trieOK 2 wiring_initLib_eq2 t Lfin
  induction n with
  | zero => intro _ _ _ _ _ _; simp [StepTapeDecoder.histUsedBits]
  | succ n ih =>
    intro k cf hcf b ⟨ι, h2⟩ hW
    have hW1 : 1 ≤ canonStepW B := one_le_canonStepW B
    have hpow1 : 1 ≤ canonStepW B ^ (n + 1) := Nat.one_le_pow _ _ hW1
    have hWb : maxWidth b ≤ Wmax := by
      have : maxWidth b + 1 ≤ canonStepW B ^ (n + 1) * (maxWidth b + 1) :=
        Nat.le_mul_of_pos_left _ hpow1
      omega
    have hstep := wiring_stepBits_le EB0 t Lfin bS bE Wmax k hfit cf hcf b hWb
    have hWnext : maxWidth ((τ k).b' cf hcf b ι) + 1 ≤
        canonStepW B * (maxWidth b + 1) :=
      (σ k).width_le cf hcf b ι
    have hW2 : canonStepW B ^ n * (maxWidth ((τ k).b' cf hcf b ι) + 1) ≤ Wmax + 1 := by
      calc canonStepW B ^ n * (maxWidth ((τ k).b' cf hcf b ι) + 1)
          ≤ canonStepW B ^ n * (canonStepW B * (maxWidth b + 1)) :=
            Nat.mul_le_mul_left _ hWnext
        _ = canonStepW B ^ (n + 1) * (maxWidth b + 1) := by rw [pow_succ, mul_assoc]
        _ ≤ Wmax + 1 := hW
    have hnp : ((τ k).next cf hcf b ι).G.numPos ≤ cf.G.numPos := by
      have hp := (τ k).pos cf hcf b ι
      exact (Nat.le_mul_of_pos_right _ (τ k).κ_pos).trans_eq hp
    have htail := (ih (k + 1) _ _ _ h2 hW2).trans
      (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ hnp))
    dsimp only [StepTapeDecoder.histUsedBits]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Terminal choice-bit length `∑ e, b (canonArcEquivAny cf e)`. -/
def wiringTermBits (cf : CanonCfg) (b : cf.G.Arc → ℕ) : ℕ :=
  ∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquivAny cf e)

lemma wiringTermBits_eq_sum (cf : CanonCfg) (b : cf.G.Arc → ℕ) :
    wiringTermBits cf b = ∑ f : cf.G.Arc, b f :=
  Fintype.sum_equiv (canonArcEquivAny cf) _ b (fun _ => rfl)

/-- Terminal job list for a single `CanonHistory` and choice tape `x`. -/
noncomputable def wiringJobsForHist {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {nSteps k0 N : ℕ} (kQ : ℕ) {cf0 : CanonCfg} {hcf0 : Shp k0 cf0}
    {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
    (x : Fin N → Bool) (h : CanonHistory τ nSteps k0 cf0 hcf0 b0) : List (List Bool) :=
  let cfT := (h.terminal τ).1
  let bT := (h.terminal τ).2
  let Cterm := h.symFactors τ σ Cinit
  let assign := termAssignEquiv (canonArcEquivAny cfT) bT
    (leBitsSlice (leBitsExtend x) (D.histUsedBits h) (wiringTermBits cfT bT))
  (List.finRange (cfT.nX * 2 ^ cfT.G.L)).map fun i =>
    bridgeSymJobBits Cterm kQ (canonPosEquiv cfT i) assign (fun _ => 0)

/-- Generic classical boolean indicator of `choiceTapeGood`. -/
noncomputable def wiringGoodGen {Shp : ℕ → CanonCfg → Prop}
    {τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1))}
    (D : StepTapeDecoder τ) (nSteps k0 : ℕ) (cf0 : CanonCfg) (hcf0 : Shp k0 cf0)
    (b0 : cf0.G.Arc → ℕ) {N : ℕ} (x : Fin N → Bool) : Bool :=
  @decide (D.choiceTapeGood wiringTermBits (fun _ _ _ => True) nSteps k0 cf0 hcf0 b0 x)
    (Classical.propDecidable _)

/-- Generic canonical terminal job list for a choice tape `x : Fin N → Bool`. -/
noncomputable def wiringJobsOfGen {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    (nSteps k0 kQ : ℕ) (cf0 : CanonCfg) (hcf0 : Shp k0 cf0)
    (b0 : cf0.G.Arc → ℕ) {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
    {N : ℕ} (x : Fin N → Bool) : List (List Bool) :=
  @dite _ (∃ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      D.histMatchesTape h (leBitsExtend x) 0) (Classical.propDecidable _)
    (fun hex => wiringJobsForHist τ D σ kQ Cinit x hex.choose)
    (fun _ => [])

lemma wiringJobsOfGen_eq_of_match {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {nSteps k0 N : ℕ} (kQ : ℕ) {cf0 : CanonCfg} {hcf0 : Shp k0 cf0}
    {b0 : cf0.G.Arc → ℕ} {F0 : LaneFactors cf0.G b0}
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
    (x : Fin N → Bool) (h : CanonHistory τ nSteps k0 cf0 hcf0 b0)
    (hm : D.histMatchesTape h (leBitsExtend x) 0) :
    wiringJobsOfGen τ D σ nSteps k0 kQ cf0 hcf0 b0 Cinit x =
      wiringJobsForHist τ D σ kQ Cinit x h := by
  have hex : ∃ h' : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      D.histMatchesTape h' (leBitsExtend x) 0 := ⟨h, hm⟩
  unfold wiringJobsOfGen
  rw [dif_pos hex]
  exact congrArg (wiringJobsForHist τ D σ kQ Cinit x)
    (D.histMatchesTape_unique hex.choose_spec hm)

private lemma ws_bridgeSymJobBits_congrFactors {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {F₁ F₂ : (laneShape G b).Factors} {lib : List TermCircuit}
    (hF : F₁ = F₂) (C : CanonSymFactors (laneCanonSlots G b) F₁ lib)
    (k : ℕ) (pos : G.Pos) (assign : (f : G.Arc) → Fin (b f) → ZMod 2) :
    bridgeSymJobBits (C.congrFactors hF) k pos assign (fun _ => 0) =
      bridgeSymJobBits C k pos assign (fun _ => 0) := rfl

/-- Generic `hJobs` bridge for `wiringGoodGen` and `wiringJobsOfGen` (avoids unfolding concrete
`canonWChain` / `canonWSymChainPtw` / `pairedInitCanonSymFactorsWith`). -/
theorem wiring_hJobs_gen {Shp : ℕ → CanonCfg → Prop}
    (τ : (k : ℕ) → CanonWidthStep (Shp k) (Shp (k + 1)))
    (D : StepTapeDecoder τ)
    {lib : List TermCircuit} {Fblk Opos Hc Mc Astep Wstep Dstep : ℕ}
    (σ : ∀ k, CanonSymStep (τ k) lib Fblk Opos Hc Mc Astep Wstep Dstep)
    {nSteps k0 N kQ : ℕ} {cf0 : CanonCfg} {hcf0 : Shp k0 cf0}
    {b0 : cf0.G.Arc → ℕ} (F0 : LaneFactors cf0.G b0)
    (Cinit : CanonSymFactors (laneCanonSlots cf0.G b0) (laneToFG F0) lib)
    (hused : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      D.histUsedBits h + wiringTermBits (h.terminal τ).1 (h.terminal τ).2 ≤ N)
    (hqk : ∀ h : CanonHistory τ nSteps k0 cf0 hcf0 b0,
      let Cterm := h.symFactors τ σ Cinit
      (∀ pos, symTotalLen (Cterm.p pos) kQ ≤ kQ) ∧
      (∀ pos, symWorkCells (Cterm.p pos) kQ ≤ kQ) ∧
      (∀ pos, (Cterm.p pos).maxCount ≤ kQ)) :
    (∑ x : Fin N → Bool,
      if wiringGoodGen D nSteps k0 cf0 hcf0 b0 x = true then
        (if (wiringJobsOfGen τ D σ nSteps k0 kQ cf0 hcf0 b0 Cinit x).all
            (fun jb => qLang kQ (padJobToK kQ jb))
          then (1 : ZMod 2) else 0)
      else 0) =
    (⟨b0, F0⟩ : LaneState cf0.G).closedValue :=
  bridge_hJobs_of_history_decoder τ D F0
    (fun h => (h.symFactors τ σ Cinit).congrFactors (laneToFG_laneOfFG _))
    (fun cf => cf.nX * 2 ^ cf.G.L * cf.G.d) canonArcEquivAny
    hused
    (wiringGoodGen D nSteps k0 cf0 hcf0 b0)
    (wiringJobsOfGen τ D σ nSteps k0 kQ cf0 hcf0 b0 Cinit)
    (fun _ => by unfold wiringGoodGen; exact @decide_eq_true_iff _ (Classical.propDecidable _))
    (fun x h hm _ => by
      obtain ⟨hl, hw', hc⟩ := hqk h
      refine ⟨(h.terminal τ).1.nX * 2 ^ (h.terminal τ).1.G.L,
        canonPosEquiv (h.terminal τ).1, fun _ _ => 0, hl, hw', hc, ?_⟩
      rw [wiringJobsOfGen_eq_of_match τ D σ kQ Cinit x h hm]
      unfold wiringJobsForHist
      refine List.map_congr_left fun i _ => ?_
      exact (ws_bridgeSymJobBits_congrFactors _ _ _ _ _).symm)

end WiringTapeDecoder

end Superlinear.CompressionBridge
