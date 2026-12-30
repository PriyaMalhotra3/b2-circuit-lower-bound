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

/-!
# T4: Li–Yang `B_2` Restriction, Stage Induction, and Model Transfer `(T1)`

Proves the three `T4` specifications of `Challenge.lean`:
- `b2_restriction_size_le_succ`: pinning `k` inputs of a size-`s` `B_2` circuit leaves a circuit
  of size `≤ s + 1` on the remaining `n ≥ 1` inputs.
- `t4_stage_induction_all_covered`: stage-by-stage coverage induction for a `T4` verifier.
- `t4_transfer_theorem_T1`: end-to-end Model Transfer `(T1)`.

The core construction `pinCircuit` routes every input of a circuit `C : B2Circuit N` through a
map `σ : Fin N → Fin n ⊕ Bool` (live input or hardwired constant). Each original gate is copied,
reading live wires directly and hardcoding pinned constants into its truth table (a pinned wire
is replaced by the dummy live wire `0`, which needs `n ≥ 1`). One extra output gate applies the
same correction to the original output wire, so the result has `C.numGates + 1` gates.
-/

@[expose] public section

namespace ModelTransfer

/-! ### Wire-level evaluation lemmas -/

/-- Value of gate `g` of `C` on input `x`, evaluating its two input wires recursively. -/
def B2Circuit.gateVal {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) (g : Fin C.numGates) :
    Bool :=
  (C.gates g).tt
    (C.evalWire x ⟨(C.gates g).in1.val, by
      have h1 := (C.gates g).in1.isLt; have h2 := g.isLt; omega⟩)
    (C.evalWire x ⟨(C.gates g).in2.val, by
      have h1 := (C.gates g).in2.isLt; have h2 := g.isLt; omega⟩)

theorem B2Circuit.evalWire_of_lt {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) {w : ℕ}
    (hw : w < n + C.numGates) (h : w < n) : C.evalWire x ⟨w, hw⟩ = x ⟨w, h⟩ := by
  rw [B2Circuit.evalWire, dif_pos h]

theorem B2Circuit.evalWire_of_ge {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) {w : ℕ}
    (hw : w < n + C.numGates) (h : n ≤ w) :
    C.evalWire x ⟨w, hw⟩ = C.gateVal x ⟨w - n, by omega⟩ := by
  rw [B2Circuit.evalWire, dif_neg (by omega)]
  rfl

theorem B2Circuit.evalWire_congr {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) {v v' : ℕ}
    (hv : v < n + C.numGates) (e : v = v') :
    C.evalWire x ⟨v, hv⟩ = C.evalWire x ⟨v', e ▸ hv⟩ := by
  subst e
  rfl

theorem B2Circuit.evalWire_of_gate {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) {w : ℕ}
    (hw : w < n + C.numGates) (g : Fin C.numGates) (G : B2Gate (n + g.val))
    (hG : C.gates g = G) (hg : n + g.val = w) :
    C.evalWire x ⟨w, hw⟩ =
      G.tt (C.evalWire x ⟨G.in1.val, by have h1 := G.in1.isLt; omega⟩)
        (C.evalWire x ⟨G.in2.val, by have h1 := G.in2.isLt; omega⟩) := by
  have hg' : (⟨w - n, by omega⟩ : Fin C.numGates) = g :=
    Fin.ext (show w - n = g.val by omega)
  rw [C.evalWire_of_ge x hw (by omega), hg']
  subst hG
  rfl

/-! ### Pinning inputs of a `B_2` circuit -/

/-- Wire of the pinned circuit that carries original wire `w`. -/
def pinSrc {N n : ℕ} (σ : Fin N → Fin n ⊕ Bool) (w : ℕ) : ℕ :=
  if h : w < N then Sum.elim (fun j : Fin n => j.val) (fun _ => 0) (σ ⟨w, h⟩) else w - N + n

/-- Correction applied to the bit read from wire `pinSrc σ w` (hardcodes pinned constants). -/
def pinFix {N n : ℕ} (σ : Fin N → Fin n ⊕ Bool) (w : ℕ) (b : Bool) : Bool :=
  if h : w < N then Sum.elim (fun _ => b) id (σ ⟨w, h⟩) else b

/-- Input assignment seen by the original circuit when the live inputs are `x`. -/
def pinInput {N n : ℕ} (σ : Fin N → Fin n ⊕ Bool) (x : Fin n → Bool) (i : Fin N) : Bool :=
  Sum.elim x id (σ i)

theorem pinSrc_lt {N n g w : ℕ} (hn : 1 ≤ n) (σ : Fin N → Fin n ⊕ Bool) (hw : w < N + g) :
    pinSrc σ w < n + g := by
  unfold pinSrc
  split_ifs with h
  · cases σ ⟨w, h⟩ with
    | inl j =>
      have := j.isLt
      simp only [Sum.elim_inl]
      omega
    | inr c =>
      simp only [Sum.elim_inr]
      omega
  · omega

theorem pinSrc_inl {N n w : ℕ} (σ : Fin N → Fin n ⊕ Bool) (h : w < N) {j : Fin n}
    (hσ : σ ⟨w, h⟩ = Sum.inl j) : pinSrc σ w = j.val := by
  rw [pinSrc, dif_pos h, hσ, Sum.elim_inl]

theorem pinSrc_ge {N n w : ℕ} (σ : Fin N → Fin n ⊕ Bool) (h : N ≤ w) :
    pinSrc σ w = w - N + n := by
  rw [pinSrc, dif_neg (by omega)]

theorem pinFix_inl {N n w : ℕ} (σ : Fin N → Fin n ⊕ Bool) (h : w < N) {j : Fin n}
    (hσ : σ ⟨w, h⟩ = Sum.inl j) (b : Bool) : pinFix σ w b = b := by
  rw [pinFix, dif_pos h, hσ, Sum.elim_inl]

theorem pinFix_inr {N n w : ℕ} (σ : Fin N → Fin n ⊕ Bool) (h : w < N) {c : Bool}
    (hσ : σ ⟨w, h⟩ = Sum.inr c) (b : Bool) : pinFix σ w b = c := by
  rw [pinFix, dif_pos h, hσ, Sum.elim_inr, id_eq]

theorem pinFix_ge {N n w : ℕ} (σ : Fin N → Fin n ⊕ Bool) (h : N ≤ w) (b : Bool) :
    pinFix σ w b = b := by
  rw [pinFix, dif_neg (by omega)]

/-- Gate `G` of the original circuit rewired into the pinned circuit. -/
def pinGate {N n g : ℕ} (hn : 1 ≤ n) (σ : Fin N → Fin n ⊕ Bool) (G : B2Gate (N + g)) :
    B2Gate (n + g) where
  in1 := ⟨pinSrc σ G.in1.val, pinSrc_lt hn σ G.in1.isLt⟩
  in2 := ⟨pinSrc σ G.in2.val, pinSrc_lt hn σ G.in2.isLt⟩
  tt a b := G.tt (pinFix σ G.in1.val a) (pinFix σ G.in2.val b)

/-- Final output gate of the pinned circuit, correcting the original output wire. -/
def pinOutGate {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N) (σ : Fin N → Fin n ⊕ Bool) (g : ℕ)
    (hg : C.numGates ≤ g) : B2Gate (n + g) where
  in1 := ⟨pinSrc σ C.out.val, pinSrc_lt hn σ (by have := C.out.isLt; omega)⟩
  in2 := ⟨pinSrc σ C.out.val, pinSrc_lt hn σ (by have := C.out.isLt; omega)⟩
  tt a _ := pinFix σ C.out.val a

/-- Circuit on `n` inputs obtained from `C` by routing each input through `σ`. -/
def pinCircuit {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N) (σ : Fin N → Fin n ⊕ Bool) :
    B2Circuit n where
  numGates := C.numGates + 1
  gates g :=
    if h : g.val < C.numGates then pinGate hn σ (C.gates ⟨g.val, h⟩)
    else pinOutGate hn C σ g.val (by omega)
  out := ⟨n + C.numGates, by omega⟩

theorem pinCircuit_numGates {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) : (pinCircuit hn C σ).numGates = C.numGates + 1 :=
  rfl

theorem pinCircuit_gates_lt {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) (g : Fin (pinCircuit hn C σ).numGates)
    (h : g.val < C.numGates) :
    (pinCircuit hn C σ).gates g = pinGate hn σ (C.gates ⟨g.val, h⟩) :=
  dif_pos h

theorem pinCircuit_gates_out {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) (hg : C.numGates < (pinCircuit hn C σ).numGates) :
    (pinCircuit hn C σ).gates ⟨C.numGates, hg⟩ = pinOutGate hn C σ C.numGates le_rfl :=
  dif_neg (lt_irrefl _)

theorem pinCircuit_evalWire {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) (x : Fin n → Bool) (w : ℕ) (hw : w < N + C.numGates) :
    pinFix σ w ((pinCircuit hn C σ).evalWire x ⟨pinSrc σ w, by
        rw [pinCircuit_numGates]; have := pinSrc_lt hn σ hw; omega⟩) =
      C.evalWire (pinInput σ x) ⟨w, hw⟩ := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases hN : w < N
  · cases hσ : σ ⟨w, hN⟩ with
    | inl j =>
      rw [pinFix_inl σ hN hσ, (pinCircuit hn C σ).evalWire_congr x _ (pinSrc_inl σ hN hσ),
        (pinCircuit hn C σ).evalWire_of_lt x _ j.isLt, C.evalWire_of_lt _ _ hN]
      simp only [pinInput, hσ, Sum.elim_inl, Fin.eta]
    | inr c =>
      rw [pinFix_inr σ hN hσ, C.evalWire_of_lt _ _ hN]
      simp only [pinInput, hσ, Sum.elim_inr, id_eq]
  · have hNw : N ≤ w := by omega
    have hg : w - N < C.numGates := by omega
    have hg' : w - N < (pinCircuit hn C σ).numGates := by
      rw [pinCircuit_numGates]; omega
    rw [pinFix_ge σ hNw, (pinCircuit hn C σ).evalWire_congr x _ (pinSrc_ge σ hNw),
      (pinCircuit hn C σ).evalWire_of_gate x _ ⟨w - N, hg'⟩
        (pinGate hn σ (C.gates ⟨w - N, hg⟩)) (pinCircuit_gates_lt hn C σ ⟨w - N, hg'⟩ hg)
        (show n + (w - N) = w - N + n by omega),
      C.evalWire_of_gate (pinInput σ x) hw ⟨w - N, hg⟩ _ rfl
        (show N + (w - N) = w by omega)]
    have h1 : (C.gates ⟨w - N, hg⟩).in1.val < N + (w - N) := (C.gates ⟨w - N, hg⟩).in1.isLt
    have h2 : (C.gates ⟨w - N, hg⟩).in2.val < N + (w - N) := (C.gates ⟨w - N, hg⟩).in2.isLt
    exact congrArg₂ (C.gates ⟨w - N, hg⟩).tt (ih _ (by omega) (by omega))
      (ih _ (by omega) (by omega))

theorem pinCircuit_eval {N n : ℕ} (hn : 1 ≤ n) (C : B2Circuit N)
    (σ : Fin N → Fin n ⊕ Bool) (x : Fin n → Bool) :
    (pinCircuit hn C σ).eval x = C.eval (pinInput σ x) := by
  have hg : C.numGates < (pinCircuit hn C σ).numGates := by
    rw [pinCircuit_numGates]; omega
  have hw : n + C.numGates < n + (pinCircuit hn C σ).numGates := by omega
  change (pinCircuit hn C σ).evalWire x ⟨n + C.numGates, hw⟩ = C.evalWire (pinInput σ x) C.out
  rw [(pinCircuit hn C σ).evalWire_of_gate x hw ⟨C.numGates, hg⟩
    (pinOutGate hn C σ C.numGates le_rfl) (pinCircuit_gates_out hn C σ hg) rfl]
  exact pinCircuit_evalWire hn C σ x C.out.val C.out.isLt

/-! ### Restriction and `T4` verifier pinning -/

/-- Li–Yang `B_2` restriction lemma: pinning `k` inputs in a size-`s` circuit leaves a `B_2`
circuit on the remaining `n ≥ 1` inputs with at most `s + 1` gates. -/
theorem b2_restriction_size_le_succ {n k s : ℕ} (hn : 1 ≤ n)
    (C : B2Circuit (n + k)) (hs : C.numGates ≤ s) (p : Fin k → Bool) :
    B2SizeLe (fun x : Fin n → Bool => C.eval (vecConcat x p)) (s + 1) := by
  let σ : Fin (n + k) → Fin n ⊕ Bool := fun i =>
    if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr (p ⟨i.val - n, by omega⟩)
  have hσ : ∀ x : Fin n → Bool, pinInput σ x = vecConcat x p := by
    intro x
    funext i
    by_cases h : i.val < n
    · simp only [pinInput, σ, vecConcat, dif_pos h, Sum.elim_inl]
    · simp only [pinInput, σ, vecConcat, dif_neg h, Sum.elim_inr, id_eq]
  refine ⟨pinCircuit hn C σ, ?_, fun x => ?_⟩
  · rw [pinCircuit_numGates]; omega
  · rw [pinCircuit_eval, hσ]

/-- Pinning map fixing the mode bit and the parameter bits of a `T4` verifier circuit. -/
def verifierPin {nPay J nParam : ℕ} (mode : Bool) (pbits : Fin J → Fin nParam → Bool) :
    Fin (1 + (nPay + J * nParam)) → Fin nPay ⊕ Bool := fun i =>
  if h0 : i.val < 1 then Sum.inr mode
  else if h : i.val < 1 + nPay then Sum.inl ⟨i.val - 1, by omega⟩
  else Sum.inr (packParams pbits ⟨i.val - (1 + nPay), by have := i.isLt; omega⟩)

theorem pinInput_verifierPin {nPay J nParam : ℕ} (mode : Bool)
    (pbits : Fin J → Fin nParam → Bool) (pay : Fin nPay → Bool) :
    pinInput (verifierPin mode pbits) pay =
      vecConcat (fun _ : Fin 1 => mode) (vecConcat pay (packParams pbits)) := by
  funext i
  by_cases h0 : i.val < 1
  · simp only [pinInput, verifierPin, vecConcat, dif_pos h0, Sum.elim_inr, id_eq]
  · by_cases h1 : i.val < 1 + nPay
    · have h1' : i.val - 1 < nPay := by omega
      simp only [pinInput, verifierPin, vecConcat, dif_neg h0, dif_pos h1, dif_pos h1',
        Sum.elim_inl]
    · have h1' : ¬ i.val - 1 < nPay := by omega
      simp only [pinInput, verifierPin, vecConcat, dif_neg h0, dif_neg h1, dif_neg h1',
        Sum.elim_inr, id_eq, Nat.sub_sub]

theorem verifier_sizeLe {J nPay nParam s : ℕ} (hnPay : 1 ≤ nPay)
    (verifyFn : Bool → (Fin nPay → Bool) → (Fin J → Fin nParam → Bool) → Bool)
    (C_B : B2Circuit (1 + (nPay + J * nParam))) (hCB_size : C_B.numGates ≤ s)
    (hCB_eval : ∀ (mode : Bool) (pay : Fin nPay → Bool) (pbits : Fin J → Fin nParam → Bool),
      C_B.eval (vecConcat (fun _ : Fin 1 => mode) (vecConcat pay (packParams pbits))) =
        verifyFn mode pay pbits)
    (mode : Bool) (pbits : Fin J → Fin nParam → Bool) :
    ∃ C : B2Circuit nPay, C.numGates ≤ s + 1 ∧
      ∀ pay : Fin nPay → Bool, C.eval pay = verifyFn mode pay pbits := by
  refine ⟨pinCircuit hnPay C_B (verifierPin mode pbits), ?_, fun pay => ?_⟩
  · rw [pinCircuit_numGates]; omega
  · rw [pinCircuit_eval, pinInput_verifierPin, hCB_eval]

/-! ### Stage induction and Model Transfer `(T1)` -/

/-- `T4` stage-by-stage coverage induction: any `B_2` circuit of size `s < S` computing `T4`
forces every stage `0 .. J - 1` to be covered, yielding valid parameters across all `J` stages. -/
theorem t4_stage_induction_all_covered {J m nPay nParam s S : ℕ} {α : Type*}
    {Param : Type*} (hnPay : 1 ≤ nPay) (hs : s + 1 ≤ S)
    (verifyFn : Bool → (Fin nPay → Bool) → (Fin J → Fin nParam → Bool) → Bool)
    (encodeMode0 : Fin J → α → Fin m → (Fin nPay → Bool))
    (encodeParam : Param → Fin nParam → Bool)
    (target : Fin J → α → Fin m → Bool)
    (H_N : (Fin nPay → Bool) → Bool)
    (GoodParam : Fin J → Param → Prop)
    (hV : IsT4Verifier verifyFn encodeMode0 encodeParam target H_N GoodParam)
    (hdummy : Param)
    (hstep : ∀ j : ℕ, StageCovered S encodeMode0 target j →
      (hj : j < J) → ∃ p : Param, GoodParam ⟨j, hj⟩ p)
    (C_B : B2Circuit (1 + (nPay + J * nParam))) (hCB_size : C_B.numGates ≤ s)
    (hCB_eval : ∀ (mode : Bool) (pay : Fin nPay → Bool) (pbits : Fin J → Fin nParam → Bool),
      C_B.eval (vecConcat (fun _ : Fin 1 => mode) (vecConcat pay (packParams pbits))) =
        verifyFn mode pay pbits) :
    StageCovered S encodeMode0 target J ∧ ∃ params : Fin J → Param, ∀ i : Fin J,
      GoodParam i (params i) := by
  have key : ∀ j : ℕ, j ≤ J → StageCovered S encodeMode0 target j ∧
      ∃ params : Fin J → Param, ∀ i : Fin J, i.val < j → GoodParam i (params i) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨⟨0, fun g => g.elim0, ⟨0, by omega⟩⟩, Nat.zero_le _, ?_⟩, fun _ => hdummy, ?_⟩
      · intro i x k hi
        exact absurd hi (Nat.not_lt_zero _)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero _)
    | succ j ih =>
      intro hjJ
      have hj : j < J := by omega
      obtain ⟨hcov, params, hgood⟩ := ih (by omega)
      obtain ⟨pj, hpj⟩ := hstep j hcov hj
      let params' : Fin J → Param := fun i =>
        if i.val < j then params i else if i.val = j then pj else hdummy
      have hgood' : ∀ i : Fin J, i.val ≤ j → GoodParam i (params' i) := by
        intro i hi
        by_cases hlt : i.val < j
        · have hp : params' i = params i := if_pos hlt
          rw [hp]
          exact hgood i hlt
        · have heq : i = ⟨j, hj⟩ := Fin.ext (show i.val = j by omega)
          subst heq
          have hp : params' ⟨j, hj⟩ = pj := by simp [params']
          rw [hp]
          exact hpj
      obtain ⟨C, hC, hCeval⟩ := verifier_sizeLe hnPay verifyFn C_B hCB_size hCB_eval false
        (fun t => encodeParam (params' t))
      refine ⟨⟨C, by omega, fun i x k hi => ?_⟩, params', fun i hi => hgood' i (by omega)⟩
      rw [hCeval]
      exact hV.1 j params' hgood' i x k (by omega)
  obtain ⟨hcov, params, hgood⟩ := key J le_rfl
  exact ⟨hcov, params, fun i => hgood i i.isLt⟩

/-- End-to-end Model Transfer `(T1)`: bounded `B_2` complexity of `T4` verifier `B_N` transfers
exact `H_N` computation to a `B_2` circuit of size `≤ s + 1`. -/
theorem t4_transfer_theorem_T1 {J m nPay nParam s S : ℕ} {α : Type*}
    {Param : Type*} (hnPay : 1 ≤ nPay) (hs : s + 1 ≤ S)
    (verifyFn : Bool → (Fin nPay → Bool) → (Fin J → Fin nParam → Bool) → Bool)
    (encodeMode0 : Fin J → α → Fin m → (Fin nPay → Bool))
    (encodeParam : Param → Fin nParam → Bool)
    (target : Fin J → α → Fin m → Bool)
    (H_N : (Fin nPay → Bool) → Bool)
    (GoodParam : Fin J → Param → Prop)
    (hV : IsT4Verifier verifyFn encodeMode0 encodeParam target H_N GoodParam)
    (hdummy : Param)
    (hstep : ∀ j : ℕ, StageCovered S encodeMode0 target j →
      (hj : j < J) → ∃ p : Param, GoodParam ⟨j, hj⟩ p)
    (C_B : B2Circuit (1 + (nPay + J * nParam))) (hCB_size : C_B.numGates ≤ s)
    (hCB_eval : ∀ (mode : Bool) (pay : Fin nPay → Bool) (pbits : Fin J → Fin nParam → Bool),
      C_B.eval (vecConcat (fun _ : Fin 1 => mode) (vecConcat pay (packParams pbits))) =
        verifyFn mode pay pbits) :
    B2SizeLe H_N (s + 1) := by
  obtain ⟨_, params, hgood⟩ := t4_stage_induction_all_covered hnPay hs verifyFn encodeMode0
    encodeParam target H_N GoodParam hV hdummy hstep C_B hCB_size hCB_eval
  obtain ⟨C, hC, hCeval⟩ := verifier_sizeLe hnPay verifyFn C_B hCB_size hCB_eval true
    (fun t => encodeParam (params t))
  exact ⟨C, hC, fun x => (hCeval x).trans (hV.2 params hgood x)⟩

end ModelTransfer
