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

public import Superlinear.CompressionBridge.CompressionDiagExecDefs

/-!
# Compression-to-Diag Scalar Registers and `CanonEquiv` + `qMul` Tables (`§4B.3b.0`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! #### §4B.3b.0: Additional Scalar Registers and Static `CanonEquiv` + `qMul` Tables -/

def dvEqTblPtr : ℕ := 276
def dvDescPtr : ℕ := 277
def dvWorkA : ℕ := 278
def dvWorkB : ℕ := 279
def dvWorkC : ℕ := 280
def dvWorkD : ℕ := 281
def dvWorkE : ℕ := 282
def dvWorkF : ℕ := 283
def dvWorkG : ℕ := 284
def dvWorkH : ℕ := 285
def dvCurOps2 : ℕ := 286
def dvTmpFg : ℕ := 287
def dvStepLibEq : ℕ := 288
def dvTermRet : ℕ := 289
def dvStageM : ℕ := 290
def dvStageN : ℕ := 291
def dvS0Flag : ℕ := 292
def dvRoundK : ℕ := 293

private lemma equivFinOfCardEq_val_eq {α : Type*} [Fintype α] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (h1 : Fintype.card α = m₁) (h2 : Fintype.card α = m₂) (x : α) :
    (Fintype.equivFinOfCardEq h1 x).val = (Fintype.equivFinOfCardEq h2 x).val := by
  subst hm
  rfl

noncomputable def canonIdxEquiv (kD : ℕ) : (Fin kD → ZMod 2) ≃ Fin (2 ^ kD) :=
  Fintype.equivFinOfCardEq (by simp)

lemma restIdxEquiv_val (R : RestorationData) {kD : ℕ} (hn : R.n = kD)
    (hd : R.G.d = 2 ^ kD) (v : Fin R.n → ZMod 2) :
    (R.idxEquiv v).val = (canonIdxEquiv kD (fun i => v (Fin.cast hn.symm i))).val := by
  subst hn
  dsimp only [RestorationData.idxEquiv, canonIdxEquiv]
  exact equivFinOfCardEq_val_eq hd _ _ v

noncomputable def canonSlotEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ Fin (2 ^ m) :=
  finFunctionFinEquiv (m := 2) (n := m)

lemma degExp_mono {a b : ℕ} (hab : a ≤ b) : degExp a ≤ degExp b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih => exact ih.trans (by rw [degExp_succ]; exact le_lanePackNextExp _)

def qMul6Words : List ℕ := [620, 620, 1240, 1240, 372, 372, 310, 310]

lemma qMul6Words_length : qMul6Words.length = 8 := rfl

lemma qMul6Words_mem_le : ∀ v ∈ qMul6Words, v ≤ 1240 := by
  intro v hv
  simp only [qMul6Words, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

noncomputable def canonIdxFwdWords (kD : ℕ) : List ℕ :=
  (List.finRange (2 ^ kD)).map fun v => (canonIdxEquiv kD (natToVec kD v.val)).val

noncomputable def canonIdxInvWords (kD : ℕ) : List ℕ :=
  (List.finRange (2 ^ kD)).map fun i => vecToNat ((canonIdxEquiv kD).symm i)

noncomputable def canonSlotFwdWords (m : ℕ) : List ℕ :=
  (List.finRange (2 ^ m)).map fun v => (canonSlotEquiv m (natToVec m v.val)).val

noncomputable def canonSlotInvWords (m : ℕ) : List ℕ :=
  (List.finRange (2 ^ m)).map fun i => vecToNat ((canonSlotEquiv m).symm i)

def canonSlotPairOff : ℕ → ℕ
  | 0 => 0
  | r + 1 => canonSlotPairOff r + 2 * 2 ^ degExp r

lemma canonSlotPairOff_mono {a b : ℕ} (hab : a ≤ b) :
    canonSlotPairOff a ≤ canonSlotPairOff b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih => exact le_trans ih (by dsimp [canonSlotPairOff]; omega)

noncomputable def canonSlotPairWords (r : ℕ) : List ℕ :=
  canonSlotFwdWords (degExp r) ++ canonSlotInvWords (degExp r)

lemma canonSlotPairWords_length (r : ℕ) :
    (canonSlotPairWords r).length = 2 * 2 ^ degExp r := by
  simp [canonSlotPairWords, canonSlotFwdWords, canonSlotInvWords, two_mul]

lemma canonSlotPairOff_eq_sum (k : ℕ) :
    ((List.finRange k).map fun j => (canonSlotPairWords j.val).length).sum =
      canonSlotPairOff k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last,
      canonSlotPairWords_length, canonSlotPairOff]
    have hih : ((List.finRange k).map fun x : Fin k => 2 * 2 ^ degExp x.val).sum =
        canonSlotPairOff k := by
      simpa [canonSlotPairWords_length] using ih
    rw [hih]

noncomputable def canonSlotBodyWords (s₀ : ℕ) : List ℕ :=
  (List.finRange s₀).flatMap fun r => canonSlotPairWords r.val

lemma canonSlotBodyWords_length (s₀ : ℕ) :
    (canonSlotBodyWords s₀).length = canonSlotPairOff s₀ := by
  dsimp only [canonSlotBodyWords]
  rw [List.length_flatMap, canonSlotPairOff_eq_sum]

noncomputable def canonSlotHdrWords (s₀ bodyP : ℕ) : List ℕ :=
  (List.finRange s₀).flatMap fun r =>
    [bodyP + canonSlotPairOff r.val, bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val]

lemma canonSlotHdrWords_length (s₀ bodyP : ℕ) :
    (canonSlotHdrWords s₀ bodyP).length = 2 * s₀ := by
  dsimp only [canonSlotHdrWords]
  rw [List.length_flatMap]
  have aux : ∀ l : List (Fin s₀),
      (l.map fun r => ([bodyP + canonSlotPairOff r.val,
        bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val] : List ℕ).length).sum =
      2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
      omega
  rw [aux, List.length_finRange]

noncomputable def canonEquivSize (kD s₀ : ℕ) : ℕ :=
  8 + 2 * 2 ^ kD + 2 * s₀ + canonSlotPairOff s₀

noncomputable def canonEquivWords (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ) :
    List ℕ :=
  let hdrP := eqPtr + 8 + 2 * 2 ^ EB.kD
  let bodyP := hdrP + 2 * EB.s₀
  qMul6Words ++ canonIdxFwdWords EB.kD ++ canonIdxInvWords EB.kD ++
    canonSlotHdrWords EB.s₀ bodyP ++ canonSlotBodyWords EB.s₀

lemma canonEquivWords_length (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ) :
    (canonEquivWords EB eqPtr).length = canonEquivSize EB.kD EB.s₀ := by
  dsimp only [canonEquivWords, canonEquivSize]
  simp only [List.length_append, qMul6Words_length, canonIdxFwdWords, canonIdxInvWords,
    canonSlotHdrWords_length, canonSlotBodyWords_length, List.length_map, List.length_finRange]
  omega

lemma canonEquivWords_mem_le (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ) :
    ∀ v ∈ canonEquivWords EB eqPtr,
      v ≤ max 1240 (eqPtr + canonEquivSize EB.kD EB.s₀) := by
  intro v hv
  dsimp only [canonEquivWords] at hv
  simp only [List.mem_append] at hv
  have h2k_pos : 0 < 2 ^ EB.kD := Nat.two_pow_pos EB.kD
  rcases hv with (((h1 | h2) | h3) | h4) | h5
  · exact le_trans (qMul6Words_mem_le v h1) (le_max_left _ _)
  · simp only [canonIdxFwdWords, List.mem_map, List.mem_finRange, true_and] at h2
    obtain ⟨_, rfl⟩ := h2
    exact le_trans (le_trans (Nat.le_of_lt (Fin.isLt _))
      (by dsimp [canonEquivSize]; omega)) (le_max_right _ _)
  · simp only [canonIdxInvWords, List.mem_map, List.mem_finRange, true_and] at h3
    obtain ⟨_, rfl⟩ := h3
    exact le_trans (le_trans (Nat.le_of_lt (vecToNat_lt _))
      (by dsimp [canonEquivSize]; omega)) (le_max_right _ _)
  · simp only [canonSlotHdrWords, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at h4
    obtain ⟨r, rfl | rfl⟩ := h4
    · have _ := canonSlotPairOff_mono (Nat.le_of_lt r.isLt)
      exact le_trans (by dsimp [canonEquivSize]; omega) (le_max_right _ _)
    · have hm := canonSlotPairOff_mono r.isLt
      rw [canonSlotPairOff] at hm
      exact le_trans (by dsimp [canonEquivSize]; omega) (le_max_right _ _)
  · simp only [canonSlotBodyWords, List.mem_flatMap, List.mem_finRange, true_and,
      canonSlotPairWords, List.mem_append, canonSlotFwdWords, canonSlotInvWords,
      List.mem_map] at h5
    obtain ⟨r, ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩⟩ := h5
    · have hm : degExp r.val ≤ EB.kD := (degExp_mono (Nat.le_of_lt r.isLt)).trans EB.hkD
      have hpow : 2 ^ degExp r.val ≤ 2 ^ EB.kD := Nat.pow_le_pow_right (by decide) hm
      have hlt : (canonSlotEquiv (degExp r.val) (natToVec (degExp r.val) x.val)).val <
          2 ^ EB.kD := lt_of_lt_of_le (Fin.isLt _) hpow
      exact le_trans (by dsimp [canonEquivSize]; omega) (le_max_right _ _)
    · have hm : degExp r.val ≤ EB.kD := (degExp_mono (Nat.le_of_lt r.isLt)).trans EB.hkD
      have hpow : 2 ^ degExp r.val ≤ 2 ^ EB.kD := Nat.pow_le_pow_right (by decide) hm
      have hlt : vecToNat ((canonSlotEquiv (degExp r.val)).symm x) < 2 ^ EB.kD :=
        lt_of_lt_of_le (vecToNat_lt _) hpow
      exact le_trans (by dsimp [canonEquivSize]; omega) (le_max_right _ _)

structure CanonEquivMemOK (EB : ExplicitLaneSymBlockParams)
    (eqPtr : ℕ) (wm : ℕ → ℕ) : Prop where
  qMul_eq : ∀ e : Fin 8, wm (eqPtr + e.val) = qMul6Words[e.val]'e.isLt
  idxFwd_eq : ∀ v : Fin (2 ^ EB.kD),
    wm (eqPtr + 8 + v.val) = (canonIdxEquiv EB.kD (natToVec EB.kD v.val)).val
  idxInv_eq : ∀ i : Fin (2 ^ EB.kD),
    wm (eqPtr + 8 + 2 ^ EB.kD + i.val) = vecToNat ((canonIdxEquiv EB.kD).symm i)
  slotHdr_eq : ∀ r : Fin EB.s₀,
    let bodyP := eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * EB.s₀
    wm (eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * r.val) = bodyP + canonSlotPairOff r.val ∧
    wm (eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * r.val + 1) =
      bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val
  slotFwd_eq : ∀ (r : Fin EB.s₀) (v : Fin (2 ^ degExp r.val)),
    let bodyP := eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * EB.s₀
    wm (bodyP + canonSlotPairOff r.val + v.val) =
      (canonSlotEquiv (degExp r.val) (natToVec (degExp r.val) v.val)).val
  slotInv_eq : ∀ (r : Fin EB.s₀) (i : Fin (2 ^ degExp r.val)),
    let bodyP := eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * EB.s₀
    wm (bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val + i.val) =
      vecToNat ((canonSlotEquiv (degExp r.val)).symm i)

lemma canonEquivMemOK_frame {EB : ExplicitLaneSymBlockParams} {eqPtr : ℕ}
    {wm1 wm2 : ℕ → ℕ} (hE : CanonEquivMemOK EB eqPtr wm1)
    (hfr : ∀ x, eqPtr ≤ x → x < eqPtr + canonEquivSize EB.kD EB.s₀ → wm2 x = wm1 x) :
    CanonEquivMemOK EB eqPtr wm2 := by
  have h2k_pos : 0 < 2 ^ EB.kD := Nat.two_pow_pos EB.kD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans (hE.qMul_eq e)
  · intro v
    exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans (hE.idxFwd_eq v)
  · intro i
    exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans (hE.idxInv_eq i)
  · intro r
    have hr := hE.slotHdr_eq r
    refine ⟨?_, ?_⟩
    · exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans hr.1
    · exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans hr.2
  · intro r v
    have hm := canonSlotPairOff_mono r.isLt
    rw [canonSlotPairOff] at hm
    exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans (hE.slotFwd_eq r v)
  · intro r i
    have hm := canonSlotPairOff_mono r.isLt
    rw [canonSlotPairOff] at hm
    exact (hfr _ (by omega) (by dsimp [canonEquivSize]; omega)).trans (hE.slotInv_eq r i)

private lemma list_getElem?_mid {α : Type*} (a b c : List α) {off d : ℕ}
    (hoff : a.length = off) (hd : d < b.length) :
    (a ++ b ++ c)[off + d]? = some (b[d]'hd) := by
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega)]
  have hsub : off + d - a.length = d := by omega
  rw [hsub, List.getElem?_eq_getElem hd]

private lemma list_getElem?_mid_eq {α : Type*} (L a b c : List α) {k off d : ℕ}
    (hL : L = a ++ b ++ c) (hk : k = off + d) (hoff : a.length = off) (hd : d < b.length) :
    L[k]? = some (b[d]'hd) := by
  subst hL; subst hk; exact list_getElem?_mid a b c hoff hd

lemma canonEquivMemOK_of_eq_words (EB : ExplicitLaneSymBlockParams)
    (eqPtr : ℕ) (wm : ℕ → ℕ)
    (hm : ∀ i : Fin (canonEquivWords EB eqPtr).length,
      wm (eqPtr + i.val) = (canonEquivWords EB eqPtr)[i.val]'i.isLt) :
    CanonEquivMemOK EB eqPtr wm := by
  have hlen : (canonEquivWords EB eqPtr).length = canonEquivSize EB.kD EB.s₀ :=
    canonEquivWords_length EB eqPtr
  let bodyP := eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * EB.s₀
  let s0 := qMul6Words
  let s1 := canonIdxFwdWords EB.kD
  let s2 := canonIdxInvWords EB.kD
  let s3 := canonSlotHdrWords EB.s₀ bodyP
  let s4 := canonSlotBodyWords EB.s₀
  have hl0 : s0.length = 8 := qMul6Words_length
  have hl1 : s1.length = 2 ^ EB.kD := by simp [s1, canonIdxFwdWords]
  have hl2 : s2.length = 2 ^ EB.kD := by simp [s2, canonIdxInvWords]
  have hl3 : s3.length = 2 * EB.s₀ := canonSlotHdrWords_length EB.s₀ bodyP
  have hl4 : s4.length = canonSlotPairOff EB.s₀ := canonSlotBodyWords_length EB.s₀
  have hW : canonEquivWords EB eqPtr = s0 ++ s1 ++ s2 ++ s3 ++ s4 := rfl
  have hget : ∀ (a k : ℕ), a = eqPtr + k → k < canonEquivSize EB.kD EB.s₀ →
      some (wm a) = (canonEquivWords EB eqPtr)[k]? := by
    intro a k ha hk
    subst ha
    have hk' : k < (canonEquivWords EB eqPtr).length := hk.trans_eq hlen.symm
    rw [List.getElem?_eq_getElem hk', hm ⟨k, hk'⟩]
  have hbody : ∀ (r : Fin EB.s₀) (d : ℕ) (hd : d < (canonSlotPairWords r.val).length),
      s4[canonSlotPairOff r.val + d]? = some ((canonSlotPairWords r.val)[d]'hd) := by
    intro r d hd
    have hsp := list_flatMap_split_prefix EB.s₀ (fun j => canonSlotPairWords j.val) r
    refine list_getElem?_mid_eq s4 _ (canonSlotPairWords r.val) _ hsp rfl ?_ hd
    rw [List.length_flatMap, canonSlotPairOff_eq_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    refine Option.some.inj ((hget _ e.val rfl (by dsimp [canonEquivSize]; omega)).trans ?_)
    exact list_getElem?_mid_eq (off := 0) _ [] s0 (s1 ++ s2 ++ s3 ++ s4)
      (by simp only [hW, List.nil_append, List.append_assoc]) (Nat.zero_add _).symm rfl (by omega)
  · intro v
    refine Option.some.inj ((hget _ (8 + v.val) (by omega)
      (by dsimp [canonEquivSize]; omega)).trans ?_)
    have h := list_getElem?_mid_eq (canonEquivWords EB eqPtr) s0 s1 (s2 ++ s3 ++ s4)
      (by simp only [hW, List.append_assoc]) rfl hl0 (by omega) (d := v.val)
    simpa [s1, canonIdxFwdWords] using h
  · intro i
    refine Option.some.inj ((hget _ (8 + 2 ^ EB.kD + i.val) (by omega)
      (by dsimp [canonEquivSize]; omega)).trans ?_)
    have h := list_getElem?_mid_eq (off := 8 + 2 ^ EB.kD) (d := i.val)
      (canonEquivWords EB eqPtr) (s0 ++ s1) s2 (s3 ++ s4)
      (by simp only [hW, List.append_assoc]) rfl (by simp only [List.length_append, hl0, hl1])
      (by omega)
    simpa [s2, canonIdxInvWords] using h
  · intro r
    have hhdr : ∀ (d : ℕ) (hd : d < 2),
        s3[2 * r.val + d]? = some (([bodyP + canonSlotPairOff r.val,
          bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val] : List ℕ)[d]'(by simpa using hd)) := by
      intro d hd
      have hsp := list_flatMap_split_prefix EB.s₀
        (fun r' : Fin EB.s₀ => [bodyP + canonSlotPairOff r'.val,
          bodyP + canonSlotPairOff r'.val + 2 ^ degExp r'.val]) r
      exact list_getElem?_mid_eq s3 _ _ _ hsp rfl (canonSlotHdrWords_length r.val bodyP)
        (by simpa using hd)
    have hslot : ∀ (d : ℕ) (hd : d < 2),
        some (wm (eqPtr + 8 + 2 * 2 ^ EB.kD + 2 * r.val + d)) = s3[2 * r.val + d]? := by
      intro d hd
      have hd3 : 2 * r.val + d < s3.length := by omega
      refine (hget _ (8 + 2 * 2 ^ EB.kD + (2 * r.val + d)) (by omega)
        (by dsimp [canonEquivSize]; omega)).trans ?_
      rw [list_getElem?_mid_eq _ (s0 ++ s1 ++ s2) s3 s4
        (by simp only [hW, List.append_assoc]) rfl
        (by simp only [List.length_append, hl0, hl1, hl2]; omega) hd3,
        List.getElem?_eq_getElem hd3]
    refine ⟨?_, ?_⟩
    · have h0 := (hslot 0 (by decide)).trans (hhdr 0 (by decide))
      simpa [bodyP] using Option.some.inj h0
    · have h1 := (hslot 1 (by decide)).trans (hhdr 1 (by decide))
      simpa [bodyP] using Option.some.inj h1
  · intro r v
    have hm_r := canonSlotPairOff_mono r.isLt
    rw [canonSlotPairOff] at hm_r
    have hd4 : canonSlotPairOff r.val + v.val < s4.length := by omega
    have h1 := (hget _ (8 + 2 * 2 ^ EB.kD + 2 * EB.s₀ + (canonSlotPairOff r.val + v.val))
      (by omega : bodyP + canonSlotPairOff r.val + v.val = _)
      (by dsimp [canonEquivSize]; omega)).trans
      (list_getElem?_mid_eq _ (s0 ++ s1 ++ s2 ++ s3) s4 []
        (by simp only [hW, List.append_nil]) rfl
        (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega) hd4)
    rw [← List.getElem?_eq_getElem hd4,
      hbody r v.val (by rw [canonSlotPairWords_length]; omega),
      ← List.getElem?_eq_getElem (by rw [canonSlotPairWords_length]; omega)] at h1
    dsimp only [canonSlotPairWords] at h1
    rw [List.getElem?_append_left (by simp [canonSlotFwdWords])] at h1
    simpa [bodyP, canonSlotFwdWords] using h1
  · intro r i
    have hm_r := canonSlotPairOff_mono r.isLt
    rw [canonSlotPairOff] at hm_r
    have hd4 : canonSlotPairOff r.val + (2 ^ degExp r.val + i.val) < s4.length := by omega
    have h1 := (hget _ (8 + 2 * 2 ^ EB.kD + 2 * EB.s₀ +
        (canonSlotPairOff r.val + (2 ^ degExp r.val + i.val)))
      (by omega : bodyP + canonSlotPairOff r.val + 2 ^ degExp r.val + i.val = _)
      (by dsimp [canonEquivSize]; omega)).trans
      (list_getElem?_mid_eq _ (s0 ++ s1 ++ s2 ++ s3) s4 []
        (by simp only [hW, List.append_nil]) rfl
        (by simp only [List.length_append, hl0, hl1, hl2, hl3]; omega) hd4)
    rw [← List.getElem?_eq_getElem hd4,
      hbody r (2 ^ degExp r.val + i.val) (by rw [canonSlotPairWords_length]; omega),
      ← List.getElem?_eq_getElem (by rw [canonSlotPairWords_length]; omega)] at h1
    dsimp only [canonSlotPairWords] at h1
    rw [List.getElem?_append_right (by simp [canonSlotFwdWords])] at h1
    simpa [bodyP, canonSlotFwdWords, canonSlotInvWords] using h1

noncomputable def hBuildCanonEquivTables (EB : ExplicitLaneSymBlockParams)
    (eqPtr : ℕ) : MemStmt :=
  mSeqList
    [ hAssign dvEqTblPtr (eC eqPtr),
      hWriteStaticList dvHeap (canonEquivWords EB eqPtr),
      hAssign dvHeap (eC (eqPtr + canonEquivSize EB.kD EB.s₀)) ]

lemma hBuildCanonEquivTables_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ) :
    (hBuildCanonEquivTables EB eqPtr).AllSlotsLt (2 ^ w) := by
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_allSlotsLt w dvEqTblPtr _ (by dsimp [dvEqTblPtr]; omega) h32
      (by simp [HExpr.depth]) trivial
  · exact hWriteStaticList_allSlotsLt w dvHeap h32 (by dsimp [dvHeap]; omega) _
  · exact hAssign_allSlotsLt w dvHeap _ (by dsimp [dvHeap]; omega) h32
      (by simp [HExpr.depth]) trivial

lemma hBuildCanonEquivTables_maxConst {Bnd : ℕ}
    (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ)
    (hEnd : max 1240 (eqPtr + canonEquivSize EB.kD EB.s₀) < Bnd) :
    (hBuildCanonEquivTables EB eqPtr).maxConst < Bnd := by
  have h1 : 1 < Bnd := by omega
  dsimp only [hBuildCanonEquivTables]
  refine mSeqList_maxConst_lt _ (by omega) fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [hAssign_maxConst, HExpr.maxConst]; omega
  · exact hWriteStaticList_maxConst Bnd dvHeap (canonEquivWords EB eqPtr)
      (fun v hv => lt_of_le_of_lt (canonEquivWords_mem_le EB eqPtr v hv) hEnd) h1
  · simp [hAssign_maxConst, HExpr.maxConst]; omega

lemma hBuildCanonEquivTables_noStoreOut (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ) :
    (hBuildCanonEquivTables EB eqPtr).NoStoreOut = true := by
  refine MemStmt.noStoreOut_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hAssign_noStoreOut _ _
  · exact hWriteStaticList_noStoreOut _ _
  · exact hAssign_noStoreOut _ _

noncomputable def buildCanonEquivCost (EB : ExplicitLaneSymBlockParams) : ℕ :=
  180 * canonEquivSize EB.kD EB.s₀ + 200

lemma evalMemStmt_hBuildCanonEquivTables {w R A u : ℕ} {Dc : ℕ → ℕ}
    (hw : 9 ≤ w) (EB : ExplicitLaneSymBlockParams) (eqPtr : ℕ)
    (heq300 : 300 ≤ eqPtr)
    (hEnd_w : max 1240 (eqPtr + canonEquivSize EB.kD EB.s₀) < 2 ^ w)
    (wm om : ℕ → ℕ) (rem : ℕ) (hwm : ∀ a, wm a < 2 ^ w) (hHp : wm dvHeap = eqPtr)
    (hrem : buildCanonEquivCost EB ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildCanonEquivTables EB eqPtr) wm om rem =
        some (wm', om, rem') ∧
      rem - buildCanonEquivCost EB ≤ rem' ∧
      wm' dvEqTblPtr = eqPtr ∧
      wm' dvHeap = eqPtr + canonEquivSize EB.kD EB.s₀ ∧
      CanonEquivMemOK EB eqPtr wm' ∧
      (∀ x, 32 ≤ x → x ∉ [dvEqTblPtr, dvHeap] →
        (x < eqPtr ∨ eqPtr + canonEquivSize EB.kD EB.s₀ ≤ x) → wm' x = wm x) := by
  have hlen : (canonEquivWords EB eqPtr).length = canonEquivSize EB.kD EB.s₀ :=
    canonEquivWords_length EB eqPtr
  have hptr_w : eqPtr < 2 ^ w := lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_max_right _ _)
    hEnd_w)
  have hend_w : eqPtr + (canonEquivWords EB eqPtr).length < 2 ^ w := by
    rw [hlen]; exact lt_of_le_of_lt (le_max_right _ _) hEnd_w
  obtain ⟨wm1, rem1, hev1, hrem1, hv1, hfr1⟩ := evalMemStmt_hAssign (dst := dvEqTblPtr)
    (e := eC eqPtr) (om := om) (rem := rem) (by omega) (by simp [HExpr.depth])
    trivial hwm trivial (evalHExpr_const hptr_w)
    (by dsimp [hExprCost, buildCanonEquivCost] at hrem ⊢; omega)
  have hwm1_lt := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have h1_hp : wm1 dvHeap = eqPtr :=
    (hfr1 dvHeap (by dsimp [dvHeap]; omega) (by decide)).trans hHp
  obtain ⟨wm2, rem2, hev2, hrem2, _, hv2_mem, hfr2⟩ :=
    evalMemStmt_hWriteStaticList (by omega) dvHeap (by dsimp [dvHeap]; omega)
      (canonEquivWords EB eqPtr) wm1 om eqPtr rem1 hwm1_lt h1_hp (by omega) hend_w
      (Or.inl (by dsimp [dvHeap]; omega))
      (fun v hv => lt_of_le_of_lt (canonEquivWords_mem_le EB eqPtr v hv) hEnd_w)
      (by rw [hlen]; dsimp [buildCanonEquivCost, hExprCost] at *; omega)
  have hwm2_lt := (evalMemStmt_props w R A u Dc (by omega) rem1 _ wm1 om wm2 om rem2 hev2
    hwm1_lt).2
  have hend_only_w : eqPtr + canonEquivSize EB.kD EB.s₀ < 2 ^ w :=
    lt_of_le_of_lt (le_max_right _ _) hEnd_w
  obtain ⟨wm3, rem3, hev3, hrem3, hv3, hfr3⟩ := evalMemStmt_hAssign (dst := dvHeap)
    (e := eC (eqPtr + canonEquivSize EB.kD EB.s₀)) (om := om) (rem := rem2) (by omega)
    (by simp [HExpr.depth]) trivial hwm2_lt trivial (evalHExpr_const hend_only_w)
    (by rw [hlen] at hrem2; dsimp [buildCanonEquivCost, hExprCost] at hrem hrem1 hrem2 ⊢; omega)
  have hev123 : evalMemStmt w R A u Dc (hBuildCanonEquivTables EB eqPtr) wm om rem =
      some (wm3, om, rem3) :=
    hMemStmt_seq_eq (by omega) hwm hev1 (hMemStmt_seq_eq (by omega) hwm1_lt hev2 hev3)
  refine ⟨wm3, rem3, hev123, ?_, ?_, hv3, ?_, ?_⟩
  · rw [hlen] at hrem2; dsimp [buildCanonEquivCost, hExprCost] at hrem hrem1 hrem2 hrem3 ⊢; omega
  · have h3_eq : wm3 dvEqTblPtr = wm2 dvEqTblPtr :=
      hfr3 dvEqTblPtr (by dsimp [dvEqTblPtr]; omega) (by decide)
    have h2_eq : wm2 dvEqTblPtr = wm1 dvEqTblPtr :=
      hfr2 dvEqTblPtr (by dsimp [dvEqTblPtr]; omega) (by decide)
        (Or.inl (by dsimp [dvEqTblPtr]; omega))
    rw [h3_eq, h2_eq, hv1]
  · refine canonEquivMemOK_of_eq_words EB eqPtr wm3 fun i => ?_
    have hi_rg : eqPtr + i.val ≠ dvHeap := by dsimp [dvHeap]; omega
    have h3_i := hfr3 (eqPtr + i.val) (by omega) hi_rg
    exact h3_i.trans (hv2_mem i)
  · intro x hx hnot hrg
    have h3 := hfr3 x hx (fun h => hnot (by simp [h]))
    have h2 := hfr2 x hx (fun h => hnot (by simp [h])) (by
      rw [hlen]; exact hrg)
    have h1 := hfr1 x hx (fun h => hnot (by simp [h]))
    rw [h3, h2, h1]

end MemStmtDiag

end Superlinear.CompressionBridge
