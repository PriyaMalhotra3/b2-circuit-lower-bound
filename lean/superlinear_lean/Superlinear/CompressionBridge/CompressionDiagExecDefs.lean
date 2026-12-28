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

public import Superlinear.CompressionBridge.CompressionDiagTables

/-!
# Compression-to-Diag Shared `OpsArrMem`, `StepDescMem`, and `FGMem` (`§4B.3a–b`)
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! #### §4B.3a: Generic `OpsArrMem`, `StepDescMem`, and `hExecFlatStep` -/

lemma symOpsMem_append_eq {wm : ℕ → ℕ} {p hpLo hpHi : ℕ} {xs ys : List SymOp}
    (hx : SymOpsMem wm p hpLo hpHi xs)
    (hy : SymOpsMem wm (p + 7 * xs.length) hpLo hpHi ys) :
    SymOpsMem wm p hpLo hpHi (xs ++ ys) := by
  intro k
  by_cases hlt : k.val < xs.length
  · have h1 := hx ⟨k.val, hlt⟩
    simpa [List.getElem_append_left hlt] using h1
  · have hyk : k.val - xs.length < ys.length := by
      have hk : k.val < xs.length + ys.length := k.isLt.trans_eq List.length_append
      omega
    have h2 := hy ⟨k.val - xs.length, hyk⟩
    have heq : p + 7 * xs.length + 7 * (k.val - xs.length) = p + 7 * k.val := by omega
    rw [heq] at h2
    simpa [List.getElem_append_right (by omega : xs.length ≤ k.val)] using h2

lemma symOpsMem_take_snoc {wm : ℕ → ℕ} {p hpLo hpHi : ℕ} {ops : List SymOp}
    {q : ℕ} (hq : q < ops.length)
    (hpref : SymOpsMem wm p hpLo hpHi ((ops.take q).map (fun x => x)))
    (hcur : SymOpMem wm (p + 7 * q) ops[q] hpLo hpHi) :
    SymOpsMem wm p hpLo hpHi (ops.take (q + 1)) := by
  have htake : ops.take (q + 1) = ops.take q ++ [ops[q]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hq]; rfl
  rw [htake]
  refine symOpsMem_append_eq (by simpa using hpref) ?_
  intro k
  have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  have hqlen : (ops.take q).length = q := List.length_take_of_le (Nat.le_of_lt hq)
  rw [hqlen]
  simpa [hk0] using hcur

def OpsArrMem (wm : ℕ → ℕ) (opsPtr numV : ℕ)
    {sh : FGShape} (cV : Fin numV ≃ sh.Pos) {S : CanonSlots sh}
    {F : sh.Factors} {lib : List TermCircuit} (C : CanonSymFactors S F lib)
    (hpLo hpHi : ℕ) : Prop :=
  ∀ i : Fin numV,
    let p := C.p (cV i)
    let row := opsPtr + 4 * i.val
    wm row = p.numIn ∧
    wm (row + 1) = p.numHid ∧
    hpLo ≤ wm (row + 2) ∧
    wm (row + 2) + 7 * p.ops.length ≤ hpHi ∧
    SymOpsMem wm (wm (row + 2)) hpLo hpHi p.ops ∧
    wm (row + 3) = p.ops.length

lemma opsArrMem_mono {wm : ℕ → ℕ} {opsPtr numV : ℕ} {sh : FGShape} (cV : Fin numV ≃ sh.Pos)
    {S : CanonSlots sh} {F : sh.Factors} {lib : List TermCircuit}
    {C : CanonSymFactors S F lib} {lo1 hi1 lo2 hi2 : ℕ}
    (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (hO : OpsArrMem wm opsPtr numV cV C lo1 hi1) :
    OpsArrMem wm opsPtr numV cV C lo2 hi2 := by
  intro i
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hO i
  exact ⟨r0, r1, le_trans h1 r2, le_trans r3 h2, symOpsMem_mono h1 h2 r4, r5⟩

lemma opsArrMem_frame {wm wm' : ℕ → ℕ} {opsPtr numV : ℕ}
    {sh : FGShape} (cV : Fin numV ≃ sh.Pos) {S : CanonSlots sh}
    {F : sh.Factors} {lib : List TermCircuit} {C : CanonSymFactors S F lib}
    {hpLo hpHi : ℕ} (hO : OpsArrMem wm opsPtr numV cV C hpLo hpHi)
    (hRow : ∀ x, opsPtr ≤ x → x < opsPtr + 4 * numV → wm' x = wm x)
    (hHp : ∀ x, hpLo ≤ x → x < hpHi → wm' x = wm x) :
    OpsArrMem wm' opsPtr numV cV C hpLo hpHi := by
  intro i
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hO i
  have hrow : ∀ d < 4, wm' (opsPtr + 4 * i.val + d) = wm (opsPtr + 4 * i.val + d) :=
    fun d hd => hRow _ (by omega) (by omega)
  refine ⟨(hrow 0 (by decide)).trans r0, (hrow 1 (by decide)).trans r1,
    by rw [hrow 2 (by decide)]; exact r2, by rw [hrow 2 (by decide)]; exact r3, ?_,
    (hrow 3 (by decide)).trans r5⟩
  rw [hrow 2 (by decide)]
  exact symOpsMem_frame r4 (fun x hlo hhi => hHp x (by omega) (by omega))
    (fun x hlo hhi => hHp x hlo hhi)

def StepDescMem (wm : ℕ → ℕ) (descPtr numW : ℕ)
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {libEq : ℕ} (St : FlatStep D S S' lib libEq)
    {numV : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    (hpLo hpHi : ℕ) : Prop :=
  ∀ wIdx : Fin numW,
    let w := cW wIdx
    let d := descPtr + 7 * wIdx.val
    let pK := St.pK w
    let ch := St.children w
    wm d = S'.nBits w ∧
    wm (d + 1) = St.τ w ∧
    wm (d + 2) = pK.numHid ∧
    (0 < pK.ops.length →
      hpLo ≤ wm (d + 3) ∧ wm (d + 3) + 7 * pK.ops.length ≤ hpHi ∧
      SymOpsMem wm (wm (d + 3)) hpLo hpHi pK.ops) ∧
    wm (d + 4) = pK.ops.length ∧
    wm (d + 5) = ch.length ∧
    (0 < ch.length →
      hpLo ≤ wm (d + 6) ∧ wm (d + 6) + 3 * ch.length ≤ hpHi ∧
      ∀ i : Fin ch.length,
        let c := wm (d + 6) + 3 * i.val
        let cp := St.copies w i
        wm c = (oldCV.symm (ch[i.val]'i.isLt).1).val ∧
        (0 < cp.length → hpLo ≤ wm (c + 1) ∧ wm (c + 1) + 3 * cp.length ≤ hpHi ∧
          ∀ j : Fin cp.length,
            let r := cp[j.val]'j.isLt
            let p := wm (c + 1) + 3 * j.val
            wm p = r.1 ∧ wm (p + 1) = r.2.1 ∧ wm (p + 2) = r.2.2) ∧
        wm (c + 2) = cp.length)

lemma stepDescMem_frame {wm wm' : ℕ → ℕ} {descPtr numW : ℕ}
    {sh sh' : FGShape} {D : LocalData sh sh'} {S : CanonSlots sh} {S' : CanonSlots sh'}
    {lib : List TermCircuit} {libEq : ℕ} {St : FlatStep D S S' lib libEq}
    {numV : ℕ} (oldCV : Fin numV ≃ sh.Pos) (cW : Fin numW ≃ sh'.Pos)
    {hpLo hpHi : ℕ} (hD : StepDescMem wm descPtr numW St oldCV cW hpLo hpHi)
    (hRow : ∀ x, descPtr ≤ x → x < descPtr + 7 * numW → wm' x = wm x)
    (hHp : ∀ x, hpLo ≤ x → x < hpHi → wm' x = wm x) :
    StepDescMem wm' descPtr numW St oldCV cW hpLo hpHi := by
  intro wIdx
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := hD wIdx
  have hr : ∀ k < 7, wm' (descPtr + 7 * wIdx.val + k) = wm (descPtr + 7 * wIdx.val + k) :=
    fun k hk => hRow _ (by omega) (by omega)
  refine ⟨(hr 0 (by decide)).trans d0, (hr 1 (by decide)).trans d1,
    (hr 2 (by decide)).trans d2, ?_, (hr 4 (by decide)).trans d4,
    (hr 5 (by decide)).trans d5, ?_⟩
  · intro hpK
    obtain ⟨a, b, c⟩ := d3 hpK
    rw [hr 3 (by decide)]
    exact ⟨a, b, symOpsMem_frame c (fun x hlo hhi => hHp x (by omega) (by omega))
      (fun x hlo hhi => hHp x hlo hhi)⟩
  · intro hch
    obtain ⟨a, b, ci⟩ := d6 hch
    rw [hr 6 (by decide)]
    refine ⟨a, b, fun i => ?_⟩
    obtain ⟨c0, c1, c2⟩ := ci i
    have hce : ∀ k < 3, wm' (wm (descPtr + 7 * wIdx.val + 6) + 3 * i.val + k) =
        wm (wm (descPtr + 7 * wIdx.val + 6) + 3 * i.val + k) :=
      fun k hk => hHp _ (by omega) (by omega)
    refine ⟨(hce 0 (by decide)).trans c0, ?_, (hce 2 (by decide)).trans c2⟩
    intro hcp
    obtain ⟨p0, p1, p2⟩ := c1 hcp
    rw [hce 1 (by decide)]
    refine ⟨p0, p1, fun j => ?_⟩
    obtain ⟨j0, j1, j2⟩ := p2 j
    have hpe : ∀ k < 3,
        wm' (wm (wm (descPtr + 7 * wIdx.val + 6) + 3 * i.val + 1) + 3 * j.val + k) =
        wm (wm (wm (descPtr + 7 * wIdx.val + 6) + 3 * i.val + 1) + 3 * j.val + k) :=
      fun k hk => hHp _ (by omega) (by omega)
    exact ⟨(hpe 0 (by decide)).trans j0, (hpe 1 (by decide)).trans j1,
      (hpe 2 (by decide)).trans j2⟩


/-! #### §4B.3b: Generic `FGMem` and `FlatStep` Builders -/

def dvCurFg : ℕ := 270
def dvNextFg : ℕ := 271
def dvPieceArr : ℕ := 272
def dvSubstArr : ℕ := 273
def dvPlanPtr : ℕ := 274
def dvK275 : ℕ := 275

def canonPosEquiv (cf : CanonCfg) : Fin (cf.nX * 2 ^ cf.G.L) ≃ cf.G.Pos :=
  (canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _)).trans
    (Equiv.prodCongr cf.eX (finVecEquiv cf.G.L).symm)

lemma canonPosEquiv_apply (cf : CanonCfg) (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) :
    canonPosEquiv cf ⟨ix.val * 2 ^ cf.G.L + ig.val, by
      have := ix.isLt; have := ig.isLt
      nlinarith⟩ = (cf.eX ix, (finVecEquiv cf.G.L).symm ig) := by
  dsimp only [canonPosEquiv, canonFinMulEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have h2L : 0 < 2 ^ cf.G.L := Nat.two_pow_pos _
  have hdiv : (ix.val * 2 ^ cf.G.L + ig.val) / 2 ^ cf.G.L = ix.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h2L, Nat.div_eq_of_lt ig.isLt, Nat.add_zero]
  have hmod : (ix.val * 2 ^ cf.G.L + ig.val) % 2 ^ cf.G.L = ig.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ig.isLt]
  refine Prod.ext (congrArg cf.eX (Fin.ext hdiv))
      (congrArg (finVecEquiv cf.G.L).symm (Fin.ext hmod))

lemma canonPosEquiv_symm (cf : CanonCfg) (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) :
    ((canonPosEquiv cf).symm (cf.eX ix, (finVecEquiv cf.G.L).symm ig)).val =
      ix.val * 2 ^ cf.G.L + ig.val := by
  have h := congrArg (fun x => ((canonPosEquiv cf).symm x).val) (canonPosEquiv_apply cf ix ig)
  rw [(canonPosEquiv cf).symm_apply_apply] at h
  exact h.symm

def canonArcEquiv (cf : CanonCfg) (hd : 0 < cf.G.d) :
    Fin (cf.nX * 2 ^ cf.G.L * cf.G.d) ≃ cf.G.Arc :=
  ((canonFinMulEquiv (cf.nX * 2 ^ cf.G.L) cf.G.d hd).trans
    (Equiv.prodCongr (canonPosEquiv cf) (Equiv.refl (Fin cf.G.d)))).trans
    { toFun := fun ((x, g), h) => ((x, h), g)
      invFun := fun ((x, h), g) => ((x, g), h)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

lemma canonArcEquiv_apply (cf : CanonCfg) (hd : 0 < cf.G.d)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) (h : Fin cf.G.d) :
    canonArcEquiv cf hd ⟨(ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val, by
      have hi := ix.isLt; have hg := ig.isLt; have hh := h.isLt
      have hpos : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L := by nlinarith
      nlinarith⟩ = ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) := by
  dsimp only [canonArcEquiv, canonFinMulEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have hdiv : ((ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val) / cf.G.d =
      ix.val * 2 ^ cf.G.L + ig.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt h.isLt, Nat.add_zero]
  have hmod : ((ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val) % cf.G.d = h.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.isLt]
  have hpos := canonPosEquiv_apply cf ix ig
  have hfeq : (⟨((ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val) / cf.G.d,
      by rw [hdiv]; have := ix.isLt; have := ig.isLt; nlinarith⟩ :
      Fin (cf.nX * 2 ^ cf.G.L)) = ⟨ix.val * 2 ^ cf.G.L + ig.val, by
        have := ix.isLt; have := ig.isLt; nlinarith⟩ := Fin.ext hdiv
  simp only [Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [hfeq, hpos]
  exact Prod.ext (Prod.ext rfl (Fin.ext hmod)) rfl

lemma canonArcEquiv_symm (cf : CanonCfg) (hd : 0 < cf.G.d)
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L)) (h : Fin cf.G.d) :
    ((canonArcEquiv cf hd).symm ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig)).val =
      (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val := by
  have heq := congrArg (fun x => ((canonArcEquiv cf hd).symm x).val)
    (canonArcEquiv_apply cf hd ix ig h)
  rw [(canonArcEquiv cf hd).symm_apply_apply] at heq
  exact heq.symm

lemma symGraphMem_to_opsArrMem {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) :
    OpsArrMem wm (wm dvCurOpsPtr) (cf.nX * 2 ^ cf.G.L) (canonPosEquiv cf) C
      (wm dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L)) (wm dvHeap) := by
  intro posIdx
  let p := canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _) posIdx
  have hpos_eq : canonPosEquiv cf posIdx = (cf.eX p.1, (finVecEquiv cf.G.L).symm p.2) := rfl
  have hval_eq : posIdx.val = p.1.val * 2 ^ cf.G.L + p.2.val := by
    have hinv := congrArg Fin.val ((canonFinMulEquiv cf.nX (2 ^ cf.G.L)
      (Nat.two_pow_pos _)).symm_apply_apply posIdx)
    exact hinv.symm
  have hrow := hS.2.2.2.2.2.2.2.2.2.2 p.1 p.2
  rw [hpos_eq, hval_eq]
  simpa [canonCfg_numPos] using hrow

def FGMem (wm : ℕ → ℕ) (fgPtr : ℕ)
    {sh : FGShape} (S : CanonSlots sh) {numV numA : ℕ}
    (cV : Fin numV ≃ sh.Pos) (cA : Fin numA ≃ sh.Arc) (hpLo hpHi : ℕ) : Prop :=
  let vTblPtr := wm (fgPtr + 2)
  let aTblPtr := wm (fgPtr + 3)
  wm fgPtr = numV ∧
  wm (fgPtr + 1) = numA ∧
  hpLo ≤ fgPtr ∧ fgPtr + 4 ≤ vTblPtr ∧ vTblPtr + 5 * numV ≤ aTblPtr ∧
  aTblPtr + 3 * numA ≤ hpHi ∧
  (∀ i : Fin numV,
    let v := cV i
    let row := vTblPtr + 5 * i.val
    let outP := wm (row + 3)
    let inP := wm (row + 4)
    wm row = S.outDeg v ∧
    wm (row + 1) = S.inDeg v ∧
    wm (row + 2) = S.nBits v ∧
    (0 < S.outDeg v → hpLo ≤ outP ∧ outP + 2 * S.outDeg v ≤ hpHi ∧
      ∀ j : Fin (S.outDeg v),
        wm (outP + 2 * j.val) = (cA.symm (S.outSlots v j).1).val ∧
        wm (outP + 2 * j.val + 1) = S.outOff v j) ∧
    (0 < S.inDeg v → hpLo ≤ inP ∧ inP + 2 * S.inDeg v ≤ hpHi ∧
      ∀ j : Fin (S.inDeg v),
        wm (inP + 2 * j.val) = (cA.symm (S.inSlots v j).1).val ∧
        wm (inP + 2 * j.val + 1) = S.inOff v j)) ∧
  (∀ a : Fin numA,
    let e := cA a
    let ar := aTblPtr + 3 * a.val
    wm ar = (cV.symm (sh.src e)).val ∧
    wm (ar + 1) = (cV.symm (sh.dst e)).val ∧
    wm (ar + 2) = sh.b e)

lemma fgMem_mono {wm : ℕ → ℕ} {fgPtr : ℕ} {sh : FGShape} {S : CanonSlots sh}
    {numV numA : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc}
    {lo1 hi1 lo2 hi2 : ℕ} (h1 : lo2 ≤ lo1) (h2 : hi1 ≤ hi2)
    (hF : FGMem wm fgPtr S cV cA lo1 hi1) :
    FGMem wm fgPtr S cV cA lo2 hi2 := by
  rcases hF with ⟨f0, f1, f2, f3, f4, f5, fV, fA⟩
  refine ⟨f0, f1, le_trans h1 f2, f3, f4, le_trans f5 h2, fun i => ?_, fA⟩
  obtain ⟨r0, r1, r2, r3, r4⟩ := fV i
  exact ⟨r0, r1, r2,
    fun h => let ⟨a, b, c⟩ := r3 h; ⟨le_trans h1 a, le_trans b h2, c⟩,
    fun h => let ⟨a, b, c⟩ := r4 h; ⟨le_trans h1 a, le_trans b h2, c⟩⟩

lemma fgMem_frame {wm wm' : ℕ → ℕ} {fgPtr : ℕ} {sh : FGShape} {S : CanonSlots sh}
    {numV numA : ℕ} {cV : Fin numV ≃ sh.Pos} {cA : Fin numA ≃ sh.Arc} {hpLo hpHi : ℕ}
    (hF : FGMem wm fgPtr S cV cA hpLo hpHi)
    (hMem : ∀ x, hpLo ≤ x → x < hpHi → wm' x = wm x) :
    FGMem wm' fgPtr S cV cA hpLo hpHi := by
  rcases hF with ⟨f0, f1, f2, f3, f4, f5, fV, fA⟩
  have hfg : ∀ d < 4, wm' (fgPtr + d) = wm (fgPtr + d) := fun d hd =>
    hMem _ (by omega) (by omega)
  dsimp only [FGMem]
  rw [hfg 2 (by decide), hfg 3 (by decide)]
  refine ⟨(hfg 0 (by decide)).trans f0, (hfg 1 (by decide)).trans f1, f2, f3, f4, f5,
    fun i => ?_, fun a => ?_⟩
  · obtain ⟨r0, r1, r2, r3, r4⟩ := fV i
    have hi_le : wm (fgPtr + 2) + 5 * i.val + 5 ≤ wm (fgPtr + 3) := by
      have := i.isLt; omega
    have hrow : ∀ d < 5, wm' (wm (fgPtr + 2) + 5 * i.val + d) =
        wm (wm (fgPtr + 2) + 5 * i.val + d) := fun d hd => hMem _ (by omega) (by omega)
    rw [hrow 3 (by decide), hrow 4 (by decide)]
    refine ⟨(hrow 0 (by decide)).trans r0, (hrow 1 (by decide)).trans r1,
      (hrow 2 (by decide)).trans r2, fun hpos => ?_, fun hpos => ?_⟩
    · obtain ⟨lo, hi, ho⟩ := r3 hpos
      refine ⟨lo, hi, fun j => ?_⟩
      have hj := j.isLt
      exact ⟨(hMem _ (by omega) (by omega)).trans (ho j).1,
        (hMem _ (by omega) (by omega)).trans (ho j).2⟩
    · obtain ⟨lo, hi, hi'⟩ := r4 hpos
      refine ⟨lo, hi, fun j => ?_⟩
      have hj := j.isLt
      exact ⟨(hMem _ (by omega) (by omega)).trans (hi' j).1,
        (hMem _ (by omega) (by omega)).trans (hi' j).2⟩
  · obtain ⟨a0, a1, a2⟩ := fA a
    have ha_lt := a.isLt
    exact ⟨(hMem _ (by omega) (by omega)).trans a0,
      (hMem _ (by omega) (by omega)).trans a1,
      (hMem _ (by omega) (by omega)).trans a2⟩


lemma hDoAssign {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {dst : ℕ} {e : HExpr} {wm om : ℕ → ℕ} {rem val : ℕ}
    (hsp : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hwm : ∀ a, wm a < 2 ^ w)
    (hl : e.LoadsGe 32 w R A Dc wm) (hev : evalHExpr w R A Dc wm e = some val)
    (hrem : hExprCost w e + 24 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hAssign dst e) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w e + 24) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dst = val ∧
      (∀ a, 32 ≤ a → a ≠ dst → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hval', hfr'⟩ :=
    evalMemStmt_hAssign hw hsp hv hwm hl hev hrem
  exact ⟨wm', rem', hev', hrem', (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem'
    hev' hwm).2, hval', hfr'⟩

lemma hDoStore {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    {addrE valE : HExpr} {wm om : ℕ → ℕ} {rem addr val : ℕ}
    (h1 : addrE.depth ≤ 32) (h2 : 1 + valE.depth ≤ 32)
    (hv1 : addrE.VarsIn 32 (2 ^ w)) (hv2 : valE.VarsIn 32 (2 ^ w))
    (hwm : ∀ a, wm a < 2 ^ w) (hl1 : addrE.LoadsGe 32 w R A Dc wm)
    (hl2 : valE.LoadsGe 32 w R A Dc wm) (he1 : evalHExpr w R A Dc wm addrE = some addr)
    (he2 : evalHExpr w R A Dc wm valE = some val)
    (hrem : hExprCost w addrE + hExprCost w valE + 30 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hStore addrE valE) wm om rem = some (wm', om, rem') ∧
      rem - (hExprCost w addrE + hExprCost w valE + 30) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' addr = val ∧
      (∀ a, 32 ≤ a → a ≠ addr → wm' a = wm a) := by
  obtain ⟨wm', rem', hev', hrem', hval', hfr'⟩ :=
    evalMemStmt_hStore hw h1 h2 hv1 hv2 hwm hl1 hl2 he1 he2 hrem
  exact ⟨wm', rem', hev', hrem', (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om rem'
    hev' hwm).2, hval', hfr'⟩

end MemStmtDiag

end Superlinear.CompressionBridge
