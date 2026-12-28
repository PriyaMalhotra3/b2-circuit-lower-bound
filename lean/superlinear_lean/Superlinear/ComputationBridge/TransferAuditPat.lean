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

public import Superlinear.ComputationBridge.TransferAuditBase

/-!
# Verified `MiniVM` subroutine for one pattern step (`tvPatStep`)

Implements and verifies `tvPatStepCode L` (`[P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr]` →
`[ok, cur', bit]`) against `TVPatPre` / `TVPatPost`.

Because the `T5ScheduleSubroutines` contracts (`EvalT2PatAddrPost`, `UnpackFieldQueryPost`,
`T5StageQueriesPost`) do not promise that their returned heap pointers lie above the caller's
pre-call memory length, `tvPatStepCode` splits into two framed stages:

1. `tvAPHeadCode` (`nArgs = 8, K = 8`, read-only frame): calls `et2`, `ufq`, and `tsq` using only
   `MemFrame cfg.M (fun _ => False)`-preserving operations, returning
   `[P, jj, tblsPtr, cur, opPtr, qPtr, xPtr]`.
2. `tvAPTailCode` (`nArgs = 7, K = 11`): allocates a fresh frame strictly above `xPtr` and `qPtr`,
   runs the two conditional earlier-stage queries (`readFEWit` + `cert`), evaluates `etsr` and
   `gfMul`, and returns `[ok2, cur2, prod % 2]`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferAudit

open Superlinear Superlinear.ComputationBridge Superlinear.ComputationBridge.MiniCEK
open Superlinear.ComputationBridge.MiniLib CoreSubroutines FieldSubroutines
open CircuitAndRAMSubroutines CheckBStarSubroutines CheckT3Subroutines
open Superlinear.ComputationBridge.TransferSpec Superlinear.ComputationBridge.TransferSetup
open Superlinear.ComputationBridge.TransferCert

/-! ## Pure semantic and framing helpers -/

section PureGlue

/-- `unpackFieldQuery` outputs are strictly below `2 ^ m`. -/
theorem tvAP_unpack_lt (m b : ℕ) (y : Fin ((b + 1) * m) → Bool) :
    (∀ idx : Fin b, (unpackFieldQuery m b y).1 idx < 2 ^ m) ∧
      (unpackFieldQuery m b y).2 < 2 ^ m := by
  let f : ℕ → Bool := fun i => if h : i < (b + 1) * m then y ⟨i, h⟩ else false
  have hslice : ∀ off, (List.finRange m).foldl (fun acc bit =>
      if h : off + bit.val < (b + 1) * m then
        if y ⟨off + bit.val, h⟩ then acc + 2 ^ bit.val else acc
      else acc) 0 = readFieldElem m f off := by
    intro off
    unfold readFieldElem
    congr 1
    funext acc bit
    dsimp only [f]
    split_ifs <;> first | rfl | contradiction
  refine ⟨fun idx => ?_, ?_⟩
  · dsimp only [unpackFieldQuery]; rw [hslice]; exact readFieldElem_lt_two_pow m f _
  · dsimp only [unpackFieldQuery]; rw [hslice]; exact readFieldElem_lt_two_pow m f _

/-- `t5StageQueries` entries lie strictly below `2 ^ m` whenever `1 ≤ m` and `x` does. -/
theorem tvAP_tsq_lt {m b : ℕ} (hm : 1 ≤ m) (op : T5StageOp) {x : Fin b → ℕ}
    (hx : ∀ i : Fin b, x i < 2 ^ m) :
    (∀ i : Fin b, (t5StageQueries b op x).1.2 i < 2 ^ m) ∧
      (∀ i : Fin b, (t5StageQueries b op x).2.2 i < 2 ^ m) := by
  have h0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1 : 1 < 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  cases op with
  | constBool _ => exact ⟨hx, hx⟩
  | inputVar _ => exact ⟨hx, hx⟩
  | bivar _ _ _ _ _ _ =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only [t5StageQueries]; split_ifs
      · exact hx i
      · exact h0
    · dsimp only [t5StageQueries]; split_ifs
      · exact hx _
      · exact h0
      · exact h0
  | coordFold _ _ _ =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only [t5StageQueries]; split_ifs
      · exact h0
      · exact hx i
    · dsimp only [t5StageQueries]; split_ifs
      · exact h1
      · exact hx i
  | rebind _ _ =>
    refine ⟨fun i => ?_, hx⟩
    dsimp only [t5StageQueries]; split_ifs
    · exact hx _
    · exact h0
  | project _ _ _ =>
    refine ⟨fun i => ?_, hx⟩
    dsimp only [t5StageQueries]; split_ifs
    · exact h1
    · exact h0
    · exact hx i
  | xorElim _ _ =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only [t5StageQueries]; split_ifs
      · exact h0
      · exact hx i
    · dsimp only [t5StageQueries]; split_ifs
      · exact h1
      · exact hx i

/-- `opUsesQ1` matches `1 < tag` under `T5OpMemOk`. -/
theorem tvAP_opUsesQ1 {cfg : MiniCfg} {mem : List ℕ} {opPtr : ℕ} {op : T5StageOp}
    (h : T5OpMemOk cfg mem opPtr op) :
    (if 1 < mem.getD opPtr 0 then 1 else 0) = if opUsesQ1 op then 1 else 0 := by
  rcases h with ⟨_, _, _, ht⟩
  cases op <;> (dsimp only at ht; rw [ht.1]; rfl)

/-- `opUsesQ2` matches `tag ∈ {2, 3, 6}` under `T5OpMemOk`. -/
theorem tvAP_opUsesQ2 {cfg : MiniCfg} {mem : List ℕ} {opPtr : ℕ} {op : T5StageOp}
    (h : T5OpMemOk cfg mem opPtr op) :
    (((if mem.getD opPtr 0 = 2 then 1 else 0) ||| (if mem.getD opPtr 0 = 3 then 1 else 0)) |||
      (if mem.getD opPtr 0 = 6 then 1 else 0)) = if opUsesQ2 op then 1 else 0 := by
  rcases h with ⟨_, _, _, ht⟩
  cases op <;> (dsimp only at ht; rw [ht.1]; rfl)

/-- Boolean conjunction encoded in `{0, 1}`. -/
theorem tvAP_band01 (a b : Bool) :
    ((if a then 1 else 0) &&& (if b then 1 else 0)) = if a && b then 1 else 0 := by
  cases a <;> cases b <;> decide

/-- `gfLambda v` encoded in `{0, 1}` is `v % 2`. -/
theorem tvAP_gfLambda_eq_mod (v : ℕ) : (if gfLambda v then 1 else 0) = v % 2 := by
  unfold gfLambda
  have : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

/-- `TvRangeOk` for any stage `j < p.J` extracted from `tvParamsValid = true`. -/
theorem tvAP_rangeOk {M j : ℕ} {x : Fin M → Bool} {p : TVParams}
    (hv : tvParamsValid M x p = true) (hj : j < p.J) : TvRangeOk M x p j := by
  unfold tvParamsValid at hv
  have h1 := List.all_eq_true.mp hv j (List.mem_range.mpr hj)
  unfold TvRangeOk
  exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h1).1

/-- `tvX` applied to `tvDataX`. -/
theorem tvAP_tvX_data (cfg : MiniCfg) (dataBits : ℕ → Bool) (i : ℕ) :
    tvX (tvDataX cfg dataBits) i = if i < cfg.M then dataBits i else false :=
  tvX_tvx cfg dataBits i

/-- `EvalT2PatAddrPost`'s `arrPat` coincides with `tvArrPat`. -/
theorem tvAP_arrPat_eq (cfg : MiniCfg) (dataBits : ℕ → Bool) (p : TVParams)
    (jj e pat : ℕ) (cmn : List (Fin p.a)) :
    (fun (r : Fin p.a) (col : Fin p.Q) =>
      match cmn.idxOf? r with
      | none =>
        if tvA0 p jj + (r.val * p.Q + col.val) < cfg.M then
          dataBits (tvA0 p jj + (r.val * p.Q + col.val)) else false
      | some idx =>
        if col.val = evalDeg30Addr p.irredQ p.logQ e r.val then pat.testBit idx
        else
          if tvA0 p jj + (r.val * p.Q + col.val) < cfg.M then
            dataBits (tvA0 p jj + (r.val * p.Q + col.val)) else false) =
      tvArrPat p (tvReadStageParam cfg.M (tvDataX cfg dataBits) p jj).arrExt cmn e pat := by
  funext r col
  dsimp only [tvArrPat, tvReadStageParam]
  cases cmn.idxOf? r with
  | none => exact (tvAP_tvX_data cfg dataBits _).symm
  | some idx =>
    dsimp only
    by_cases h : col.val = evalDeg30Addr p.irredQ p.logQ e r.val
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact (tvAP_tvX_data cfg dataBits _).symm

/-- Rewrite one `EvalT2PatAddrPost` output bit to use `tvArrPat`. -/
theorem tvAP_et2_bit_eq (cfg : MiniCfg) (dataBits : ℕ → Bool) (p : TVParams)
    (jj e pat : ℕ) (cmn : List (Fin p.a)) (v : ℕ) (r : Fin p.a)
    (h : v = if evalT2SampleAddr p.irredQ p.logQ e
      (fun (r : Fin p.a) (col : Fin p.Q) =>
        match cmn.idxOf? r with
        | none =>
          if tvA0 p jj + (r.val * p.Q + col.val) < cfg.M then
            dataBits (tvA0 p jj + (r.val * p.Q + col.val)) else false
        | some idx =>
          if col.val = evalDeg30Addr p.irredQ p.logQ e r.val then pat.testBit idx
          else
            if tvA0 p jj + (r.val * p.Q + col.val) < cfg.M then
              dataBits (tvA0 p jj + (r.val * p.Q + col.val)) else false) r
      then 1 else 0) :
    v = if evalT2SampleAddr p.irredQ p.logQ e
      (tvArrPat p (tvReadStageParam cfg.M (tvDataX cfg dataBits) p jj).arrExt cmn e pat) r
      then 1 else 0 :=
  h.trans (congrArg (fun b => if b then 1 else 0)
    (congrFun (congrArg (evalT2SampleAddr p.irredQ p.logQ e)
      (tvAP_arrPat_eq cfg dataBits p jj e pat cmn)) r))

/-- `tvAddr` matches the decoded bit vector produced by `EvalT2PatAddrPost`. -/
theorem tvAP_addr_eq {p : TVParams} (ha : p.a = (p.b + 1) * p.m) (mem : List ℕ)
    (addrPtr e : ℕ) (arr : Fin p.a → Fin p.Q → Bool)
    (h : ∀ r : Fin p.a,
      mem.getD (addrPtr + r.val) 0 = if evalT2SampleAddr p.irredQ p.logQ e arr r then 1 else 0) :
    (fun idx : Fin ((p.b + 1) * p.m) => decide (mem.getD (addrPtr + idx.val) 0 = 1)) =
      tvAddr p arr e := by
  funext idx
  have hlt : idx.val < p.a := by rw [ha]; exact idx.isLt
  dsimp only [tvAddr]
  rw [dif_pos hlt, h ⟨idx.val, hlt⟩]
  cases evalT2SampleAddr p.irredQ p.logQ e arr ⟨idx.val, hlt⟩ <;> rfl

/-- Single conditional query step matching both Q1 and Q2 of `tvPatStepG`. -/
def tvAPQStep (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (jj : ℕ) (stored : Array (Array (Array Bool))) (j : ℕ) (qPt : Fin p.b → ℕ)
    (cond prevOk : Bool) (cur : ℕ) : Bool × ℕ × ℕ :=
  if cond then
    if j < jj then
      let qRep := readFieldElem p.m (tvWf w) cur
      let (cOk, d) := tvCert M p (tvReadStageParam M x p j) (stored.getD j #[])
        (tvWf w) (cur + p.m) qPt qRep
      (cOk, cur + p.m + d, qRep)
    else (false, cur, 0)
  else (prevOk, cur, 0)

section PatResEq

attribute [local irreducible] t5Schedule unpackFieldQuery t5StageQueries evalT5StageRule
  evalT2SampleAddr evalDeg30Addr findCommonRows tvCert tvReadStageParam tvArrPat tvAddr
  readFieldElem opUsesQ1 opUsesQ2 gfMul gfLambda List.getD

/-- Express `tvPatRes` directly in terms of two `tvAPQStep` calls. -/
theorem tvAP_patRes_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (jj : ℕ) (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a))
    (cur pat : ℕ) :
    let op := tvOp p jj
    let uq := unpackFieldQuery p.m p.b
      (tvAddr p (tvArrPat p (tvReadStageParam M x p jj).arrExt cmn e pat) e)
    let qs := t5StageQueries p.b op uq.1
    let q1 := tvAPQStep M x w p jj stored qs.1.1 qs.1.2 (opUsesQ1 op) true cur
    let q2 := tvAPQStep M x w p jj stored qs.2.1 qs.2.2 (q1.1 && opUsesQ2 op) q1.1 q1.2.1
    let val := evalT5StageRule p.irred p.m p.b op uq.1 q1.2.2 q2.2.2
    tvPatRes M x w p jj stored e cmn cur pat =
      (q2.1, q2.2.1, gfLambda (gfMul p.irred p.m uq.2 val)) := rfl

attribute [local irreducible] tvPatRes tvAPQStep tvPatStep tvPatStepG tvOp tvPatCost

/-- Abstract helper packing `tvPatRes` tuple projections without expanding `let` bindings. -/
theorem tvAP_patRes_finish {ok2B : Bool} {cur2 r1 r2 bound : ℕ}
    {q1 q2 : Bool × ℕ × ℕ} {res : Bool × ℕ × Bool} (f : ℕ → ℕ → ℕ)
    (hcur2 : cur2 ≤ bound) (hres : res = (q2.1, q2.2.1, gfLambda (f q1.2.2 q2.2.2)))
    (hq1 : q1.2.2 = r1) (hq2 : q2 = (ok2B, cur2, r2)) :
    [if ok2B then 1 else 0, cur2, f r1 r2 % 2] =
      [if res.1 then 1 else 0, res.2.1, if res.2.2 then 1 else 0] ∧ res.2.1 ≤ bound := by
  subst hres; subst hq2; rw [← hq1, tvAP_gfLambda_eq_mod]
  exact ⟨rfl, hcur2⟩

/-- Pack `tvAPQStep` outcomes for Q1 and Q2 into the `TVPatPost` equality. -/
theorem tvAP_patRes_pack (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (jj : ℕ) (stored : Array (Array (Array Bool))) (e : ℕ) (cmn : List (Fin p.a))
    (cur pat : ℕ) (uq : (Fin p.b → ℕ) × ℕ)
    (qs : (ℕ × (Fin p.b → ℕ)) × (ℕ × (Fin p.b → ℕ)))
    (huq : uq = unpackFieldQuery p.m p.b
      (tvAddr p (tvArrPat p (tvReadStageParam M x p jj).arrExt cmn e pat) e))
    (hqs : qs = t5StageQueries p.b (tvOp p jj) uq.1)
    {ok2B : Bool} {cur2 r1 r2 : ℕ}
    (hcur2 : cur2 ≤ cur + tvPatCost p)
    (h :
      let q1 := tvAPQStep M x w p jj stored qs.1.1 qs.1.2 (opUsesQ1 (tvOp p jj)) true cur
      let q2 := tvAPQStep M x w p jj stored qs.2.1 qs.2.2
        (q1.1 && opUsesQ2 (tvOp p jj)) q1.1 q1.2.1
      q1.2.2 = r1 ∧ q2 = (ok2B, cur2, r2)) :
    let r := tvPatRes M x w p jj stored e cmn cur pat
    [if ok2B then 1 else 0, cur2,
        gfMul p.irred p.m uq.2 (evalT5StageRule p.irred p.m p.b (tvOp p jj) uq.1 r1 r2) % 2] =
      [if r.1 then 1 else 0, r.2.1, if r.2.2 then 1 else 0] ∧ r.2.1 ≤ cur + tvPatCost p := by
  subst huq; subst hqs
  let op := tvOp p jj
  let uq := unpackFieldQuery p.m p.b
    (tvAddr p (tvArrPat p (tvReadStageParam M x p jj).arrExt cmn e pat) e)
  let qs := t5StageQueries p.b op uq.1
  let q1 := tvAPQStep M x w p jj stored qs.1.1 qs.1.2 (opUsesQ1 op) true cur
  let q2 := tvAPQStep M x w p jj stored qs.2.1 qs.2.2 (q1.1 && opUsesQ2 op) q1.1 q1.2.1
  exact tvAP_patRes_finish (q1 := q1) (q2 := q2)
    (res := tvPatRes M x w p jj stored e cmn cur pat)
    (fun a b => gfMul p.irred p.m uq.2 (evalT5StageRule p.irred p.m p.b op uq.1 a b))
    hcur2 (tvAP_patRes_eq M x w p jj stored e cmn cur pat) h.1 h.2

end PatResEq

/-- `MemFrame` preservation of `List.getD`. -/
theorem tvAP_getD_frame {M : ℕ} {Mut : ℕ → Prop} {s1 s2 : MiniState} {a : ℕ}
    (hfr : MemFrame M Mut s1 s2) (ha : a < s1.mem.length) (hnm : ¬ Mut a) (hM : a ≠ M) :
    s2.mem.getD a 0 = s1.mem.getD a 0 := by
  rw [List.getD_eq_getElem?_getD, hfr.2 a ha hnm hM, ← List.getD_eq_getElem?_getD]

/-- `T5OpMemOk` is preserved across any `MemFrame` disjoint from `s1.mem`. -/
theorem tvAP_opMemOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {opPtr : ℕ} {op : T5StageOp} (hfr : MemFrame cfg.M Mut s1 s2)
    (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a) (h : T5OpMemOk cfg s1.mem opPtr op) :
    T5OpMemOk cfg s2.mem opPtr op := by
  rcases h with ⟨hlt, hW, hcells, hbody⟩
  have hg : ∀ u, u < 4 → s2.mem.getD (opPtr + u) 0 = s1.mem.getD (opPtr + u) 0 := fun u hu =>
    tvAP_getD_frame hfr (by omega) (hdisj _ (by omega)) (hcells u hu).1
  refine ⟨lt_of_lt_of_le hlt hfr.1, hW, fun u hu => ?_, ?_⟩
  · rw [hg u hu]; exact hcells u hu
  · have g0 := hg 0 (by decide)
    have g1 := hg 1 (by decide)
    have g2 := hg 2 (by decide)
    have g3 := hg 3 (by decide)
    rw [Nat.add_zero] at g0
    cases op with
    | constBool _ | inputVar _ | bivar _ _ _ _ _ _ | coordFold _ _ _ | project _ _ _
    | xorElim _ _ =>
      rw [g0, g1, g2, g3]; exact hbody
    | rebind _ mapIdx =>
      rcases hbody with ⟨e0, e1, e3, e3W, e2W, harr⟩
      rw [g0, g1, g2, g3]
      refine ⟨e0, e1, e3, e3W, e2W, fun u hu => ?_⟩
      obtain ⟨ul, uM, uv, uW⟩ := harr u hu
      refine ⟨lt_of_lt_of_le ul hfr.1, uM, ?_, uW⟩
      rw [tvAP_getD_frame hfr ul (hdisj _ ul) uM]; exact uv

theorem tvAP_storedTbls_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {tblsPtr nStages entries : ℕ} {tbls : Array (Array (Array Bool))}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a)
    (hm : StoredTblsMemOk cfg s1.mem tblsPtr nStages entries tbls) :
    StoredTblsMemOk cfg s2.mem tblsPtr nStages entries tbls := by
  refine ⟨hm.1, fun j hj => ?_⟩
  obtain ⟨hlt, hne0, hne1, htbl⟩ := hm.2 j hj
  have h0 := tvAP_getD_frame hfr (a := tblsPtr + 2 * j) (by omega) (hdisj _ (by omega)) hne0
  have h1 := tvAP_getD_frame hfr hlt (hdisj _ hlt) hne1
  refine ⟨lt_of_lt_of_le hlt hfr.1, hne0, hne1, ?_⟩
  rw [h0, h1]
  exact tblMemOk_frame hfr hdisj htbl

/-- Heap predicate for the output buffer of `ufq` (`xPt` followed by `uVal`). -/
def TVAPXOk (cfg : MiniCfg) (mem : List ℕ) (xPtr : ℕ) (p : TVParams)
    (xPt : Fin p.b → ℕ) (uVal : ℕ) : Prop :=
  xPtr + (p.b + 1) < mem.length ∧ xPtr + (p.b + 1) < 2 ^ cfg.W ∧
  (∀ j, j < p.b + 1 → xPtr + j < mem.length ∧ xPtr + j ≠ cfg.M) ∧
  (∀ j (hj : j < p.b), mem.getD (xPtr + j) 0 = xPt ⟨j, hj⟩) ∧
  mem.getD (xPtr + p.b) 0 = uVal

theorem tvAP_xOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {xPtr : ℕ} {p : TVParams} {xPt : Fin p.b → ℕ} {uVal : ℕ}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a)
    (h : TVAPXOk cfg s1.mem xPtr p xPt uVal) : TVAPXOk cfg s2.mem xPtr p xPt uVal := by
  rcases h with ⟨hl, hW, hc, hx, hu⟩
  refine ⟨lt_of_lt_of_le hl hfr.1, hW,
    fun j hj => ⟨lt_of_lt_of_le (hc j hj).1 hfr.1, (hc j hj).2⟩,
    fun j hj => by
      rw [tvAP_getD_frame hfr (hc j (by omega)).1 (hdisj _ (hc j (by omega)).1) (hc j (by omega)).2]
      exact hx j hj,
    by rw [tvAP_getD_frame hfr (hc p.b (by omega)).1 (hdisj _ (hc p.b (by omega)).1)
        (hc p.b (by omega)).2]; exact hu⟩

/-- Extend `Fin b → ℕ` to `ℕ → ℕ` by zero outside `b`. -/
def tvAPExt {b : ℕ} (f : Fin b → ℕ) : ℕ → ℕ := fun i => if hi : i < b then f ⟨i, hi⟩ else 0

/-- Heap predicate for the output buffer of `tsq` (`j1`, `j2`, `qPt1`, `qPt2`). -/
def TVAPQOk (cfg : MiniCfg) (mem : List ℕ) (qPtr : ℕ) (p : TVParams)
    (qs : (ℕ × (Fin p.b → ℕ)) × (ℕ × (Fin p.b → ℕ))) : Prop :=
  qPtr + 2 + 2 * p.b < mem.length ∧ qPtr + 2 + 2 * p.b < 2 ^ cfg.W ∧
  (∀ u, u < 2 + 2 * p.b → qPtr + u < mem.length ∧ qPtr + u ≠ cfg.M) ∧
  mem.getD qPtr 0 = qs.1.1 ∧ mem.getD (qPtr + 1) 0 = qs.2.1 ∧
  XPtMemOk cfg mem (qPtr + 2) p (tvAPExt qs.1.2) ∧
  XPtMemOk cfg mem (qPtr + 2 + p.b) p (tvAPExt qs.2.2)

theorem tvAP_qOk_frame {cfg : MiniCfg} {Mut : ℕ → Prop} {s1 s2 : MiniState}
    {qPtr : ℕ} {p : TVParams} {qs : (ℕ × (Fin p.b → ℕ)) × (ℕ × (Fin p.b → ℕ))}
    (hfr : MemFrame cfg.M Mut s1 s2) (hdisj : ∀ a, a < s1.mem.length → ¬ Mut a)
    (h : TVAPQOk cfg s1.mem qPtr p qs) : TVAPQOk cfg s2.mem qPtr p qs := by
  rcases h with ⟨hl, hW, hc, hj1, hj2, hq1, hq2⟩
  refine ⟨lt_of_lt_of_le hl hfr.1, hW,
    fun u hu => ⟨lt_of_lt_of_le (hc u hu).1 hfr.1, (hc u hu).2⟩,
    by have h0 := tvAP_getD_frame hfr (hc 0 (by omega)).1 (hdisj _ (hc 0 (by omega)).1)
        (hc 0 (by omega)).2; rw [Nat.add_zero] at h0; rw [h0]; exact hj1,
    by rw [tvAP_getD_frame hfr (hc 1 (by omega)).1 (hdisj _ (hc 1 (by omega)).1)
        (hc 1 (by omega)).2]; exact hj2,
    xPtMemOk_frame hfr hdisj hq1, xPtMemOk_frame hfr hdisj hq2⟩

theorem tvAP_et2Pre_frame {cfg : MiniCfg} {m0 m1 : MiniState} {a : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : EvalT2PatAddrPre cfg m0.mem a) :
    EvalT2PatAddrPre cfg m1.mem a := by
  rcases hp with ⟨a0, av, Q, irQ, lQ, eI, cp, pat, rfl, hQ, hi1, hi2, haQ, hlW, heW, haW, hcW,
    hcl, hcM, hle, hall⟩
  have hgc := tvAP_getD_frame hfr hcl id hcM
  refine ⟨a0, av, Q, irQ, lQ, eI, cp, pat, rfl, hQ, hi1, hi2, haQ, hlW, heW, haW, hcW,
    lt_of_lt_of_le hcl hfr.1, hcM, by rw [hgc]; exact hle, fun j hj => ?_⟩
  rw [hgc] at hj
  exact ⟨lt_of_lt_of_le (hall j hj).1 hfr.1, (hall j hj).2⟩

theorem tvAP_et2Post_frame {cfg : MiniCfg} {dataBits : ℕ → Bool} {m0 m1 m2 : MiniState}
    {a res : List ℕ} (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT2PatAddrPost cfg dataBits m1.mem a m2.mem res) :
    EvalT2PatAddrPost cfg dataBits m0.mem a m2.mem res := by
  rcases hp with ⟨a0, av, Q, irQ, lQ, eI, cp, pat, ap, rfl, rfl, hmA, haL, haW, hbits, hsem⟩
  refine ⟨a0, av, Q, irQ, lQ, eI, cp, pat, ap, rfl, rfl, hmA, haL, haW, hbits, ?_⟩
  intro ⟨hcl, hcM, hall⟩ cmn hclen hcelem
  have hgc := tvAP_getD_frame h01 hcl id hcM
  refine hsem ⟨lt_of_lt_of_le hcl h01.1, hcM, fun j hj => ?_⟩ cmn (by rw [hgc]; exact hclen) ?_
  · rw [hgc] at hj; exact ⟨lt_of_lt_of_le (hall j hj).1 h01.1, (hall j hj).2⟩
  · intro j hj
    have hj0 : j < m0.mem.getD cp 0 := by omega
    rw [tvAP_getD_frame h01 (hall j hj0).1 id (hall j hj0).2]
    exact hcelem j hj

theorem tvAP_ufqPre_frame {cfg : MiniCfg} {m0 m1 : MiniState} {a : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : UnpackFieldQueryPre cfg m0.mem a) :
    UnpackFieldQueryPre cfg m1.mem a := by
  rcases hp with ⟨m, b, bp, rfl, hmW, hbmW, hbW, hbpW, hall⟩
  refine ⟨m, b, bp, rfl, hmW, hbmW, hbW, hbpW, fun idx hi => ?_⟩
  obtain ⟨hl, hM, hb⟩ := hall idx hi
  exact ⟨lt_of_lt_of_le hl hfr.1, hM, by rw [tvAP_getD_frame hfr hl id hM]; exact hb⟩

theorem tvAP_ufqPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {a res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : UnpackFieldQueryPost cfg m1.mem a m2.mem res) :
    UnpackFieldQueryPost cfg m0.mem a m2.mem res := by
  rcases hp with ⟨m, b, bp, op, rfl, rfl, hmA, hoL, hoW, hcells, hsem⟩
  refine ⟨m, b, bp, op, rfl, rfl, hmA, hoL, hoW, hcells, fun hall => ?_⟩
  have hall1 : ∀ idx, idx < (b + 1) * m →
      bp + idx < m1.mem.length ∧ bp + idx ≠ cfg.M ∧ m1.mem.getD (bp + idx) 0 < 2 := by
    intro idx hi
    obtain ⟨hl, hM, hb⟩ := hall idx hi
    exact ⟨lt_of_lt_of_le hl h01.1, hM, by rw [tvAP_getD_frame h01 hl id hM]; exact hb⟩
  have hy : (fun idx : Fin ((b + 1) * m) => decide (m1.mem.getD (bp + idx.val) 0 = 1)) =
      (fun idx : Fin ((b + 1) * m) => decide (m0.mem.getD (bp + idx.val) 0 = 1)) := by
    funext idx
    obtain ⟨hl, hM, _⟩ := hall idx.val idx.isLt
    rw [tvAP_getD_frame h01 hl id hM]
  have hs := hsem hall1
  dsimp only at hs ⊢
  rwa [hy] at hs

theorem tvAP_tsqPre_frame {cfg : MiniCfg} {m0 m1 : MiniState} {a : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : T5StageQueriesPre cfg m0.mem a) :
    T5StageQueriesPre cfg m1.mem a := by
  rcases hp with ⟨b, opP, xP, op, rfl, hbW, hxW, hop, hx⟩
  refine ⟨b, opP, xP, op, rfl, hbW, hxW, tvAP_opMemOk_frame hfr (fun _ _ h => h) hop,
    fun j hj => ?_⟩
  obtain ⟨hl, hM, hW⟩ := hx j hj
  exact ⟨lt_of_lt_of_le hl hfr.1, hM, by rw [tvAP_getD_frame hfr hl id hM]; exact hW⟩

theorem tvAP_tsqPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {a res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : T5StageQueriesPost cfg m1.mem a m2.mem res) :
    T5StageQueriesPost cfg m0.mem a m2.mem res := by
  rcases hp with ⟨b, opP, xP, outP, rfl, rfl, hmA, hoL, hoW, hcells, hsem⟩
  refine ⟨b, opP, xP, outP, rfl, rfl, hmA, hoL, hoW, hcells, fun op hop hx => ?_⟩
  have hx1 : ∀ j, j < b → xP + j < m1.mem.length ∧ xP + j ≠ cfg.M ∧
      m1.mem.getD (xP + j) 0 < 2 ^ cfg.W := by
    intro j hj
    obtain ⟨hl, hM, hW⟩ := hx j hj
    exact ⟨lt_of_lt_of_le hl h01.1, hM, by rw [tvAP_getD_frame h01 hl id hM]; exact hW⟩
  have hxf : (fun idx : Fin b => m1.mem.getD (xP + idx.val) 0) =
      (fun idx : Fin b => m0.mem.getD (xP + idx.val) 0) := by
    funext idx
    obtain ⟨hl, hM, _⟩ := hx idx.val idx.isLt
    rw [tvAP_getD_frame h01 hl id hM]
  have hs := hsem op (tvAP_opMemOk_frame h01 (fun _ _ h => h) hop) hx1
  dsimp only at hs ⊢
  rwa [hxf] at hs

theorem tvAP_etsrPre_frame {cfg : MiniCfg} {m0 m1 : MiniState} {a : List ℕ}
    (hfr : MemFrame cfg.M (fun _ => False) m0 m1) (hp : EvalT5StageRulePre cfg m0.mem a) :
    EvalT5StageRulePre cfg m1.mem a := by
  rcases hp with ⟨ir, m, b, opP, xP, r1, r2, op, rfl, hm, hmW, hi1, hi2, hr1, hr2, hxW, hop, hx⟩
  refine ⟨ir, m, b, opP, xP, r1, r2, op, rfl, hm, hmW, hi1, hi2, hr1, hr2, hxW,
    tvAP_opMemOk_frame hfr (fun _ _ h => h) hop, fun j hj => ?_⟩
  obtain ⟨hl, hM, hlt⟩ := hx j hj
  exact ⟨lt_of_lt_of_le hl hfr.1, hM, by rw [tvAP_getD_frame hfr hl id hM]; exact hlt⟩

theorem tvAP_etsrPost_frame {cfg : MiniCfg} {m0 m1 m2 : MiniState} {a res : List ℕ}
    (h01 : MemFrame cfg.M (fun _ => False) m0 m1)
    (hp : EvalT5StageRulePost cfg m1.mem a m2.mem res) :
    EvalT5StageRulePost cfg m0.mem a m2.mem res := by
  rcases hp with ⟨ir, m, b, opP, xP, r1, r2, val, rfl, rfl, hv, hsem⟩
  refine ⟨ir, m, b, opP, xP, r1, r2, val, rfl, rfl, hv, fun op hop hx => ?_⟩
  have hx1 : ∀ j, j < b → xP + j < m1.mem.length ∧ xP + j ≠ cfg.M ∧
      m1.mem.getD (xP + j) 0 < 2 ^ m := by
    intro j hj
    obtain ⟨hl, hM, hlt⟩ := hx j hj
    exact ⟨lt_of_lt_of_le hl h01.1, hM, by rw [tvAP_getD_frame h01 hl id hM]; exact hlt⟩
  have hxf : (fun idx : Fin b => m1.mem.getD (xP + idx.1) 0) =
      (fun idx : Fin b => m0.mem.getD (xP + idx.1) 0) := by
    funext idx
    obtain ⟨hl, hM, _⟩ := hx idx.1 idx.2
    rw [tvAP_getD_frame h01 hl id hM]
  have hs := hsem op (tvAP_opMemOk_frame h01 (fun _ _ h => h) hop) hx1
  dsimp only at hs ⊢
  rwa [hxf] at hs

end PureGlue

/-! ## Generic `MiniVM` expression and control helpers -/

section VMHelpers

variable {K : ℕ} {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {env : Fin K → ℕ}

theorem tvAPOk_slot {hK : 0 < K} {P i : ℕ} {p : TVParams} (h0 : env ⟨0, hK⟩ = P)
    (hm : TVParamsMemOk cfg mem P p) (hi : i < tvSlots) :
    TcOk cfg witBits mem env (slotE ⟨0, hK⟩ i) (p.slot i) :=
  let h := slotE_eval_safe h0 hm hi
  ⟨h.2, h.1⟩

theorem tvAPOk_lt {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) :
    TcOk cfg witBits mem env (.bin .lt e1 e2) (if v1 < v2 then 1 else 0) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩, by
    change (if e1.eval cfg witBits mem env < e2.eval cfg witBits mem env then 1 else 0) = _
    rw [h1.2, h2.2]⟩

theorem tvAPOk_eq {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) :
    TcOk cfg witBits mem env (.bin .eq e1 e2) (if v1 = v2 then 1 else 0) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩, by
    change (if e1.eval cfg witBits mem env = e2.eval cfg witBits mem env then 1 else 0) = _
    rw [h1.2, h2.2]⟩

theorem tvAPOk_band {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) :
    TcOk cfg witBits mem env (.bin .band e1 e2) (v1 &&& v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩, by
    change (e1.eval cfg witBits mem env &&& e2.eval cfg witBits mem env) = _
    rw [h1.2, h2.2]⟩

theorem tvAPOk_bor {e1 e2 : MiniExpr K} {v1 v2 : ℕ} (h1 : TcOk cfg witBits mem env e1 v1)
    (h2 : TcOk cfg witBits mem env e2 v2) :
    TcOk cfg witBits mem env (.bin .bor e1 e2) (v1 ||| v2) :=
  ⟨⟨by simp [isMiniBinOp], h1.1, h2.1, trivial⟩, by
    change (e1.eval cfg witBits mem env ||| e2.eval cfg witBits mem env) = _
    rw [h1.2, h2.2]⟩

theorem tvAPOk_mod2 {e : MiniExpr K} {v : ℕ} (h : TcOk cfg witBits mem env e v)
    (h2W : 2 < 2 ^ cfg.W) :
    TcOk cfg witBits mem env (.bin .mod e (.const 2)) (v % 2) :=
  ⟨⟨by simp [isMiniBinOp], h.1, h2W, trivial⟩, by
    change (if (2 : ℕ) = 0 then 0 else e.eval cfg witBits mem env % 2) = v % 2
    rw [h.2]; rfl⟩

/-- Evaluate `e` above `fp` and swap it underneath `fp` into `vs`. -/
def tvAPPushUnder (e : MiniExpr K) : List MiniInstr :=
  seqMini (e.compile 0) (opMini .swap)

/-- Return three values `[e0, e1, e2]` on top of `vs`, freeing the current frame. -/
def tvAPRet3 (e0 e1 e2 : MiniExpr K) : List MiniInstr :=
  seqMini (tvAPPushUnder e2) (seqMini (tvAPPushUnder e1) (seqMini (e0.compile 0) freeFrameProg))

theorem tvAP_frameOk_lift {Mut : ℕ → Prop} {dataBits : ℕ → Bool} {fp : ℕ} {s1 s2 : MiniState}
    {stk1 stk2 vs1 vs2 cs : List ℕ}
    (hf1 : MiniFrameOk cfg Mut dataBits witBits s1 fp K env stk1 vs1 cs)
    (hok2 : MiniMachineOk cfg (frameMut Mut fp K) dataBits witBits s2 (stk2 ++ [fp] ++ vs2) cs)
    (hfr : MemFrame cfg.M (fun _ => False) s1 s2) :
    MiniFrameOk cfg Mut dataBits witBits s2 fp K env stk2 vs2 cs := by
  have hMin := cfg.minAddr_ge
  have hfpMin := hf1.2.1
  refine ⟨hok2, hfpMin, le_trans hf1.2.2.1 hfr.1, fun j => ?_⟩
  have hj : fp + j.1 < s1.mem.length := by have := hf1.2.2.1; omega
  exact (hfr.2 _ hj id (by omega)).trans (hf1.2.2.2 j)

theorem tvAP_pushUnder_ok {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp : ℕ} {s0 : MiniState} {vs cs : List ℕ} {Δ : ℕ} {e : MiniExpr K} {v : ℕ}
    (hE : ∀ s, FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      TcOk cfg witBits s.mem env e v)
    (hmax : s0.mem.length + Δ + e.memCost + 12 ≤ cfg.maxMem) :
    MiniStateOk lib (tvAPPushUnder e) cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ)
      (FrameInv cfg Mut dataBits witBits fp K s0 env (v :: vs) cs (Δ + e.memCost + 4))
      (e.timeCost + 1) := by
  let M1 : MiniState → Prop := fun s1 =>
    MiniFrameOk cfg Mut dataBits witBits s1 fp K env [v] vs cs ∧
    MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s1 ∧
    s1.mem.length ≤ s0.mem.length + Δ + e.memCost
  have h1 : MiniStateOk lib (e.compile 0) cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ) M1 e.timeCost :=
    miniExecBlockOk_mono
      (fun s hs => ⟨hs.1, (hE s hs).1, by have := hs.2.2; omega⟩)
      (fun s _ hs ⟨hf1, hfr1, hl1⟩ => by
        rw [(hE s hs).2] at hf1
        exact ⟨hf1, memFrame_false_to_frameMut hs.2.1 hfr1, by have := hs.2.2; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr env e [] vs cs)
  have h2 : MiniStateOk lib (opMini .swap) cfg dataBits witBits M1
      (FrameInv cfg Mut dataBits witBits fp K s0 env (v :: vs) cs (Δ + e.memCost + 4)) 1 :=
    miniExecBlockOk_mono
      (fun _ ⟨hf1, _, hl1⟩ => ⟨hf1.1, by omega⟩)
      (fun _ _ ⟨hf1, hfr01, hl1⟩ ⟨hok2, hfr12, hl2⟩ =>
        ⟨tvAP_frameOk_lift hf1 hok2 hfr12, memFrame_false_to_frameMut hfr01 hfr12, by omega⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_swap (a := fp) (b := v) vs cs))
  intro _ hext
  exact miniStateOk_seq h1 h2 hext

theorem tvAP_ret3_ok {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp : ℕ} {orig s0 : MiniState} {vs cs args : List ℕ} {Δ mc : ℕ}
    {e0 e1 e2 : MiniExpr K} {v0 v1 v2 : ℕ}
    {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hE2 : ∀ s, FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      TcOk cfg witBits s.mem env e2 v2)
    (hE1 : ∀ s, FrameInv cfg Mut dataBits witBits fp K s0 env (v2 :: vs) cs
      (Δ + e2.memCost + 4) s → TcOk cfg witBits s.mem env e1 v1)
    (hE0 : ∀ s, FrameInv cfg Mut dataBits witBits fp K s0 env (v1 :: v2 :: vs) cs
      (Δ + e2.memCost + 4 + e1.memCost + 4) s → TcOk cfg witBits s.mem env e0 v0)
    (hmc : e2.memCost + e1.memCost + e0.memCost + 24 ≤ mc)
    (hmax : s0.mem.length + Δ + mc ≤ cfg.maxMem)
    (hPost : ∀ s' : MiniState, PostMem orig.mem args s'.mem [v0, v1, v2]) :
    MiniStateOk lib (tvAPRet3 e0 e1 e2) cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ)
      (fun s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
        MemFrame cfg.M (fun a => fp ≤ a ∧ a < fp + K) s0 s' ∧
        s'.mem.length ≤ s0.mem.length + Δ + mc ∧ PostMem orig.mem args s'.mem res)
      (e2.timeCost + 1 + (e1.timeCost + 1 + (e0.timeCost + 2))) := by
  intro _ hext
  exact miniStateOk_seq
    (tvAP_pushUnder_ok (lib := lib) (e := e2) (v := v2) hE2 (by omega))
    (miniStateOk_seq
      (tvAP_pushUnder_ok (lib := lib) (e := e1) (v := v1) hE1 (by omega))
      (miniStateOk_post
        (miniStateOk_returnExpr (lib := lib) (e := e0) (envOf := readEnv fp K)
          (Δ := Δ + e2.memCost + 4 + e1.memCost + 4) (s0 := s0) (Mut := Mut) (fp := fp)
          (vs := v1 :: v2 :: vs) (cs := cs)
          (PostMem := fun _ a m r => PostMem orig.mem a m (r ++ [v1, v2])) (args := args)
          hBound
          (fun s hs => by
            rw [miniFrameOk_readEnv_eq hs.1]
            exact ⟨hs, (hE0 s hs).1, by have := hs.2.2; omega⟩)
          (fun s s' hs _ _ => by
            rw [miniFrameOk_readEnv_eq hs.1, (hE0 s hs).2]
            exact hPost s'))
        (fun _ ⟨res, hok, hfr, hml, hp⟩ =>
          ⟨res ++ [v1, v2], by simpa [List.append_assoc] using hok, hfr, by omega, hp⟩)
        le_rfl)) hext

/-- `ifJzMini` helper specialized to `FrameInv` and a known branch value `c`. -/
theorem tvAP_if_ok {lib bThen bElse : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp Δ mc BThen BElse c : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    {condE : MiniExpr K} {Q : MiniState → Prop}
    (hmc : condE.memCost ≤ mc)
    (hmax : s0.mem.length + Δ + mc + 12 ≤ cfg.maxMem)
    (hC : ∀ s, FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ s →
      TcOk cfg witBits s.mem env condE c)
    (hThen : c = 0 → MiniStateOk lib bThen cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + mc)) Q BThen)
    (hElse : c ≠ 0 → MiniStateOk lib bElse cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + mc)) Q BElse)
    (hQSafe : ∀ s, Q s → cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ cfg.maxMem)
    (hQPc : ∀ s p, Q s → Q { s with pc := p }) :
    MiniStateOk lib (seqMini (condE.compile 0) (ifJzMini bThen bElse)) cfg dataBits witBits
      (FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ) Q
      (condE.timeCost + max BThen BElse + 2) :=
  miniStateOk_ifExpr (Mut := Mut) (fp := fp)
    (P := FrameInv cfg Mut dataBits witBits fp K s0 env vs cs Δ) (Q := Q)
    (readEnv fp K) condE vs cs
    (fun s hs => by
      rw [miniFrameOk_readEnv_eq hs.1]
      exact ⟨hs.1, (hC s hs).1, by have := hs.2.2; omega⟩)
    (fun {_} hext _ ms _ _ hc hrel hlen hpc ⟨sp, hsp, hev, hfs, hfr, hml⟩ hcont => by
      rw [miniFrameOk_readEnv_eq hsp.1] at hev hfs
      rw [(hC sp hsp).2] at hev
      have hfi : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + mc) ms :=
        ⟨hfs, memFrame_false_to_frameMut hsp.2.1 hfr, by have := hsp.2.2; omega⟩
      exact hThen hev hext hc hrel hlen hpc hfi hcont)
    (fun {_} hext _ ms _ _ hc hrel hlen hpc ⟨sp, hsp, hev, hfs, hfr, hml⟩ hcont => by
      rw [miniFrameOk_readEnv_eq hsp.1] at hev hfs
      rw [(hC sp hsp).2] at hev
      have hfi : FrameInv cfg Mut dataBits witBits fp K s0 env vs cs (Δ + mc) ms :=
        ⟨hfs, memFrame_false_to_frameMut hsp.2.1 hfr, by have := hsp.2.2; omega⟩
      exact hElse hev hext hc hrel hlen hpc hfi hcont)
    hQSafe hQPc

/-- `MemFrame False`-preserving frame invariant for the read-only head stage. -/
def TVAPHeadFI (cfg : MiniCfg) (Mut : ℕ → Prop) (dataBits witBits : ℕ → Bool)
    (fp K : ℕ) (s0 : MiniState) (env : Fin K → ℕ) (stk vs cs : List ℕ) (Δ : ℕ)
    (s : MiniState) : Prop :=
  MiniFrameOk cfg Mut dataBits witBits s fp K env stk vs cs ∧
  MemFrame cfg.M (fun _ => False) s0 s ∧
  s.mem.length ≤ s0.mem.length + Δ

theorem tvAP_head_pick1 {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp Δ x : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hmax : s0.mem.length + Δ + 4 ≤ cfg.maxMem) :
    MiniStateOk lib (opMini .pick 1) cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] (x :: vs) cs Δ)
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [x] (x :: vs) cs (Δ + 2)) 1 :=
  miniExecBlockOk_mono
    (fun _ hs => ⟨hs.1.1, by have := hs.2.2; omega⟩)
    (fun _ _ hs ⟨hok', hfr', hl'⟩ =>
      ⟨tvAP_frameOk_lift hs.1 (by simpa using hok') hfr',
        memFrame_trans hs.2.1 hfr' (fun _ _ h => h), by have := hs.2.2; omega⟩)
    (fun _ _ => le_rfl)
    (miniExecBlockOk_of_blockOk (miniBlockOk_pick 1 (fp :: x :: vs) cs))

theorem tvAP_head_swapUnder {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp Δ x : ℕ} {s0 : MiniState} {vs cs : List ℕ}
    (hmax : s0.mem.length + Δ + 4 ≤ cfg.maxMem) :
    MiniStateOk lib (opMini .swap) cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [x] vs cs Δ)
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] (x :: vs) cs (Δ + 4)) 1 :=
  miniExecBlockOk_mono
    (fun _ hs => ⟨hs.1.1, by have := hs.2.2; omega⟩)
    (fun _ _ hs ⟨hok', hfr', hl'⟩ =>
      ⟨tvAP_frameOk_lift hs.1 hok' hfr',
        memFrame_trans hs.2.1 hfr' (fun _ _ h => h), by have := hs.2.2; omega⟩)
    (fun _ _ => le_rfl)
    (miniExecBlockOk_of_blockOk (miniBlockOk_swap (a := fp) (b := x) vs cs))

theorem tvAP_head_pushVar {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp Δ : ℕ} {s0 : MiniState} {vs cs : List ℕ} (i : Fin K)
    (hmax : s0.mem.length + Δ + 20 ≤ cfg.maxMem) :
    MiniStateOk lib (tvAPPushUnder (.var i)) cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] vs cs Δ)
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] (env i :: vs) cs (Δ + 12)) 5 := by
  have h1 : MiniStateOk lib ((MiniExpr.var i : MiniExpr K).compile 0) cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] vs cs Δ)
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [env i] vs cs (Δ + 8)) 4 :=
    miniExecBlockOk_mono
      (fun _ hs => ⟨hs.1, trivial, by have := hs.2.2; change _ + 8 + 12 ≤ _; omega⟩)
      (fun _ _ hs ⟨hf1, hfr1, hl1⟩ =>
        ⟨hf1, memFrame_trans hs.2.1 hfr1 (fun _ _ h => h), by
          have := hs.2.2; change _ ≤ _ + 8 at hl1; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr env (.var i) [] vs cs)
  intro _ hext
  exact miniStateOk_seq h1 (tvAP_head_swapUnder (by omega)) hext

theorem tvAP_head_retVar {lib : List MiniInstr} {Mut : ℕ → Prop} {dataBits : ℕ → Bool}
    {fp Δ : ℕ} {s0 : MiniState} {vs cs : List ℕ} (i : Fin K)
    (hBound : ∀ a, Mut a → cfg.minAddr ≤ a ∧ a < fp)
    (hmax : s0.mem.length + Δ + 20 ≤ cfg.maxMem) :
    MiniStateOk lib (seqMini ((MiniExpr.var i : MiniExpr K).compile 0) freeFrameProg)
      cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] vs cs Δ)
      (fun s' => MiniMachineOk cfg Mut dataBits witBits s' (env i :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s0 s' ∧ s'.mem.length ≤ s0.mem.length + Δ + 12) 6 := by
  have h1 : MiniStateOk lib ((MiniExpr.var i : MiniExpr K).compile 0) cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [] vs cs Δ)
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [env i] vs cs (Δ + 8)) 4 :=
    miniExecBlockOk_mono
      (fun _ hs => ⟨hs.1, trivial, by have := hs.2.2; change _ + 8 + 12 ≤ _; omega⟩)
      (fun _ _ hs ⟨hf1, hfr1, hl1⟩ =>
        ⟨hf1, memFrame_trans hs.2.1 hfr1 (fun _ _ h => h), by
          have := hs.2.2; change _ ≤ _ + 8 at hl1; omega⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr env (.var i) [] vs cs)
  have h2 : MiniStateOk lib freeFrameProg cfg dataBits witBits
      (TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [env i] vs cs (Δ + 8))
      (fun s' => MiniMachineOk cfg Mut dataBits witBits s' (env i :: vs) cs ∧
        MemFrame cfg.M (fun _ => False) s0 s' ∧ s'.mem.length ≤ s0.mem.length + Δ + 12) 2 :=
    miniExecBlockOk_mono
      (fun _ hs => ⟨hs.1, by have := hs.2.2; omega⟩)
      (fun _ _ hs ⟨hok', hfr', hl'⟩ =>
        ⟨hok', memFrame_trans hs.2.1 hfr' (fun _ _ h => h), by have := hs.2.2; omega⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_freeFrame env (env i) vs cs hBound))
  intro _ hext
  exact miniStateOk_seq h1 h2 hext

theorem tvAP_head_call {sub lib : List MiniInstr} {entryOff : ℕ} {Mut : ℕ → Prop}
    {dataBits : ℕ → Bool} {fp Δ maxE maxT : ℕ} {s0 : MiniState} {stk vs cs : List ℕ}
    {argEs : List (MiniExpr K)} {preArgs tailArgs : List ℕ}
    {PreMem : List ℕ → List ℕ → Prop} {PostMem : List ℕ → List ℕ → List ℕ → List ℕ → Prop}
    {MemExtra TimeCost : List ℕ → ℕ}
    (hSub : MiniSubSpec sub lib entryOff cfg dataBits witBits PreMem PostMem MemExtra TimeCost)
    (hPreF : ∀ (m0 m1 : MiniState) a, MemFrame cfg.M (fun _ => False) m0 m1 →
      PreMem m0.mem a → PreMem m1.mem a)
    (hPostF : ∀ (m0 m1 m2 : MiniState) a res, MemFrame cfg.M (fun _ => False) m0 m1 →
      PostMem m1.mem a m2.mem res → PostMem m0.mem a m2.mem res)
    (hRes1 : ∀ m0 a m1 res, PostMem m0 a m1 res → res.length = 1)
    (hst : stk = tailArgs)
    {Extra : MiniState → Prop}
    (hA : ∀ s, TVAPHeadFI cfg Mut dataBits witBits fp K s0 env stk vs cs Δ s → Extra s →
      TcArgsOk cfg witBits s.mem env argEs preArgs)
    (hPre : ∀ s, TVAPHeadFI cfg Mut dataBits witBits fp K s0 env stk vs cs Δ s → Extra s →
      PreMem s.mem (preArgs ++ tailArgs))
    (hExtra : ∀ s1 s2, MemFrame cfg.M (fun _ => False) s1 s2 → Extra s1 → Extra s2)
    (hME : MemExtra (preArgs ++ tailArgs) ≤ maxE)
    (hTC : TimeCost (preArgs ++ tailArgs) ≤ maxT)
    (hmax : s0.mem.length + Δ + argsMemCost argEs + maxE + 14 ≤ cfg.maxMem) :
    MiniStateOk lib (seqMini (compileArgs stk.length argEs) [⟨.call, entryOff⟩])
      cfg dataBits witBits
      (fun s => TVAPHeadFI cfg Mut dataBits witBits fp K s0 env stk vs cs Δ s ∧ Extra s)
      (fun s' => ∃ rv sIn, TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [rv] vs cs
          (Δ + argsMemCost argEs + maxE + 2) s' ∧
        Extra sIn ∧ MemFrame cfg.M (fun _ => False) sIn s' ∧
        PostMem sIn.mem (preArgs ++ tailArgs) s'.mem [rv])
      (argsTimeCost argEs + (maxT + 2)) := by
  let M1 : MiniState → Prop := fun s1 =>
    TVAPHeadFI cfg Mut dataBits witBits fp K s0 env (preArgs ++ tailArgs) vs cs
      (Δ + argsMemCost argEs) s1 ∧ Extra s1 ∧ PreMem s1.mem (preArgs ++ tailArgs)
  have h1 : MiniStateOk lib (compileArgs stk.length argEs) cfg dataBits witBits
      (fun s => TVAPHeadFI cfg Mut dataBits witBits fp K s0 env stk vs cs Δ s ∧ Extra s)
      M1 (argsTimeCost argEs) :=
    miniExecBlockOk_mono
      (fun s ⟨hs, he⟩ => ⟨hs.1, (hA s hs he).1, by have := hs.2.2; omega⟩)
      (fun s s1 ⟨hs, he⟩ ⟨hf1, hfr1, hl1⟩ => by
        rw [(hA s hs he).2, hst] at hf1
        exact ⟨⟨hf1, memFrame_trans hs.2.1 hfr1 (fun _ _ h => h), by have := hs.2.2; omega⟩,
          hExtra s s1 hfr1 he, hPreF s s1 _ hfr1 (hPre s hs he)⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_compileArgs env argEs stk vs cs)
  have h2 : MiniStateOk lib [⟨.call, entryOff⟩] cfg dataBits witBits M1
      (fun s' => ∃ rv sIn, TVAPHeadFI cfg Mut dataBits witBits fp K s0 env [rv] vs cs
          (Δ + argsMemCost argEs + maxE + 2) s' ∧
        Extra sIn ∧ MemFrame cfg.M (fun _ => False) sIn s' ∧
        PostMem sIn.mem (preArgs ++ tailArgs) s'.mem [rv])
      (maxT + 2) :=
    miniExecBlockOk_mono
      (fun _ ⟨hs1, _, hp1⟩ => ⟨by simpa using hs1.1, hp1, by have := hs1.2.2; omega⟩)
      (fun s1 _ ⟨hs1, he1, _⟩ ⟨res, hf2, hfr12, hl2, hp12⟩ => by
        obtain ⟨rv, rfl⟩ := List.length_eq_one_iff.mp (hRes1 _ _ _ _ hp12)
        exact ⟨rv, s1, ⟨by simpa using hf2, memFrame_trans hs1.2.1 hfr12 (fun _ _ h => h), by
          have := hs1.2.2; omega⟩, he1, hfr12, hp12⟩)
      (fun _ _ => by omega)
      (miniFrameOk_call (Mut := Mut) (fp := fp) hSub
        (fun m a _ _ _ _ hp => hPreF m _ a (memFrame_callPush cfg m _) hp)
        (fun m0 m1 m2 a res h01 _ hp => hPostF m0 m1 m2 a res h01 hp)
        env (preArgs ++ tailArgs) [] vs cs)
  intro _ hext
  exact miniStateOk_seq h1 h2 hext

end VMHelpers

/-! ## Code and cost definitions -/

section CodeDefs

/-- `a0 = tvA0 p jj` in the head frame (`0: P`, `1: jj`). -/
def tvAPA0E : MiniExpr 8 :=
  .bin .add (.bin .add (.bin .add (.bin .add
    (.bin .add (.bin .add (.const 1) (slotE 0 0)) (.bin .mul (.var 1) (slotE 0 23)))
    (slotE 0 15)) (slotE 0 16)) (.const 1)) (slotE 0 17)

/-- Arguments to `et2`: `[a0, a, Q, irredQ, logQ, e, cmnPtr, pat]`. -/
def tvAPEt2Args : List (MiniExpr 8) :=
  [tvAPA0E, slotE 0 8, slotE 0 19, slotE 0 25, slotE 0 18, .var 3, .var 4, .var 5]

/-- Head-stage body (`K = 8`): calls `et2`, `ufq`, `tsq` and leaves
`[P, jj, tblsPtr, cur, opPtr, qPtr, xPtr]` on the value stack. -/
def tvAPHeadBody (L : TVAuditLib) : List MiniInstr :=
  let sEt2 := seqMini (compileArgs 0 tvAPEt2Args) [⟨.call, L.et2Off⟩]
  let sUfq := seqMini (seqMini (compileArgs 1 [slotE (K := 8) 0 3, slotE 0 7]) [⟨.call, L.ufqOff⟩])
    (opMini .swap)
  let sTsq := seqMini (opMini .pick 1)
    (seqMini (seqMini (compileArgs 1 [slotE (K := 8) 0 7, .var 7]) [⟨.call, L.tsqOff⟩])
      (opMini .swap))
  let sFin := seqMini (tvAPPushUnder (.var (K := 8) 7))
    (seqMini (tvAPPushUnder (.var (K := 8) 6))
    (seqMini (tvAPPushUnder (.var (K := 8) 2))
    (seqMini (tvAPPushUnder (.var (K := 8) 1))
    (seqMini ((MiniExpr.var (K := 8) 0).compile 0) freeFrameProg))))
  seqMini sEt2 (seqMini sUfq (seqMini sTsq sFin))

/-- Head stage: `[P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr]` →
`[P, jj, tblsPtr, cur, opPtr, qPtr, xPtr]`. -/
def tvAPHeadCode (L : TVAuditLib) : List MiniInstr :=
  seqMini (allocFrameProg 8 8) (tvAPHeadBody L)

/-- Tail-stage helpers (`K = 11`): `0: P`, `1: jj`, `2: tblsPtr`, `3: curV`, `4: opPtr`,
`5: qPtr`, `6: xPtr`, `7: ok`, `8: r1`, `9: r2`, `10: tmp`. -/
def tvAPSetVar (i : Fin 11) (e : MiniExpr 11) : List MiniInstr :=
  seqMini (e.compile 0) (setLocalProg 0 i.1)

def tvAPCallSet (off : ℕ) (argEs : List (MiniExpr 11)) (i : Fin 11) : List MiniInstr :=
  seqMini (compileArgs 0 argEs) (seqMini [⟨.call, off⟩] (setLocalProg 0 i.1))

def tvAPTagE : MiniExpr 11 := .load (.var 4)

def tvAPCondQ1E : MiniExpr 11 := .bin .lt (.const 1) tvAPTagE

def tvAPCondQ2E : MiniExpr 11 :=
  .bin .band (.var 7)
    (.bin .bor (.bin .bor (.bin .eq tvAPTagE (.const 2)) (.bin .eq tvAPTagE (.const 3)))
      (.bin .eq tvAPTagE (.const 6)))

def tvAPStrideE : MiniExpr 11 :=
  let qE : MiniExpr 11 := .bin .shl (.const 1) (slotE 0 3)
  let coeffE : MiniExpr 11 :=
    .bin .mul (.bin .add (.bin .mul (.const 2) (slotE 0 7)) (.const 1)) (slotE 0 3)
  let trialE : MiniExpr 11 :=
    .bin .add coeffE (.bin .mul (.bin .mul qE qE) (.bin .add (.const 1) (slotE 0 10)))
  .bin .add (slotE 0 20) (.bin .mul (slotE 0 20) trialE)

def tvAPNextCurE : MiniExpr 11 :=
  .bin .add (.bin .add (.var 3) (slotE 0 3)) tvAPStrideE

def tvAPCertArgs (rSlot : Fin 11) (qOffE : MiniExpr 11) : List (MiniExpr 11) :=
  let idxE : MiniExpr 11 := .bin .add (.var 2) (.bin .mul (.const 2) (.var 10))
  [.var 0, .var 10, .load idxE, .load (.bin .add idxE (.const 1)), qOffE,
    .bin .add (.var 3) (slotE 0 3), .var rSlot]

def tvAPQueryCode (L : TVAuditLib) (condE jE qOffE : MiniExpr 11) (rSlot : Fin 11) :
    List MiniInstr :=
  let doCert : List MiniInstr :=
    seqMini (tvAPCallSet coreOffs.offReadFEWit [slotE 0 3, .var 3] rSlot)
      (seqMini (tvAPCallSet L.certOff (tvAPCertArgs rSlot qOffE) 7)
        (tvAPSetVar 3 tvAPNextCurE))
  seqMini (condE.compile 0) (ifJzMini []
    (seqMini (tvAPSetVar 10 jE)
      (seqMini ((MiniExpr.bin (K := 11) .lt (.var 10) (.var 1)).compile 0)
        (ifJzMini (tvAPSetVar 7 (.const 0)) doCert))))

def tvAPEtsrArgs : List (MiniExpr 11) :=
  [slotE 0 24, slotE 0 3, slotE 0 7, .var 4, .var 6, .var 8, .var 9]

def tvAPGfMulArgs : List (MiniExpr 11) :=
  [slotE 0 24, slotE 0 3, .load (.bin .add (.var 6) (slotE 0 7)), .var 10]

/-- Tail-stage body (`K = 11`). -/
def tvAPTailBody (L : TVAuditLib) : List MiniInstr :=
  let q1 := tvAPQueryCode L tvAPCondQ1E (.load (.var 5)) (.bin .add (.var 5) (.const 2)) 8
  let q2 := tvAPQueryCode L tvAPCondQ2E (.load (.bin .add (.var 5) (.const 1)))
    (.bin .add (.bin .add (.var 5) (.const 2)) (slotE 0 7)) 9
  seqMini (tvAPSetVar 7 (.const 1))
    (seqMini q1 (seqMini q2
    (seqMini (tvAPCallSet L.etsrOff tvAPEtsrArgs 10)
    (seqMini (tvAPCallSet fieldOffs.offGfMul tvAPGfMulArgs 10)
    (tvAPRet3 (K := 11) (.var 7) (.var 3) (.bin .mod (.var 10) (.const 2)))))))

/-- Tail stage: `[P, jj, tblsPtr, cur, opPtr, qPtr, xPtr]` → `[ok2, cur2, bit]`. -/
def tvAPTailCode (L : TVAuditLib) : List MiniInstr :=
  seqMini (allocFrameProg 7 11) (tvAPTailBody L)

/-- Full pattern-step subroutine: `[P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr]` →
`[ok, cur', bit]`. -/
def tvPatStepCode (L : TVAuditLib) : List MiniInstr :=
  seqMini (tvAPHeadCode L) (tvAPTailCode L)

/-- Callee memory/time costs for `readFEWit` and `gfMul`. -/
def tvAPReadFEMem (m : ℕ) : ℕ := 5 + 4 + 14 * 2 + (m * 120 + 100)
def tvAPReadFETime (m : ℕ) : ℕ := 2 + 6 * 2 + (28 + (m + 1) * 65)
def tvAPGfMulMem (m : ℕ) : ℕ := 5 + 4 + 14 * 4 + (m * 370 + 360)
def tvAPGfMulTime (m : ℕ) : ℕ := 2 + 6 * 4 + (m * 198 + 262)

/-- Per-query memory/time budget. -/
def tvAPQMem (M : ℕ) : ℕ := tvAPReadFEMem (tvParams M).m + tvCertMem M + 800
def tvAPQTime (M : ℕ) : ℕ := tvAPReadFETime (tvParams M).m + tvCertTime M + 400

def tvAPHeadBodyMem (M : ℕ) : ℕ :=
  let p := tvParams M
  et2Mem p.a p.logQ + ufqMem p.m p.b + tsqMem p.b + 600

def tvAPHeadBodyTime (M : ℕ) : ℕ :=
  let p := tvParams M
  et2Time p.a p.logQ + ufqTime p.m p.b + tsqTime p.b + 300

def tvAPHeadMem (M : ℕ) : ℕ := 8 + 4 + 14 * 8 + tvAPHeadBodyMem M
def tvAPHeadTime (M : ℕ) : ℕ := 2 + 6 * 8 + tvAPHeadBodyTime M

def tvAPTailBodyMem (M : ℕ) : ℕ :=
  let p := tvParams M
  2 * tvAPQMem M + etsrMem p.m + tvAPGfMulMem p.m + 600

def tvAPTailBodyTime (M : ℕ) : ℕ :=
  let p := tvParams M
  2 * tvAPQTime M + etsrTime p.m + tvAPGfMulTime p.m + 300

def tvAPTailMem (M : ℕ) : ℕ := 11 + 4 + 14 * 7 + tvAPTailBodyMem M
def tvAPTailTime (M : ℕ) : ℕ := 2 + 6 * 7 + tvAPTailBodyTime M

/-- Extra memory bound of `tvPatStepCode`. -/
def tvPatMem (M : ℕ) : ℕ := tvAPHeadMem M + tvAPTailMem M

/-- Step-count bound of `tvPatStepCode`. -/
def tvPatTime (M : ℕ) : ℕ := tvAPHeadTime M + tvAPTailTime M

theorem tvAP_headBodyMem_eq (M : ℕ) :
    tvAPHeadBodyMem M =
      et2Mem (tvParams M).a (tvParams M).logQ + ufqMem (tvParams M).m (tvParams M).b +
        tsqMem (tvParams M).b + 600 := rfl

theorem tvAP_headBodyTime_eq (M : ℕ) :
    tvAPHeadBodyTime M =
      et2Time (tvParams M).a (tvParams M).logQ + ufqTime (tvParams M).m (tvParams M).b +
        tsqTime (tvParams M).b + 300 := rfl

theorem tvAP_qMem_eq (M : ℕ) :
    tvAPQMem M = tvAPReadFEMem (tvParams M).m + tvCertMem M + 800 := rfl

theorem tvAP_qTime_eq (M : ℕ) :
    tvAPQTime M = tvAPReadFETime (tvParams M).m + tvCertTime M + 400 := rfl

theorem tvAP_tailBodyMem_eq (M : ℕ) :
    tvAPTailBodyMem M =
      2 * tvAPQMem M + etsrMem (tvParams M).m + tvAPGfMulMem (tvParams M).m + 600 := rfl

theorem tvAP_tailBodyTime_eq (M : ℕ) :
    tvAPTailBodyTime M =
      2 * tvAPQTime M + etsrTime (tvParams M).m + tvAPGfMulTime (tvParams M).m + 300 := rfl

end CodeDefs

/-! ## Head-stage verification -/

section HeadProof

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian
  readFieldElem unpackFieldQuery t5StageQueries evalT5StageRule evalT2SampleAddr evalDeg30Addr
  findCommonRows checkT3MajorityCert gfMul tvReadStageParam tvArrPat tvAddr tvCmn tvOp tvCert
  tvPatRes tvAPQStep tvPatStep tvPatStepG tvWitList
  et2Mem et2Time ufqMem ufqTime tsqMem tsqTime

/-- Intermediate postcondition of `tvAPHeadCode` (and precondition of `tvAPTailCode`). -/
def TVAPMidOk (cfg : MiniCfg) (dataBits : ℕ → Bool) (m0 : List ℕ) (args : List ℕ)
    (m1 : List ℕ) (res : List ℕ) : Prop :=
  ∃ P jj tblsPtr e cmnPtr pat cur opPtr qPtr xPtr,
    args = [P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr] ∧
    res = [P, jj, tblsPtr, cur, opPtr, qPtr, xPtr] ∧
    let p := tvParams cfg.M
    let x := tvDataX cfg dataBits
    let op := tvOp p jj
    let cmn := tvCmn cfg.M x p jj e
    let uq := unpackFieldQuery p.m p.b
      (tvAddr p (tvArrPat p (tvReadStageParam cfg.M x p jj).arrExt cmn e pat) e)
    let qs := t5StageQueries p.b op uq.1
    TVParamsMemOk cfg m1 P p ∧ tvValid cfg.M p ∧ jj < p.J ∧
    tvParamsValid cfg.M x p = true ∧
    (∀ stored, StoredTblsMemOk cfg m0 tblsPtr jj p.tblEntries stored →
      StoredTblsMemOk cfg m1 tblsPtr jj p.tblEntries stored) ∧
    (∃ stored, StoredTblsMemOk cfg m1 tblsPtr jj p.tblEntries stored ∧
      TVStoredShape cfg dataBits jj stored) ∧
    T5OpMemOk cfg m1 opPtr op ∧ cur + tvPatCost p < 2 ^ cfg.W ∧
    TVAPXOk cfg m1 xPtr p uq.1 uq.2 ∧ TVAPQOk cfg m1 qPtr p qs

theorem tvAP_a0_ok {cfg : MiniCfg} {witBits : ℕ → Bool} {mem : List ℕ} {env : Fin 8 → ℕ}
    {P jj : ℕ} (h0 : env 0 = P) (h1 : env 1 = jj)
    (hm : TVParamsMemOk cfg mem P (tvParams cfg.M))
    (ha0 : tvA0 (tvParams cfg.M) jj ≤ cfg.M) :
    TcOk cfg witBits mem env tvAPA0E (tvA0 (tvParams cfg.M) jj) := by
  have hMW := cfg.hMW
  have h1W : 1 < 2 ^ cfg.W := lt_of_lt_of_le (by decide)
    (Nat.pow_le_pow_right (by decide) cfg.hW5)
  have hdef : tvA0 (tvParams cfg.M) jj =
      1 + (tvParams cfg.M).n + jj * (tvParams cfg.M).recBits +
        (tvParams cfg.M).jBlkBits + (tvParams cfg.M).tPosBits + 1 +
        (tvParams cfg.M).rPrefLen := rfl
  have s0 := tvAPOk_slot (witBits := witBits) (hK := by decide) h0 hm (i := 0) (by decide)
  have s23 := tvAPOk_slot (witBits := witBits) (hK := by decide) h0 hm (i := 23) (by decide)
  have s15 := tvAPOk_slot (witBits := witBits) (hK := by decide) h0 hm (i := 15) (by decide)
  have s16 := tvAPOk_slot (witBits := witBits) (hK := by decide) h0 hm (i := 16) (by decide)
  have s17 := tvAPOk_slot (witBits := witBits) (hK := by decide) h0 hm (i := 17) (by decide)
  change TcOk _ _ _ _ _ (tvParams cfg.M).n at s0
  change TcOk _ _ _ _ _ (tvParams cfg.M).recBits at s23
  change TcOk _ _ _ _ _ (tvParams cfg.M).jBlkBits at s15
  change TcOk _ _ _ _ _ (tvParams cfg.M).tPosBits at s16
  change TcOk _ _ _ _ _ (tvParams cfg.M).rPrefLen at s17
  rw [hdef] at ha0
  have e1 := tcOk_add (tcOk_const h1W) s0 (by omega)
  have e2 := tcOk_mul (tcOk_congr (tcOk_var 1) h1) s23 (by omega)
  have e3 : TcOk cfg witBits mem env (.bin .add _ _) _ := tcOk_add e1 e2 (by omega)
  have e4 := tcOk_add e3 s15 (by omega)
  have e5 := tcOk_add e4 s16 (by omega)
  have e6 := tcOk_add e5 (tcOk_const h1W) (by omega)
  exact tcOk_congr (tcOk_add e6 s17 (by omega)) hdef.symm

theorem tvAP_head_a_le {cfg : MiniCfg} {jj : ℕ} (hf : TvFacts cfg.M cfg.W (tvParams cfg.M))
    (hs : TvShape (tvParams cfg.M)) (hv : tvValid cfg.M (tvParams cfg.M))
    (hjj : jj < (tvParams cfg.M).J) :
    (tvParams cfg.M).a ≤ cfg.M ∧ (tvParams cfg.M).b + 1 ≤ (tvParams cfg.M).a ∧
      2 + 2 * (tvParams cfg.M).b < 2 ^ cfg.W := by
  have hl := (hf.layout jj hjj).2.2
  have hQpos : 1 ≤ (tvParams cfg.M).Q := by rw [hs.Q]; exact Nat.one_le_two_pow
  have haQ : (tvParams cfg.M).a ≤ (tvParams cfg.M).a * (tvParams cfg.M).Q :=
    Nat.le_mul_of_pos_right _ hQpos
  have ha := hv.ha
  have hba : (tvParams cfg.M).b + 1 ≤ ((tvParams cfg.M).b + 1) * (tvParams cfg.M).m :=
    Nat.le_mul_of_pos_right _ hf.mpos
  have hb := hv.2.2.2.1
  have hbq := hf.hq.2.2.2.2.2.2.2.1
  exact ⟨by omega, by omega, by omega⟩

theorem tvAP_head_costs :
    argsMemCost tvAPEt2Args = 176 ∧ argsTimeCost tvAPEt2Args = 88 ∧
    argsMemCost [slotE (K := 8) 0 3, slotE 0 7] = 28 ∧
    argsTimeCost [slotE (K := 8) 0 3, slotE 0 7] = 14 ∧
    argsMemCost [slotE (K := 8) 0 7, .var 7] = 22 ∧
    argsTimeCost [slotE (K := 8) 0 7, .var 7] = 11 := by
  decide

/-- Fixed context of `tvAPHeadBody`. -/
structure TVAPHeadCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  P : ℕ
  jj : ℕ
  tblsPtr : ℕ
  e : ℕ
  cmnPtr : ℕ
  pat : ℕ
  cur : ℕ
  opPtr : ℕ

abbrev TVAPHeadCtx.p (c : TVAPHeadCtx) : TVParams := tvParams c.cfg.M
abbrev TVAPHeadCtx.x (c : TVAPHeadCtx) : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
abbrev TVAPHeadCtx.cmn (c : TVAPHeadCtx) : List (Fin c.p.a) := tvCmn c.cfg.M c.x c.p c.jj c.e
abbrev TVAPHeadCtx.op (c : TVAPHeadCtx) : T5StageOp := tvOp c.p c.jj

def TVAPHeadCtx.arrPat (c : TVAPHeadCtx) : Fin c.p.a → Fin c.p.Q → Bool :=
  tvArrPat c.p (tvReadStageParam c.cfg.M c.x c.p c.jj).arrExt c.cmn c.e c.pat

def TVAPHeadCtx.uq (c : TVAPHeadCtx) : (Fin c.p.b → ℕ) × ℕ :=
  unpackFieldQuery c.p.m c.p.b (tvAddr c.p c.arrPat c.e)

def TVAPHeadCtx.qs (c : TVAPHeadCtx) : (ℕ × (Fin c.p.b → ℕ)) × (ℕ × (Fin c.p.b → ℕ)) :=
  t5StageQueries c.p.b c.op c.uq.1

def TVAPHeadCtx.env (c : TVAPHeadCtx) : Fin 8 → ℕ :=
  fun j => ([c.P, c.jj, c.tblsPtr, c.e, c.cmnPtr, c.pat, c.cur, c.opPtr] : List ℕ).getD j.1 0

def TVAPHeadCtx.HFI (c : TVAPHeadCtx) (stk vs : List ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  TVAPHeadFI c.cfg c.Mut c.dataBits c.witBits c.fp 8 c.s0 c.env stk vs c.cs Δ s

def TVAPHeadCtx.Final (c : TVAPHeadCtx) (s' : MiniState) : Prop :=
  ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 8) c.s0 s' ∧
    s'.mem.length ≤ c.s0.mem.length + tvAPHeadBodyMem c.cfg.M ∧
    TVAPMidOk c.cfg c.dataBits c.orig.mem
      [c.P, c.jj, c.tblsPtr, c.e, c.cmnPtr, c.pat, c.cur, c.opPtr] s'.mem res

def TVAPHeadCtx.AddrOk (c : TVAPHeadCtx) (mem : List ℕ) (addrPtr : ℕ) : Prop :=
  addrPtr + c.p.a < mem.length ∧ addrPtr + c.p.a < 2 ^ c.cfg.W ∧
  ∀ r : Fin c.p.a, addrPtr + r.val < mem.length ∧ addrPtr + r.val ≠ c.cfg.M ∧
    mem.getD (addrPtr + r.val) 0 =
      if evalT2SampleAddr c.p.irredQ c.p.logQ c.e c.arrPat r then 1 else 0

structure TVAPHeadCtx.Ok (c : TVAPHeadCtx) : Prop where
  hBound : ∀ a, c.Mut a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p
  hv : tvValid c.cfg.M c.p
  hjj : c.jj < c.p.J
  he : c.e < c.p.tblEntries
  hpv : tvParamsValid c.cfg.M c.x c.p = true
  hStEx : ∃ stored, StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.jj c.p.tblEntries stored ∧
    TVStoredShape c.cfg c.dataBits c.jj stored
  hCmn : TVCmnMemOk c.cfg c.orig.mem c.cmnPtr c.cmn
  hPat : c.pat < 2 ^ c.cmn.length
  hOp : T5OpMemOk c.cfg c.orig.mem c.opPtr c.op
  hCur : c.cur + tvPatCost c.p < 2 ^ c.cfg.W
  hf : TvFacts c.cfg.M c.cfg.W c.p
  hs : TvShape c.p
  hmax : c.s0.mem.length + tvAPHeadBodyMem c.cfg.M ≤ c.cfg.maxMem

theorem tvAP_head_addrOk_frame {c : TVAPHeadCtx} {s1 s2 : MiniState} {addrPtr : ℕ}
    (hfr : MemFrame c.cfg.M (fun _ => False) s1 s2) (h : c.AddrOk s1.mem addrPtr) :
    c.AddrOk s2.mem addrPtr := by
  refine ⟨lt_of_lt_of_le h.1 hfr.1, h.2.1, fun r => ?_⟩
  obtain ⟨hl, hM, hv⟩ := h.2.2 r
  exact ⟨lt_of_lt_of_le hl hfr.1, hM, by rw [tvAP_getD_frame hfr hl id hM]; exact hv⟩

theorem tvAP_head_step_et2 {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPHeadCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits) :
    MiniStateOk lib (seqMini (compileArgs 0 tvAPEt2Args) [⟨.call, L.et2Off⟩])
      c.cfg c.dataBits c.witBits (c.HFI [] c.vs 0)
      (fun s1 => ∃ addrPtr, c.HFI [addrPtr] c.vs (et2Mem c.p.a c.p.logQ + 178) s1 ∧
        c.AddrOk s1.mem addrPtr)
      (et2Time c.p.a c.p.logQ + 90) := by
  obtain ⟨hc0, hc1, _, _, _, _⟩ := tvAP_head_costs
  have hl := (hc.hf.layout c.jj hc.hjj).2.2
  have hMW := c.cfg.hMW
  have hraw : MiniStateOk lib (seqMini (compileArgs 0 tvAPEt2Args) [⟨.call, L.et2Off⟩])
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] c.vs 0 s ∧ MemFrame c.cfg.M (fun _ => False) c.orig s)
      (fun s' => ∃ rv sIn, c.HFI [rv] c.vs
          (0 + argsMemCost tvAPEt2Args + et2Mem c.p.a c.p.logQ + 2) s' ∧
        MemFrame c.cfg.M (fun _ => False) c.orig sIn ∧
        MemFrame c.cfg.M (fun _ => False) sIn s' ∧
        EvalT2PatAddrPost c.cfg c.dataBits sIn.mem
          ([tvA0 c.p c.jj, c.p.a, c.p.Q, c.p.irredQ, c.p.logQ, c.e, c.cmnPtr, c.pat] ++ [])
          s'.mem [rv])
      (argsTimeCost tvAPEt2Args + (et2Time c.p.a c.p.logQ + 2)) :=
    tvAP_head_call (lib := lib) (env := c.env) (s0 := c.s0) (stk := []) (vs := c.vs)
    (cs := c.cs) (Δ := 0) (argEs := tvAPEt2Args) (tailArgs := [])
    (preArgs := [tvA0 c.p c.jj, c.p.a, c.p.Q, c.p.irredQ, c.p.logQ, c.e, c.cmnPtr, c.pat])
    (maxE := et2Mem c.p.a c.p.logQ) (maxT := et2Time c.p.a c.p.logQ)
    (Extra := fun s => MemFrame c.cfg.M (fun _ => False) c.orig s)
    hS.et2 (fun _ _ _ => tvAP_et2Pre_frame) (fun _ _ _ _ _ => tvAP_et2Post_frame)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl) rfl
    (fun s _ hfr => by
      have hPs := tvParamsMemOk_frameFalse hfr hc.hP
      have h0 : c.env 0 = c.P := rfl
      have s8 := tvAPOk_slot (witBits := c.witBits) (hK := by decide) h0 hPs (i := 8) (by decide)
      have s19 := tvAPOk_slot (witBits := c.witBits) (hK := by decide) h0 hPs (i := 19) (by decide)
      have s25 := tvAPOk_slot (witBits := c.witBits) (hK := by decide) h0 hPs (i := 25) (by decide)
      have s18 := tvAPOk_slot (witBits := c.witBits) (hK := by decide) h0 hPs (i := 18) (by decide)
      exact tcArgsOk_cons (tvAP_a0_ok rfl rfl hPs (by dsimp only [TVAPHeadCtx.p] at hl; omega))
        (tcArgsOk_cons s8 (tcArgsOk_cons s19 (tcArgsOk_cons s25 (tcArgsOk_cons s18
        (tcArgsOk_cons (tcOk_var 3) (tcArgsOk_cons (tcOk_var 4)
        (tcArgsOk_cons (tcOk_var 5) tcArgsOk_nil))))))))
    (fun s _ hfr => by
      have hcmn := hc.hCmn
      have hgc := tvAP_getD_frame hfr hcmn.2.2.1 id hcmn.2.2.2.1
      refine ⟨tvA0 c.p c.jj, c.p.a, c.p.Q, c.p.irredQ, c.p.logQ, c.e, c.cmnPtr, c.pat, rfl,
        hc.hs.Q, hc.hf.irredQ.1, hc.hf.irredQ.2, hc.hs.Q ▸ hc.hf.aQ, hc.hf.logQW,
        lt_trans hc.he hc.hf.hD.2.2, by omega, hcmn.2.1, lt_of_lt_of_le hcmn.2.2.1 hfr.1,
        hcmn.2.2.2.1, by rw [hgc, hcmn.2.2.2.2.1]; exact hcmn.1, fun j hj => ?_⟩
      rw [hgc, hcmn.2.2.2.2.1] at hj
      exact ⟨lt_of_lt_of_le (hcmn.2.2.2.2.2 j hj).1 hfr.1, (hcmn.2.2.2.2.2 j hj).2.1⟩)
    (fun _ _ hfr h1 => memFrame_trans h1 hfr (fun _ _ h => h))
    le_rfl le_rfl (by
      have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm
      generalize et2Mem c.p.a c.p.logQ = A at hm ⊢; omega)
  refine fun {_} hext => miniStateOk_mono
    (fun _ hs => ⟨hs, memFrame_trans hc.hfr0 hs.2.1 (fun _ _ h => h)⟩)
    (fun s1 ⟨ap, sIn, hf1, hfrIn, _, hp⟩ => by
      rcases hp with ⟨_, _, _, _, _, _, _, _, _, ha, hr, _, haL, haW, hbits, hsem⟩
      simp only [List.append_nil, List.cons.injEq, and_true] at ha hr
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ha; subst hr
      have hcmn := hc.hCmn
      have hgc := tvAP_getD_frame hfrIn hcmn.2.2.1 id hcmn.2.2.2.1
      have hC0 : c.cmnPtr < sIn.mem.length ∧ c.cmnPtr ≠ c.cfg.M ∧
          ∀ j, j < sIn.mem.getD c.cmnPtr 0 →
            c.cmnPtr + 1 + j < sIn.mem.length ∧ c.cmnPtr + 1 + j ≠ c.cfg.M := by
        refine ⟨lt_of_lt_of_le hcmn.2.2.1 hfrIn.1, hcmn.2.2.2.1, fun j hj => ?_⟩
        rw [hgc, hcmn.2.2.2.2.1] at hj
        exact ⟨lt_of_lt_of_le (hcmn.2.2.2.2.2 j hj).1 hfrIn.1, (hcmn.2.2.2.2.2 j hj).2.1⟩
      have hS0 := hsem hC0 c.cmn (by rw [hgc]; exact hcmn.2.2.2.2.1.symm)
        (fun j hj => by
          rw [tvAP_getD_frame hfrIn (hcmn.2.2.2.2.2 j hj).1 id (hcmn.2.2.2.2.2 j hj).2.1]
          exact (hcmn.2.2.2.2.2 j hj).2.2)
      dsimp only at hS0
      exact ⟨ap, by rw [show 0 + argsMemCost tvAPEt2Args + et2Mem c.p.a c.p.logQ + 2 =
          et2Mem c.p.a c.p.logQ + 178 by omega] at hf1; exact hf1,
        haL, haW, fun r => ⟨(hbits r.val r.isLt).1, (hbits r.val r.isLt).2.1, by
          dsimp only [TVAPHeadCtx.arrPat]
          exact tvAP_et2_bit_eq c.cfg c.dataBits c.p c.jj c.e c.pat c.cmn
            (s1.mem.getD (ap + r.val) 0) r (hS0 r)⟩⟩)
    (by omega) hraw hext

theorem tvAP_head_step_ufq {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPHeadCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits) (addrPtr : ℕ) :
    let Δ1 := et2Mem c.p.a c.p.logQ + 178
    MiniStateOk lib
      (seqMini (seqMini (compileArgs 1 [slotE (K := 8) 0 3, slotE 0 7]) [⟨.call, L.ufqOff⟩])
        (opMini .swap))
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [addrPtr] c.vs Δ1 s ∧ c.AddrOk s.mem addrPtr)
      (fun s2 => ∃ xPtr, c.HFI [] (xPtr :: c.vs) (Δ1 + ufqMem c.p.m c.p.b + 34) s2 ∧
        TVAPXOk c.cfg s2.mem xPtr c.p c.uq.1 c.uq.2)
      (ufqTime c.p.m c.p.b + 17) := by
  dsimp only
  obtain ⟨_, _, hc2, hc3, _, _⟩ := tvAP_head_costs
  obtain ⟨haM, hba, _⟩ := tvAP_head_a_le hc.hf hc.hs hc.hv hc.hjj
  have ha := hc.hv.ha
  have hMW := c.cfg.hMW
  have hmW : c.p.m < c.cfg.W := by have := hc.hf.mW; omega
  have hcall : MiniStateOk lib
      (seqMini (compileArgs 1 [slotE (K := 8) 0 3, slotE 0 7]) [⟨.call, L.ufqOff⟩])
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [addrPtr] c.vs (et2Mem c.p.a c.p.logQ + 178) s ∧ c.AddrOk s.mem addrPtr)
      (fun s' => ∃ rv sIn, c.HFI [rv] c.vs
          (et2Mem c.p.a c.p.logQ + 178 + argsMemCost [slotE (K := 8) 0 3, slotE 0 7] +
            ufqMem c.p.m c.p.b + 2) s' ∧
        c.AddrOk sIn.mem addrPtr ∧ MemFrame c.cfg.M (fun _ => False) sIn s' ∧
        UnpackFieldQueryPost c.cfg sIn.mem ([c.p.m, c.p.b] ++ [addrPtr]) s'.mem [rv])
      (argsTimeCost [slotE (K := 8) 0 3, slotE 0 7] + (ufqTime c.p.m c.p.b + 2)) :=
    tvAP_head_call (lib := lib) (env := c.env) (s0 := c.s0) (stk := [addrPtr])
    (vs := c.vs) (cs := c.cs) (Δ := et2Mem c.p.a c.p.logQ + 178)
    (argEs := [slotE (K := 8) 0 3, slotE 0 7]) (preArgs := [c.p.m, c.p.b])
    (tailArgs := [addrPtr]) (maxE := ufqMem c.p.m c.p.b) (maxT := ufqTime c.p.m c.p.b)
    (Extra := fun s => c.AddrOk s.mem addrPtr)
    hS.ufq (fun _ _ _ => tvAP_ufqPre_frame) (fun _ _ _ _ _ => tvAP_ufqPost_frame)
    (fun _ _ _ _ ⟨_, _, _, _, _, hr, _⟩ => by rw [hr]; rfl) rfl
    (fun s hs _ => by
      have hPs := tvParamsMemOk_frameFalse (memFrame_trans hc.hfr0 hs.2.1 (fun _ _ h => h)) hc.hP
      exact tcArgsOk_cons (tvAPOk_slot (witBits := c.witBits) (hK := by decide)
          (show c.env 0 = c.P from rfl) hPs (i := 3) (by decide))
        (tcArgsOk_cons (tvAPOk_slot (witBits := c.witBits) (hK := by decide)
          (show c.env 0 = c.P from rfl) hPs (i := 7) (by decide)) tcArgsOk_nil))
    (fun _ _ hA => ⟨c.p.m, c.p.b, addrPtr, rfl, hmW,
      by dsimp only [TVAPHeadCtx.p] at ha ⊢; omega,
      by dsimp only [TVAPHeadCtx.p]; omega,
      by have := hA.2.1; dsimp only [TVAPHeadCtx.p] at ha this ⊢; omega, fun idx hi => by
      obtain ⟨hl, hM, hv⟩ := hA.2.2 ⟨idx, by omega⟩
      refine ⟨hl, hM, ?_⟩; rw [hv]; split_ifs <;> decide⟩)
    (fun _ _ => tvAP_head_addrOk_frame) le_rfl le_rfl (by
      have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm
      generalize et2Mem c.p.a c.p.logQ = A at hm ⊢
      generalize ufqMem c.p.m c.p.b = B at hm ⊢; omega)
  have hcall' : MiniStateOk lib
      (seqMini (compileArgs 1 [slotE (K := 8) 0 3, slotE 0 7]) [⟨.call, L.ufqOff⟩])
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [addrPtr] c.vs (et2Mem c.p.a c.p.logQ + 178) s ∧ c.AddrOk s.mem addrPtr)
      (fun s => ∃ xPtr, c.HFI [xPtr] c.vs
          (et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 30) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2)
      (ufqTime c.p.m c.p.b + 16) := by
    refine miniStateOk_mono (fun _ h => h) (fun s ⟨xPtr, sIn, hfi, hA, _, hp⟩ => ?_) (by omega)
      hcall
    rcases hp with ⟨_, _, _, _, ha2, hr2, _, hxL, hxW, hxC, hsem⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at ha2 hr2
    obtain ⟨rfl, rfl, rfl⟩ := ha2; subst hr2
    have hbits : ∀ idx, idx < (c.p.b + 1) * c.p.m →
        addrPtr + idx < sIn.mem.length ∧ addrPtr + idx ≠ c.cfg.M ∧
          sIn.mem.getD (addrPtr + idx) 0 < 2 := fun idx hi => by
      obtain ⟨hl, hM, hv⟩ := hA.2.2 ⟨idx, by omega⟩
      exact ⟨hl, hM, by rw [hv]; split_ifs <;> decide⟩
    have hS0 := hsem hbits
    dsimp only at hS0
    rw [tvAP_addr_eq ha sIn.mem addrPtr c.e c.arrPat (fun r => (hA.2.2 r).2.2)] at hS0
    refine ⟨xPtr, ?_, hxL, hxW, hxC, hS0.1, hS0.2⟩
    refine ⟨hfi.1, hfi.2.1, ?_⟩
    have := hfi.2.2; generalize et2Mem c.p.a c.p.logQ = A at this ⊢
    generalize ufqMem c.p.m c.p.b = B at this ⊢; omega
  have hsw : ∀ xPtr, MiniStateOk lib (opMini .swap) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [xPtr] c.vs (et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 30) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2)
      (fun s2 => ∃ xPtr', c.HFI [] (xPtr' :: c.vs)
          (et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 34) s2 ∧
        TVAPXOk c.cfg s2.mem xPtr' c.p c.uq.1 c.uq.2) 1 := by
    intro xPtr
    refine miniExecBlockOk_mono (fun _ hs => ⟨hs.1.1.1, by
        have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm; have := hs.1.2.2
        generalize et2Mem c.p.a c.p.logQ = A at hm this
        generalize ufqMem c.p.m c.p.b = B at hm this; omega⟩)
      (fun _ _ ⟨hfi, hX⟩ ⟨hok', hfr', hl'⟩ => ⟨xPtr,
        ⟨tvAP_frameOk_lift hfi.1 hok' hfr', memFrame_trans hfi.2.1 hfr' (fun _ _ h => h), by
          have := hfi.2.2; generalize et2Mem c.p.a c.p.logQ = A at this ⊢
          generalize ufqMem c.p.m c.p.b = B at this ⊢; omega⟩,
        tvAP_xOk_frame hfr' (fun _ _ h => h) hX⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_swap (a := c.fp) (b := xPtr) c.vs c.cs))
  intro _ hext
  exact miniStateOk_seq hcall' (miniStateOk_exists_elim hsw) hext

theorem tvAP_head_step_tsq {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPHeadCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits) (xPtr : ℕ) :
    let Δ2 := et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 34
    MiniStateOk lib
      (seqMini (opMini .pick 1)
        (seqMini (seqMini (compileArgs 1 [slotE (K := 8) 0 7, .var 7]) [⟨.call, L.tsqOff⟩])
          (opMini .swap)))
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] (xPtr :: c.vs) Δ2 s ∧ TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2)
      (fun s3 => ∃ qPtr, c.HFI [] (qPtr :: xPtr :: c.vs) (Δ2 + tsqMem c.p.b + 30) s3 ∧
        TVAPXOk c.cfg s3.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s3.mem qPtr c.p c.qs)
      (tsqTime c.p.b + 15) := by
  dsimp only
  obtain ⟨_, _, _, _, hc4, hc5⟩ := tvAP_head_costs
  have h2bW := (tvAP_head_a_le hc.hf hc.hs hc.hv hc.hjj).2.2
  have hqW : 2 ^ c.p.m < 2 ^ c.cfg.W := hc.hf.hq.2.2.2.2.2.2.2.2.2.2.2
  have hUqLt := tvAP_unpack_lt c.p.m c.p.b (tvAddr c.p c.arrPat c.e)
  have hTqLt := tvAP_tsq_lt hc.hf.mpos c.op hUqLt.1
  let Δ2 := et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 34
  have hpk : MiniStateOk lib (opMini .pick 1) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] (xPtr :: c.vs) Δ2 s ∧ TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2)
      (fun s => c.HFI [xPtr] (xPtr :: c.vs) (Δ2 + 2) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧
        MemFrame c.cfg.M (fun _ => False) c.orig s) 1 :=
    miniExecBlockOk_mono (fun _ hs => ⟨hs.1.1.1, by
        have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm; have := hs.1.2.2
        dsimp only [Δ2] at this; generalize et2Mem c.p.a c.p.logQ = A at hm this
        generalize ufqMem c.p.m c.p.b = B at hm this; omega⟩)
      (fun _ _ ⟨hfi, hX⟩ ⟨hok', hfr', hl'⟩ =>
        have hfr0 := memFrame_trans hfi.2.1 hfr' (fun _ _ h => h)
        ⟨⟨tvAP_frameOk_lift hfi.1 (by simpa using hok') hfr', hfr0, by have := hfi.2.2; omega⟩,
          tvAP_xOk_frame hfr' (fun _ _ h => h) hX,
          memFrame_trans hc.hfr0 hfr0 (fun _ _ h => h)⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_pick 1 (c.fp :: xPtr :: c.vs) c.cs))
  have hcall : MiniStateOk lib
      (seqMini (compileArgs 1 [slotE (K := 8) 0 7, .var 7]) [⟨.call, L.tsqOff⟩])
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [xPtr] (xPtr :: c.vs) (Δ2 + 2) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧
        MemFrame c.cfg.M (fun _ => False) c.orig s)
      (fun s' => ∃ rv sIn, c.HFI [rv] (xPtr :: c.vs)
          (Δ2 + 2 + argsMemCost [slotE (K := 8) 0 7, .var 7] + tsqMem c.p.b + 2) s' ∧
        (TVAPXOk c.cfg sIn.mem xPtr c.p c.uq.1 c.uq.2 ∧
          MemFrame c.cfg.M (fun _ => False) c.orig sIn) ∧
        MemFrame c.cfg.M (fun _ => False) sIn s' ∧
        T5StageQueriesPost c.cfg sIn.mem ([c.p.b, c.opPtr] ++ [xPtr]) s'.mem [rv])
      (argsTimeCost [slotE (K := 8) 0 7, .var 7] + (tsqTime c.p.b + 2)) :=
    tvAP_head_call (lib := lib) (env := c.env) (s0 := c.s0) (stk := [xPtr])
    (vs := xPtr :: c.vs) (cs := c.cs) (Δ := Δ2 + 2)
    (argEs := [slotE (K := 8) 0 7, .var 7]) (preArgs := [c.p.b, c.opPtr])
    (tailArgs := [xPtr]) (maxE := tsqMem c.p.b) (maxT := tsqTime c.p.b)
    (Extra := fun s => TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧
      MemFrame c.cfg.M (fun _ => False) c.orig s)
    hS.tsq (fun _ _ _ => tvAP_tsqPre_frame) (fun _ _ _ _ _ => tvAP_tsqPost_frame)
    (fun _ _ _ _ ⟨_, _, _, _, _, hr, _⟩ => by rw [hr]; rfl) rfl
    (fun _ _ ⟨_, hfr⟩ => by
      have hPs := tvParamsMemOk_frameFalse hfr hc.hP
      exact tcArgsOk_cons (tvAPOk_slot (witBits := c.witBits) (hK := by decide)
          (show c.env 0 = c.P from rfl) hPs (i := 7) (by decide))
        (tcArgsOk_cons (tcOk_var 7) tcArgsOk_nil))
    (fun _ _ ⟨hX, hfr⟩ => ⟨c.p.b, c.opPtr, xPtr, c.op, rfl, h2bW, by have := hX.2.1; omega,
      tvAP_opMemOk_frame hfr (fun _ _ h => h) hc.hOp,
      fun j hj => ⟨(hX.2.2.1 j (by omega)).1, (hX.2.2.1 j (by omega)).2, by
        rw [hX.2.2.2.1 j hj]; exact lt_trans (hUqLt.1 _) hqW⟩⟩)
    (fun _ _ hfr ⟨hX, hfr0⟩ => ⟨tvAP_xOk_frame hfr (fun _ _ h => h) hX,
      memFrame_trans hfr0 hfr (fun _ _ h => h)⟩)
    le_rfl le_rfl (by
      have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm; dsimp only [Δ2]
      generalize et2Mem c.p.a c.p.logQ = A at hm ⊢
      generalize ufqMem c.p.m c.p.b = B at hm ⊢
      generalize tsqMem c.p.b = C at hm ⊢; omega)
  have hcall' : MiniStateOk lib
      (seqMini (compileArgs 1 [slotE (K := 8) 0 7, .var 7]) [⟨.call, L.tsqOff⟩])
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [xPtr] (xPtr :: c.vs) (Δ2 + 2) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧
        MemFrame c.cfg.M (fun _ => False) c.orig s)
      (fun s => ∃ qPtr, c.HFI [qPtr] (xPtr :: c.vs) (Δ2 + tsqMem c.p.b + 26) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s.mem qPtr c.p c.qs)
      (tsqTime c.p.b + 13) := by
    refine miniStateOk_mono (fun _ h => h)
      (fun _ ⟨qPtr, sIn, hfi, ⟨hX, hfrIn⟩, hfr12, hp⟩ => ?_) (by omega) hcall
    rcases hp with ⟨_, _, _, _, ha3, hr3, _, hqL, hqW', hqC, hsem⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at ha3 hr3
    obtain ⟨rfl, rfl, rfl⟩ := ha3; subst hr3
    have hxInW : ∀ j, j < c.p.b → xPtr + j < sIn.mem.length ∧ xPtr + j ≠ c.cfg.M ∧
        sIn.mem.getD (xPtr + j) 0 < 2 ^ c.cfg.W := fun j hj =>
      ⟨(hX.2.2.1 j (by omega)).1, (hX.2.2.1 j (by omega)).2, by
        rw [hX.2.2.2.1 j hj]; exact lt_trans (hUqLt.1 _) hqW⟩
    have hS0 := hsem c.op (tvAP_opMemOk_frame hfrIn (fun _ _ h => h) hc.hOp) hxInW
    dsimp only at hS0
    have hxf : (fun idx : Fin c.p.b => sIn.mem.getD (xPtr + idx.val) 0) = c.uq.1 := by
      funext idx; exact hX.2.2.2.1 idx.val idx.isLt
    rw [hxf] at hS0
    refine ⟨qPtr, ⟨hfi.1, hfi.2.1, ?_⟩, tvAP_xOk_frame hfr12 (fun _ _ h => h) hX,
      hqL, hqW', hqC, hS0.1, hS0.2.1,
      ⟨by omega, fun i hi => by
        have hc' := hqC (2 + i) (by omega); rw [← Nat.add_assoc] at hc'
        exact ⟨hc'.1, hc'.2,
          by rw [(hS0.2.2.1 i hi).1]; dsimp only [tvAPExt, TVAPHeadCtx.qs]; rw [dif_pos hi],
          by dsimp only [tvAPExt, TVAPHeadCtx.qs]; rw [dif_pos hi]; exact hTqLt.1 _⟩⟩,
      ⟨by omega, fun i hi => by
        have hc' := hqC (2 + c.p.b + i) (by omega)
        rw [show qPtr + (2 + c.p.b + i) = qPtr + 2 + c.p.b + i by omega] at hc'
        exact ⟨hc'.1, hc'.2,
          by rw [(hS0.2.2.2 i hi).1]; dsimp only [tvAPExt, TVAPHeadCtx.qs]; rw [dif_pos hi],
          by dsimp only [tvAPExt, TVAPHeadCtx.qs]; rw [dif_pos hi]; exact hTqLt.2 _⟩⟩⟩
    have := hfi.2.2; generalize tsqMem c.p.b = C at this ⊢; omega
  have hsw : ∀ qPtr, MiniStateOk lib (opMini .swap) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [qPtr] (xPtr :: c.vs) (Δ2 + tsqMem c.p.b + 26) s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s.mem qPtr c.p c.qs)
      (fun s3 => ∃ qPtr', c.HFI [] (qPtr' :: xPtr :: c.vs) (Δ2 + tsqMem c.p.b + 30) s3 ∧
        TVAPXOk c.cfg s3.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s3.mem qPtr' c.p c.qs) 1 := by
    intro qPtr
    refine miniExecBlockOk_mono (fun _ hs => ⟨hs.1.1.1, by
        have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm; have := hs.1.2.2
        dsimp only [Δ2] at this; generalize et2Mem c.p.a c.p.logQ = A at hm this
        generalize ufqMem c.p.m c.p.b = B at hm this
        generalize tsqMem c.p.b = C at hm this; omega⟩)
      (fun _ _ ⟨hfi, hX, hQ⟩ ⟨hok', hfr', hl'⟩ => ⟨qPtr,
        ⟨tvAP_frameOk_lift hfi.1 hok' hfr', memFrame_trans hfi.2.1 hfr' (fun _ _ h => h), by
          have := hfi.2.2; generalize tsqMem c.p.b = C at this ⊢; omega⟩,
        tvAP_xOk_frame hfr' (fun _ _ h => h) hX, tvAP_qOk_frame hfr' (fun _ _ h => h) hQ⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_swap (a := c.fp) (b := qPtr) (xPtr :: c.vs) c.cs))
  intro _ hext
  exact miniStateOk_post
    (miniStateOk_seq hpk (miniStateOk_seq hcall' (miniStateOk_exists_elim hsw)))
    (fun _ h => h) (by omega) hext

theorem tvAP_head_pushVar_k {lib : List MiniInstr} (c : TVAPHeadCtx) {vs : List ℕ} {Δ : ℕ}
    {Extra : MiniState → Prop} (i : Fin 8)
    (hEx : ∀ s1 s2, MemFrame c.cfg.M (fun _ => False) s1 s2 → Extra s1 → Extra s2)
    (hmax : c.s0.mem.length + Δ + 20 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tvAPPushUnder (.var i)) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] vs Δ s ∧ Extra s)
      (fun s => c.HFI [] (c.env i :: vs) (Δ + 12) s ∧ Extra s) 5 := by
  have h1 : MiniStateOk lib ((MiniExpr.var i : MiniExpr 8).compile 0) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] vs Δ s ∧ Extra s)
      (fun s => c.HFI [c.env i] vs (Δ + 8) s ∧ Extra s) 4 :=
    miniExecBlockOk_mono
      (fun _ ⟨hs, _⟩ => ⟨hs.1, trivial, by have := hs.2.2; change _ + 8 + 12 ≤ _; omega⟩)
      (fun s1 s2 ⟨hs, he⟩ ⟨hf1, hfr1, hl1⟩ =>
        ⟨⟨hf1, memFrame_trans hs.2.1 hfr1 (fun _ _ h => h), by
          have := hs.2.2; change _ ≤ _ + 8 at hl1; omega⟩, hEx s1 s2 hfr1 he⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr c.env (.var i) [] vs c.cs)
  have h2 : MiniStateOk lib (opMini .swap) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [c.env i] vs (Δ + 8) s ∧ Extra s)
      (fun s => c.HFI [] (c.env i :: vs) (Δ + 12) s ∧ Extra s) 1 :=
    miniExecBlockOk_mono
      (fun _ ⟨hs, _⟩ => ⟨hs.1.1, by have := hs.2.2; omega⟩)
      (fun s1 s2 ⟨hs, he⟩ ⟨hok', hfr', hl'⟩ =>
        ⟨⟨tvAP_frameOk_lift hs.1 hok' hfr', memFrame_trans hs.2.1 hfr' (fun _ _ h => h), by
          have := hs.2.2; omega⟩, hEx s1 s2 hfr' he⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_swap (a := c.fp) (b := c.env i) vs c.cs))
  intro _ hext
  exact miniStateOk_seq h1 h2 hext

theorem tvAP_head_finish {lib : List MiniInstr} (c : TVAPHeadCtx) (hc : c.Ok)
    (xPtr qPtr : ℕ) :
    let Δ3 := et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 34 + tsqMem c.p.b + 30
    MiniStateOk lib
      (seqMini (tvAPPushUnder (.var (K := 8) 7))
      (seqMini (tvAPPushUnder (.var (K := 8) 6))
      (seqMini (tvAPPushUnder (.var (K := 8) 2))
      (seqMini (tvAPPushUnder (.var (K := 8) 1))
      (seqMini ((MiniExpr.var (K := 8) 0).compile 0) freeFrameProg)))))
      c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] (qPtr :: xPtr :: c.vs) Δ3 s ∧
        TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s.mem qPtr c.p c.qs)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun _ => False) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvAPHeadBodyMem c.cfg.M ∧
        TVAPMidOk c.cfg c.dataBits c.orig.mem
          [c.P, c.jj, c.tblsPtr, c.e, c.cmnPtr, c.pat, c.cur, c.opPtr] s'.mem res) 26 := by
  dsimp only
  let Δ3 := et2Mem c.p.a c.p.logQ + 178 + ufqMem c.p.m c.p.b + 34 + tsqMem c.p.b + 30
  let Ex : MiniState → Prop := fun s =>
    TVAPXOk c.cfg s.mem xPtr c.p c.uq.1 c.uq.2 ∧ TVAPQOk c.cfg s.mem qPtr c.p c.qs
  have hEx : ∀ s1 s2, MemFrame c.cfg.M (fun _ => False) s1 s2 → Ex s1 → Ex s2 :=
    fun _ _ hfr ⟨hX, hQ⟩ =>
      ⟨tvAP_xOk_frame hfr (fun _ _ h => h) hX, tvAP_qOk_frame hfr (fun _ _ h => h) hQ⟩
  have hbud : c.s0.mem.length + Δ3 + 80 ≤ c.cfg.maxMem ∧
      Δ3 + 60 ≤ tvAPHeadBodyMem c.cfg.M := by
    have hm := hc.hmax; dsimp only [tvAPHeadBodyMem] at hm ⊢; dsimp only [Δ3]
    generalize et2Mem c.p.a c.p.logQ = A at hm ⊢
    generalize ufqMem c.p.m c.p.b = B at hm ⊢
    generalize tsqMem c.p.b = C at hm ⊢; omega
  let vs4 := c.jj :: c.tblsPtr :: c.cur :: c.opPtr :: qPtr :: xPtr :: c.vs
  have r0a : MiniStateOk lib ((MiniExpr.var 0 : MiniExpr 8).compile 0) c.cfg c.dataBits c.witBits
      (fun s => c.HFI [] vs4 (Δ3 + 48) s ∧ Ex s)
      (fun s => c.HFI [c.P] vs4 (Δ3 + 56) s ∧ Ex s) 4 :=
    miniExecBlockOk_mono
      (fun _ ⟨hs, _⟩ => ⟨hs.1, trivial, by have := hs.2.2; change _ + 8 + 12 ≤ _; omega⟩)
      (fun s1 s2 ⟨hs, he⟩ ⟨hf1, hfr1, hl1⟩ =>
        ⟨⟨hf1, memFrame_trans hs.2.1 hfr1 (fun _ _ h => h), by
          have := hs.2.2; change _ ≤ _ + 8 at hl1; omega⟩, hEx s1 s2 hfr1 he⟩)
      (fun _ _ => le_rfl)
      (miniFrameOk_expr c.env (.var 0) [] vs4 c.cs)
  have r0b : MiniStateOk lib freeFrameProg c.cfg c.dataBits c.witBits
      (fun s => c.HFI [c.P] vs4 (Δ3 + 56) s ∧ Ex s)
      (fun s' => ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
        MemFrame c.cfg.M (fun _ => False) c.s0 s' ∧
        s'.mem.length ≤ c.s0.mem.length + tvAPHeadBodyMem c.cfg.M ∧
        TVAPMidOk c.cfg c.dataBits c.orig.mem
          [c.P, c.jj, c.tblsPtr, c.e, c.cmnPtr, c.pat, c.cur, c.opPtr] s'.mem res) 2 :=
    miniExecBlockOk_mono
      (fun _ ⟨hs, _⟩ => ⟨hs.1, by have := hs.2.2; omega⟩)
      (fun _ _ ⟨hs, ⟨hX, hQ⟩⟩ ⟨hok', hfr', hl'⟩ => by
        have hfr02 := memFrame_trans hs.2.1 hfr' (fun _ _ h => h)
        have hfrO := memFrame_trans hc.hfr0 hfr02 (fun _ _ h => h)
        obtain ⟨st0, hst0, hsh0⟩ := hc.hStEx
        refine ⟨[c.P, c.jj, c.tblsPtr, c.cur, c.opPtr, qPtr, xPtr], hok', hfr02,
          by have := hs.2.2; omega,
          c.P, c.jj, c.tblsPtr, c.e, c.cmnPtr, c.pat, c.cur, c.opPtr, qPtr, xPtr, rfl, rfl,
          tvParamsMemOk_frameFalse hfrO hc.hP, hc.hv, hc.hjj, hc.hpv,
          fun st hst => storedTblsMemOk_frameFalse hfrO hst,
          ⟨st0, storedTblsMemOk_frameFalse hfrO hst0, hsh0⟩,
          tvAP_opMemOk_frame hfrO (fun _ _ h => h) hc.hOp, hc.hCur,
          tvAP_xOk_frame hfr' (fun _ _ h => h) hX, tvAP_qOk_frame hfr' (fun _ _ h => h) hQ⟩)
      (fun _ _ => le_rfl)
      (miniExecBlockOk_of_blockOk (miniBlockOk_freeFrame c.env c.P vs4 c.cs hc.hBound))
  intro _ hext
  exact miniStateOk_seq (tvAP_head_pushVar_k c 7 hEx (by omega))
    (miniStateOk_seq (tvAP_head_pushVar_k c 6 hEx (by omega))
    (miniStateOk_seq (tvAP_head_pushVar_k c 2 hEx (by omega))
    (miniStateOk_seq (tvAP_head_pushVar_k c 1 hEx (by omega))
    (miniStateOk_seq r0a r0b)))) hext

theorem tvAP_head_execOk {lib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hS : TVAuditSpecs lib L cfg dataBits witBits)
    (hW : TVAuditWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvAPHeadCode L) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVPatPre cfg dataBits s.mem args ∧ s.mem.length + tvAPHeadMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvAPHeadMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ TVAPMidOk cfg dataBits s.mem args s'.mem res)
        (fun _ => tvAPHeadTime cfg.M) := by
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 8) (K := 8)
    (fun _ => tvAPHeadBodyMem cfg.M) (fun _ => tvAPHeadBodyTime cfg.M)
    (body := tvAPHeadBody L) (PreMem := TVPatPre cfg dataBits)
    (PostMem := TVAPMidOk cfg dataBits) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, hargs, _⟩ => by rw [hargs]; rfl) ?_
  intro Mut args vs cs fp orig s0 _ _ hfp _ hBound hfr0 hpre
  rcases hpre with ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr, rfl, hP, hv, hjj, he, hpv,
    hStEx, hCmn, hPat, hOp, hCur⟩
  intro code hext off ms b rem hcl hrel hlenC hpc ⟨hf, hmm⟩ hcont
  let c : TVAPHeadCtx := ⟨cfg, dataBits, witBits, Mut, vs, cs, fp, orig, ms, P, jj, tblsPtr, e,
    cmnPtr, pat, cur, opPtr⟩
  have hfrOM : MemFrame cfg.M (fun _ => False) orig ms :=
    memFrame_of_alloc_frame hfr0 hfp.symm hf.2.1 (memFrame_refl _ _ ms)
  have hc : c.Ok := ⟨hBound, hfrOM, hP, hv, hjj, he, hpv, hStEx, hCmn, hPat, hOp, hCur,
    tvFacts_of_hyp ⟨hW.2, hv⟩, tvShape_tvParams cfg.M, hmm⟩
  let QHead : MiniState → Prop := fun s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) cs ∧
      MemFrame cfg.M (fun _ => False) ms s' ∧
      s'.mem.length ≤ ms.mem.length + tvAPHeadBodyMem cfg.M ∧
      TVAPMidOk cfg dataBits orig.mem [P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr] s'.mem res
  have hms : c.HFI [] vs 0 ms := ⟨hf.1, memFrame_refl _ _ ms, Nat.le_add_right _ _⟩
  have hstep : MiniStateOk lib (tvAPHeadBody L) cfg dataBits witBits (c.HFI [] vs 0) QHead
      (tvAPHeadBodyTime cfg.M) := fun {_} he' =>
    miniStateOk_post
      (miniStateOk_seq (tvAP_head_step_et2 c hc hS)
        (miniStateOk_exists_elim fun ap =>
          miniStateOk_seq (tvAP_head_step_ufq c hc hS ap)
            (miniStateOk_exists_elim fun xP =>
              miniStateOk_seq (tvAP_head_step_tsq c hc hS xP)
                (miniStateOk_exists_elim fun qP => tvAP_head_finish c hc xP qP))))
      (fun _ h => h)
      (by
        rw [tvAP_headBodyTime_eq]; dsimp only [TVAPHeadCtx.p, c]
        generalize et2Time (tvParams cfg.M).a (tvParams cfg.M).logQ = A
        generalize ufqTime (tvParams cfg.M).m (tvParams cfg.M).b = B
        generalize tsqTime (tvParams cfg.M).b = C
        omega) he'
  exact hstep hext hcl hrel hlenC hpc hms fun s' hpc' ⟨res, hok, hfrM, hml, hmid⟩ =>
    hcont s' hpc' ⟨res, hok, memFrame_false_to_frameMut hf.2.1 hfrM,
      by have := hf.2.2; generalize tvAPHeadBodyMem cfg.M = T at hml ⊢; omega, hmid⟩

end HeadProof

/-! ## Tail-stage verification -/

section TailProof

attribute [local irreducible] t5Schedule natRoot200 Nat.clog findIrredF2 readBigEndian
  readFieldElem unpackFieldQuery t5StageQueries evalT5StageRule evalT2SampleAddr evalDeg30Addr
  findCommonRows checkT3MajorityCert gfMul tvReadStageParam tvArrPat tvAddr tvCmn tvOp tvCert
  tvPatRes tvAPQStep tvPatStep tvPatStepG tvWitList
  etsrMem etsrTime tvCertMem tvCertTime tvAPQMem tvAPQTime
  tvAPHeadBodyMem tvAPHeadBodyTime tvAPTailBodyMem tvAPTailBodyTime

theorem tvAP_tail_costs (rSlot : Fin 11) (qOffE : MiniExpr 11) :
    argsMemCost [slotE (K := 11) 0 3, .var 3] = 22 ∧
    argsTimeCost [slotE (K := 11) 0 3, .var 3] = 11 ∧
    argsMemCost (tvAPCertArgs rSlot qOffE) = 100 + qOffE.memCost ∧
    argsTimeCost (tvAPCertArgs rSlot qOffE) = 50 + qOffE.timeCost ∧
    tvAPNextCurE.memCost = 156 ∧ tvAPNextCurE.timeCost = 78 ∧
    argsMemCost tvAPEtsrArgs = 74 ∧ argsTimeCost tvAPEtsrArgs = 37 ∧
    argsMemCost tvAPGfMulArgs = 62 ∧ argsTimeCost tvAPGfMulArgs = 31 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  · simp only [tvAPCertArgs, argsMemCost, MiniExpr.memCost, slotE]; omega
  · simp only [tvAPCertArgs, argsTimeCost, MiniExpr.timeCost, slotE]; omega

/-- Fixed context of `tvAPTailBody`. -/
structure TVAPTailCtx where
  cfg : MiniCfg
  dataBits : ℕ → Bool
  witBits : ℕ → Bool
  Mut : ℕ → Prop
  vs : List ℕ
  cs : List ℕ
  fp : ℕ
  orig : MiniState
  s0 : MiniState
  P : ℕ
  jj : ℕ
  tblsPtr : ℕ
  e : ℕ
  cmnPtr : ℕ
  pat : ℕ
  cur0 : ℕ
  opPtr : ℕ
  qPtr : ℕ
  xPtr : ℕ

abbrev TVAPTailCtx.p (c : TVAPTailCtx) : TVParams := tvParams c.cfg.M
abbrev TVAPTailCtx.x (c : TVAPTailCtx) : Fin c.cfg.M → Bool := tvDataX c.cfg c.dataBits
abbrev TVAPTailCtx.w (c : TVAPTailCtx) : List Bool := tvWitList c.cfg c.witBits
abbrev TVAPTailCtx.cmn (c : TVAPTailCtx) : List (Fin c.p.a) := tvCmn c.cfg.M c.x c.p c.jj c.e
abbrev TVAPTailCtx.op (c : TVAPTailCtx) : T5StageOp := tvOp c.p c.jj

def TVAPTailCtx.uq (c : TVAPTailCtx) : (Fin c.p.b → ℕ) × ℕ :=
  unpackFieldQuery c.p.m c.p.b
    (tvAddr c.p (tvArrPat c.p (tvReadStageParam c.cfg.M c.x c.p c.jj).arrExt c.cmn c.e c.pat) c.e)

def TVAPTailCtx.qs (c : TVAPTailCtx) : (ℕ × (Fin c.p.b → ℕ)) × (ℕ × (Fin c.p.b → ℕ)) :=
  t5StageQueries c.p.b c.op c.uq.1

def TVAPTailCtx.env (c : TVAPTailCtx) (cur ok r1 r2 tmp : ℕ) : Fin 11 → ℕ
  | ⟨0, _⟩ => c.P
  | ⟨1, _⟩ => c.jj
  | ⟨2, _⟩ => c.tblsPtr
  | ⟨3, _⟩ => cur
  | ⟨4, _⟩ => c.opPtr
  | ⟨5, _⟩ => c.qPtr
  | ⟨6, _⟩ => c.xPtr
  | ⟨7, _⟩ => ok
  | ⟨8, _⟩ => r1
  | ⟨9, _⟩ => r2
  | ⟨10, _⟩ => tmp
  | _ => 0

theorem tvAPTailEnv_init (c : TVAPTailCtx) :
    (fun j : Fin 11 => ([c.P, c.jj, c.tblsPtr, c.cur0, c.opPtr, c.qPtr, c.xPtr] : List ℕ).getD
      j.1 0) = c.env c.cur0 0 0 0 0 := by
  funext j; fin_cases j <;> rfl

theorem tvAPTailEnv_upd3 (c : TVAPTailCtx) (cur ok r1 r2 tmp v : ℕ) :
    Function.update (c.env cur ok r1 r2 tmp) 3 v = c.env v ok r1 r2 tmp := by
  funext j; fin_cases j <;> rfl

theorem tvAPTailEnv_upd7 (c : TVAPTailCtx) (cur ok r1 r2 tmp v : ℕ) :
    Function.update (c.env cur ok r1 r2 tmp) 7 v = c.env cur v r1 r2 tmp := by
  funext j; fin_cases j <;> rfl

theorem tvAPTailEnv_upd10 (c : TVAPTailCtx) (cur ok r1 r2 tmp v : ℕ) :
    Function.update (c.env cur ok r1 r2 tmp) 10 v = c.env cur ok r1 r2 v := by
  funext j; fin_cases j <;> rfl

def TVAPTailCtx.setR (rSlot : Fin 11) (r1 r2 v : ℕ) : ℕ × ℕ :=
  if rSlot = 8 then (v, r2) else (r1, v)

theorem tvAPTailEnv_updR (c : TVAPTailCtx) {rSlot : Fin 11} (hr : rSlot = 8 ∨ rSlot = 9)
    (cur ok r1 r2 tmp v : ℕ) :
    Function.update (c.env cur ok r1 r2 tmp) rSlot v =
      c.env cur ok (TVAPTailCtx.setR rSlot r1 r2 v).1 (TVAPTailCtx.setR rSlot r1 r2 v).2 tmp := by
  rcases hr with rfl | rfl <;> (funext j; fin_cases j <;> rfl)

def TVAPTailCtx.FI (c : TVAPTailCtx) (env : Fin 11 → ℕ) (Δ : ℕ) (s : MiniState) : Prop :=
  FrameInv c.cfg c.Mut c.dataBits c.witBits c.fp 11 c.s0 env c.vs c.cs Δ s

def TVAPTailCtx.ValidStored (c : TVAPTailCtx) (stored : Array (Array (Array Bool))) : Prop :=
  StoredTblsMemOk c.cfg c.orig.mem c.tblsPtr c.jj c.p.tblEntries stored ∧
  TVStoredShape c.cfg c.dataBits c.jj stored

def TVAPTailCtx.Final (c : TVAPTailCtx) (s' : MiniState) : Prop :=
  ∃ res, MiniMachineOk c.cfg c.Mut c.dataBits c.witBits s' (res ++ c.vs) c.cs ∧
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.s0 s' ∧
    s'.mem.length ≤ c.s0.mem.length + tvAPTailBodyMem c.cfg.M ∧
    ∀ stored, c.ValidStored stored →
      let r := tvPatRes c.cfg.M c.x c.w c.p c.jj stored c.e c.cmn c.cur0 c.pat
      res = [if r.1 then 1 else 0, r.2.1, if r.2.2 then 1 else 0] ∧ r.2.1 ≤ c.cur0 + tvPatCost c.p

structure TVAPTailCtx.Ok (c : TVAPTailCtx) : Prop where
  hfp : c.orig.mem.length + 2 = c.fp
  hBound : ∀ a, c.Mut a → c.cfg.minAddr ≤ a ∧ a < c.fp
  hfr0 : MemFrame c.cfg.M (fun _ => False) c.orig c.s0
  hW128 : (c.cfg.M + 2) ^ 128 < 2 ^ c.cfg.W
  hP : TVParamsMemOk c.cfg c.orig.mem c.P c.p
  hv : tvValid c.cfg.M c.p
  hjj : c.jj < c.p.J
  hpv : tvParamsValid c.cfg.M c.x c.p = true
  hStEx : ∃ stored, c.ValidStored stored
  hOp : T5OpMemOk c.cfg c.orig.mem c.opPtr c.op
  hCur : c.cur0 + tvPatCost c.p < 2 ^ c.cfg.W
  hXOk : TVAPXOk c.cfg c.orig.mem c.xPtr c.p c.uq.1 c.uq.2
  hQOk : TVAPQOk c.cfg c.orig.mem c.qPtr c.p c.qs
  hf : TvFacts c.cfg.M c.cfg.W c.p
  hmax : c.s0.mem.length + tvAPTailBodyMem c.cfg.M ≤ c.cfg.maxMem

theorem TVAPTailCtx.Ok.frameOrig {c : TVAPTailCtx} (hc : c.Ok) {env : Fin 11 → ℕ} {Δ : ℕ}
    {s : MiniState} (h : c.FI env Δ s) :
    MemFrame c.cfg.M (fun a => c.fp ≤ a ∧ a < c.fp + 11) c.orig s :=
  ⟨le_trans hc.hfr0.1 h.2.1.1, fun a ha hna hne => by
    rw [h.2.1.2 a (lt_of_lt_of_le ha hc.hfr0.1) hna hne, hc.hfr0.2 a ha id hne]⟩

theorem TVAPTailCtx.Ok.disj {c : TVAPTailCtx} (hc : c.Ok) :
    ∀ a, a < c.orig.mem.length → ¬ (c.fp ≤ a ∧ a < c.fp + 11) := fun _ ha h => by
  have := hc.hfp; omega

theorem TVAPTailCtx.Ok.cW {c : TVAPTailCtx} (_hc : c.Ok) {k : ℕ} (hk : k < 32) :
    k < 2 ^ c.cfg.W :=
  lt_of_lt_of_le hk (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) c.cfg.hW5
    omega)

theorem TVAPTailCtx.Ok.slot {c : TVAPTailCtx} (hc : c.Ok) {cur ok r1 r2 tmp Δ i : ℕ}
    {s : MiniState} (h : c.FI (c.env cur ok r1 r2 tmp) Δ s) (hi : i < tvSlots) :
    TcOk c.cfg c.witBits s.mem (c.env cur ok r1 r2 tmp) (slotE 0 i) (c.p.slot i) :=
  tvAPOk_slot (hK := by decide) rfl (tvParamsMemOk_frame (hc.frameOrig h) hc.disj hc.hP) hi

theorem TVAPTailCtx.Ok.tag {c : TVAPTailCtx} (hc : c.Ok) {cur ok r1 r2 tmp Δ : ℕ}
    {s : MiniState} (h : c.FI (c.env cur ok r1 r2 tmp) Δ s) :
    TcOk c.cfg c.witBits s.mem (c.env cur ok r1 r2 tmp) tvAPTagE (s.mem.getD c.opPtr 0) ∧
      T5OpMemOk c.cfg s.mem c.opPtr c.op := by
  have hop := tvAP_opMemOk_frame (hc.frameOrig h) hc.disj hc.hOp
  have hM0 := (hop.2.2.1 0 (by decide)).1; rw [Nat.add_zero] at hM0
  exact ⟨tcOk_load (tcOk_var 4) (by have := hop.1; omega) hM0, hop⟩

theorem TVAPTailCtx.Ok.stride {c : TVAPTailCtx} (hc : c.Ok) {cur ok r1 r2 tmp Δ : ℕ}
    {s : MiniState} (h : c.FI (c.env cur ok r1 r2 tmp) Δ s) :
    TcOk c.cfg c.witBits s.mem (c.env cur ok r1 r2 tmp) tvAPStrideE (tvCertStride c.p) := by
  obtain ⟨_, hqq, hqqD, _, _, _, h2b, _, htr, hTtr, _, hq⟩ := hc.hf.hq
  have hD := hc.hf.hD.2.1
  have hww := hc.hf.wwin
  have hc100 := hc.hf.capsW.2.1
  have h1W := hc.cW (k := 1) (by decide)
  have h2W := hc.cW (k := 2) (by decide)
  have sm := hc.slot h (i := 3) (by decide)
  have sb := hc.slot h (i := 7) (by decide)
  have sD := hc.slot h (i := 10) (by decide)
  have sT := hc.slot h (i := 20) (by decide)
  change TcOk _ _ _ _ _ c.p.m at sm
  change TcOk _ _ _ _ _ c.p.b at sb
  change TcOk _ _ _ _ _ c.p.D at sD
  change TcOk _ _ _ _ _ c.p.T at sT
  have qE := tcOk_shl1 sm hq
  have coeffE := tcOk_mul (tcOk_add (tcOk_mul (tcOk_const h2W) sb h2b)
    (tcOk_const h1W) (by omega)) sm (by omega)
  have trialE := tcOk_add coeffE
    (tcOk_mul (tcOk_mul qE qE hqq) (tcOk_add (tcOk_const h1W) sD (by omega)) hqqD) htr
  exact tcOk_add sT (tcOk_mul sT trialE hTtr) (by omega)

theorem TVAPTailCtx.Ok.d50 {c : TVAPTailCtx} (_hc : c.Ok) :
    c.p.D ^ 50 = (c.cfg.M + 2) ^ 100 := by
  have hD : c.p.D = (c.cfg.M + 2) ^ 2 := rfl
  rw [hD, ← pow_mul]

/-- Unified verification of the inner `jq < jj` certificate branch. -/
theorem tvAP_query_doCert {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPTailCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits)
    {rSlot : Fin 11} (hrSlot : rSlot = 8 ∨ rSlot = 9)
    {qOffE : MiniExpr 11} {jq qPtPtr cur ok r1 r2 Δ0 : ℕ} {qPt : Fin c.p.b → ℕ}
    (hjq : jq < c.jj) (hcur : cur + c.p.m + tvCertStride c.p + (c.cfg.M + 2) ^ 100 < 2 ^ c.cfg.W)
    (hQOff : ∀ rVal s,
      c.FI (c.env cur ok (TVAPTailCtx.setR rSlot r1 r2 rVal).1
        (TVAPTailCtx.setR rSlot r1 r2 rVal).2 jq) (Δ0 + 22 + tvAPReadFEMem c.p.m + 12) s →
      TcOk c.cfg c.witBits s.mem
        (c.env cur ok (TVAPTailCtx.setR rSlot r1 r2 rVal).1
          (TVAPTailCtx.setR rSlot r1 r2 rVal).2 jq) qOffE qPtPtr)
    (hQOffM : qOffE.memCost ≤ 30) (hQOffT : qOffE.timeCost ≤ 15)
    (hQPt : XPtMemOk c.cfg c.orig.mem qPtPtr c.p (tvAPExt qPt))
    (hΔ : c.s0.mem.length + Δ0 + tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 500 ≤ c.cfg.maxMem) :
    let qRep := readFieldElem c.p.m (tvWf c.w) cur
    let rs := TVAPTailCtx.setR rSlot r1 r2 qRep
    MiniStateOk lib
      (seqMini (tvAPCallSet coreOffs.offReadFEWit [slotE 0 3, .var 3] rSlot)
        (seqMini (tvAPCallSet L.certOff (tvAPCertArgs rSlot qOffE) 7)
          (tvAPSetVar 3 tvAPNextCurE)))
      c.cfg c.dataBits c.witBits
      (c.FI (c.env cur ok r1 r2 jq) Δ0)
      (fun s' => ∃ okB : Bool,
        c.FI (c.env (cur + c.p.m + tvCertStride c.p) (if okB then 1 else 0) rs.1 rs.2 jq)
          (Δ0 + tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 360) s' ∧
        ∀ stored, c.ValidStored stored →
          okB = tvCertSpec c.cfg c.dataBits c.witBits jq (cur + c.p.m) qRep
            (stored.getD jq #[]) (tvAPExt qPt))
      (tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 200) := by
  dsimp only
  obtain ⟨hrm, hrt, hcm, hct, hnm, hnt, _, _, _, _⟩ := tvAP_tail_costs rSlot qOffE
  have hqW : 2 ^ c.p.m < 2 ^ c.cfg.W := hc.hf.hq.2.2.2.2.2.2.2.2.2.2.2
  let qRep := readFieldElem c.p.m (tvWf c.w) cur
  let rs := TVAPTailCtx.setR rSlot r1 r2 qRep
  have hqRepLt : qRep < 2 ^ c.p.m := readFieldElem_lt_two_pow _ _ _
  let Δ1 := Δ0 + 22 + tvAPReadFEMem c.p.m + 12
  let Δ2 := Δ1 + (100 + qOffE.memCost) + tvCertMem c.cfg.M + 12
  have h1 : MiniStateOk lib (tvAPCallSet coreOffs.offReadFEWit [slotE 0 3, .var 3] rSlot)
      c.cfg c.dataBits c.witBits (c.FI (c.env cur ok r1 r2 jq) Δ0)
      (c.FI (c.env cur ok rs.1 rs.2 jq) Δ1) (11 + tvAPReadFETime c.p.m + 7) :=
    fun {_} hext => miniStateOk_post (miniStateOk_callSet (P := c.FI (c.env cur ok r1 r2 jq) Δ0)
      (Q := c.FI (c.env cur ok rs.1 rs.2 jq) Δ1)
      (i := rSlot) (argEs := [slotE (K := 11) 0 3, .var 3])
      (envOf := readEnv c.fp 11) (Δ := Δ0) (s0 := c.s0)
      (maxExtra := tvAPReadFEMem c.p.m) (maxTime := tvAPReadFETime c.p.m)
      hS.core.specReadFEWit (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, hr⟩ => by rw [hr]; rfl)
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1]
        have hsm : TcOk c.cfg c.witBits s.mem (c.env cur ok r1 r2 jq) (slotE 0 3) c.p.m :=
          hc.slot hs (i := 3) (by decide)
        have hA := tcArgsOk_cons hsm (tcArgsOk_cons (tcOk_var 3) tcArgsOk_nil)
        dsimp only; rw [hA.2]
        refine ⟨hs, hA.1, ⟨c.p.m, cur, rfl, hqW, by omega⟩, le_rfl, le_rfl, ?_⟩
        have hle := hs.2.2
        change s.mem.length + argsMemCost [slotE 0 3, .var 3] + tvAPReadFEMem c.p.m + 20 ≤ _
        rw [hrm]; generalize tvAPReadFEMem c.p.m = R at hΔ ⊢; omega)
      (fun s _ rv hs hf' _ hp => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf' hp
        rcases hp with ⟨_, _, ha, hr⟩
        simp only [evalArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha hr
        obtain ⟨h1', h2'⟩ := ha
        rw [(hc.slot hs (i := 3) (by decide)).2] at h1'
        subst h1'; subst h2'; subst hr
        rw [tvAPTailEnv_updR c hrSlot, ← tvWf_tvWitList] at hf'
        exact frameInv_mono_delta hf' (by dsimp only [Δ1]; rw [hrm])))
      (fun _ h => h) (by rw [hrt]) hext
  have hhyps : ∀ s, c.FI (c.env cur ok rs.1 rs.2 jq) Δ1 s →
      ∀ stored, c.ValidStored stored →
        TvCertHyps c.cfg c.dataBits s.mem c.P jq
          (s.mem.getD (c.tblsPtr + 2 * jq) 0) (s.mem.getD (c.tblsPtr + 2 * jq + 1) 0)
          qPtPtr (cur + c.p.m) qRep (stored.getD jq #[]) (tvAPExt qPt) := by
    intro s hs stored ⟨hst, hsh⟩
    have hsts := tvAP_storedTbls_frame (hc.frameOrig hs) hc.disj hst
    exact ⟨hc.hW128, hc.hv, lt_trans hjq hc.hjj,
      tvParamsMemOk_frame (hc.frameOrig hs) hc.disj hc.hP,
      (hsts.2 jq hjq).2.2.2, xPtMemOk_frame (hc.frameOrig hs) hc.disj hQPt,
      tvAP_rangeOk hc.hpv (lt_trans hjq hc.hjj), hsh jq hjq, by omega, lt_trans hqRepLt hqW⟩
  have h2 : MiniStateOk lib (tvAPCallSet L.certOff (tvAPCertArgs rSlot qOffE) 7)
      c.cfg c.dataBits c.witBits (c.FI (c.env cur ok rs.1 rs.2 jq) Δ1)
      (fun s => ∃ okB : Bool, c.FI (c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) Δ2 s ∧
        ∀ stored, c.ValidStored stored →
          okB = tvCertSpec c.cfg c.dataBits c.witBits jq (cur + c.p.m) qRep
            (stored.getD jq #[]) (tvAPExt qPt))
      ((50 + qOffE.timeCost) + tvCertTime c.cfg.M + 7) := by
    have hargsOk : ∀ s, c.FI (c.env cur ok rs.1 rs.2 jq) Δ1 s →
        TcArgsOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (tvAPCertArgs rSlot qOffE)
          [c.P, jq, s.mem.getD (c.tblsPtr + 2 * jq) 0, s.mem.getD (c.tblsPtr + 2 * jq + 1) 0,
            qPtPtr, cur + c.p.m, qRep] := by
      intro s hs
      obtain ⟨st0, hst0, _⟩ := hc.hStEx
      have hsts := tvAP_storedTbls_frame (hc.frameOrig hs) hc.disj hst0
      have htW := hsts.1; obtain ⟨htL, htM0, htM1, _⟩ := hsts.2 jq hjq
      have hv10 : TcOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (.var 10) jq :=
        tcOk_var 10
      have hv2 : TcOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (.var 2) c.tblsPtr :=
        tcOk_var 2
      have hv3 : TcOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (.var 3) cur :=
        tcOk_var 3
      have hsm : TcOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (slotE 0 3) c.p.m :=
        hc.slot hs (i := 3) (by decide)
      have hidx := tcOk_add hv2
        (tcOk_mul (tcOk_const (hc.cW (k := 2) (by decide))) hv10 (by omega)) (by omega)
      have hrV : TcOk c.cfg c.witBits s.mem (c.env cur ok rs.1 rs.2 jq) (.var rSlot) qRep := by
        rcases hrSlot with rfl | rfl <;> exact tcOk_var _
      exact tcArgsOk_cons (tcOk_var 0) (tcArgsOk_cons hv10
        (tcArgsOk_cons (tcOk_load hidx (by omega) htM0)
        (tcArgsOk_cons (tcOk_load (tcOk_add hidx (tcOk_const (hc.cW (k := 1) (by decide)))
          (by omega)) htL htM1)
        (tcArgsOk_cons (hQOff qRep s hs)
        (tcArgsOk_cons (tcOk_add hv3 hsm (by omega))
        (tcArgsOk_cons hrV tcArgsOk_nil))))))
    exact fun {_} hext => miniStateOk_post
      (miniStateOk_callSet (P := c.FI (c.env cur ok rs.1 rs.2 jq) Δ1)
      (Q := fun s => ∃ okB : Bool, c.FI (c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) Δ2 s ∧
        ∀ stored, c.ValidStored stored →
          okB = tvCertSpec c.cfg c.dataBits c.witBits jq (cur + c.p.m) qRep
            (stored.getD jq #[]) (tvAPExt qPt))
      (i := 7) (argEs := tvAPCertArgs rSlot qOffE)
      (envOf := readEnv c.fp 11) (Δ := Δ1) (s0 := c.s0)
      (maxExtra := tvCertMem c.cfg.M) (maxTime := tvCertTime c.cfg.M) hS.cert
      (fun _ _ _ => tvCertPre_frameFalse) (fun _ _ _ _ _ _ => tvCertPre_callPush)
      (fun _ _ _ _ _ h01 _ => tvCertPost_frame h01) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1]
        have hA := hargsOk s hs
        obtain ⟨st0, hst0⟩ := hc.hStEx
        dsimp only; rw [hA.2]
        refine ⟨hs, hA.1, ⟨_, _, _, _, _, _, _, _, _, rfl, hhyps s hs st0 hst0⟩,
          le_rfl, le_rfl, ?_⟩
        have := hs.2.2; dsimp only [Δ1] at this
        generalize tvAPReadFEMem c.p.m = R at hΔ this
        generalize tvCertMem c.cfg.M = C at hΔ ⊢; omega)
      (fun s _ rv hs hf' _ hp => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf' hp
        rw [(hargsOk s hs).2] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, ha, hr, hrv2, hsem⟩
        simp only [List.cons.injEq, and_true] at ha hr
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ha; subst hr
        rw [tvAPTailEnv_upd7] at hf'
        have hrvEq : (if decide (rv = 1) then 1 else 0) = rv := by
          by_cases h : rv = 1
          · simp [h]
          · have h0 : rv = 0 := by omega
            simp [h0]
        refine ⟨decide (rv = 1), ?_, fun stored hst => ?_⟩
        · dsimp only [TVAPTailCtx.FI]; rw [hrvEq]
          exact frameInv_mono_delta hf' (by dsimp only [Δ2]; rw [hcm])
        · have hv := hsem (stored.getD jq #[]) (tvAPExt qPt) (hhyps s hs stored hst)
          rw [hv]; cases tvCertSpec c.cfg c.dataBits c.witBits jq (cur + c.p.m) qRep
            (stored.getD jq #[]) (tvAPExt qPt) <;> rfl))
      (fun _ h => h) (by rw [hct]) hext
  have h3 : ∀ okB : Bool, MiniStateOk lib (tvAPSetVar 3 tvAPNextCurE) c.cfg c.dataBits c.witBits
      (c.FI (c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) Δ2)
      (c.FI (c.env (cur + c.p.m + tvCertStride c.p) (if okB then 1 else 0) rs.1 rs.2 jq)
        (Δ0 + tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 360)) (78 + 5) := fun okB =>
    miniStateOk_post (miniStateOk_setVar
      (P := c.FI (c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) Δ2)
      (Q := c.FI (c.env (cur + c.p.m + tvCertStride c.p) (if okB then 1 else 0) rs.1 rs.2 jq)
        (Δ0 + tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 360))
      (i := 3) (e := tvAPNextCurE) (envOf := readEnv c.fp 11)
      (Δ := Δ2) (s0 := c.s0)
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1]
        have hv3 : TcOk c.cfg c.witBits s.mem _ (.var 3) cur :=
          tcOk_var (env := c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) 3
        have hsm : TcOk c.cfg c.witBits s.mem _ (slotE 0 3) c.p.m :=
          hc.slot hs (i := 3) (by decide)
        have hnc := tcOk_add (tcOk_add hv3 hsm (by omega)) (hc.stride hs) (by omega)
        refine ⟨hs, hnc.1, ?_⟩
        have hle := hs.2.2; dsimp only [Δ2, Δ1] at hle
        change s.mem.length + tvAPNextCurE.memCost + 14 ≤ c.cfg.maxMem; rw [hnm]
        generalize tvAPReadFEMem c.p.m = R at hΔ hle
        generalize tvCertMem c.cfg.M = C at hΔ hle; omega)
      (fun s _ hs hf' _ => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf'
        have hv3 : TcOk c.cfg c.witBits s.mem _ (.var 3) cur :=
          tcOk_var (env := c.env cur (if okB then 1 else 0) rs.1 rs.2 jq) 3
        have hsm : TcOk c.cfg c.witBits s.mem _ (slotE 0 3) c.p.m :=
          hc.slot hs (i := 3) (by decide)
        have hnc := tcOk_add (tcOk_add hv3 hsm (by omega)) (hc.stride hs) (by omega)
        change TcOk c.cfg c.witBits s.mem _ tvAPNextCurE _ at hnc
        rw [hnc.2, tvAPTailEnv_upd3] at hf'
        refine frameInv_mono_delta hf' ?_
        dsimp only [Δ2, Δ1]; generalize tvAPReadFEMem c.p.m = R
        generalize tvCertMem c.cfg.M = C; omega))
      (fun _ h => h) (by rw [hnt])
  intro _ hext
  refine miniStateOk_post (miniStateOk_seq h1 (miniStateOk_seq h2
    (miniStateOk_exists_elim fun okB => miniStateOk_mono
      (fun _ ⟨hf, hp⟩ => ⟨hp, hf⟩) (fun _ h => h) le_rfl
      (miniStateOk_of_pure fun hp =>
        miniStateOk_post (h3 okB) (fun _ hf => ⟨okB, hf, hp⟩) le_rfl)))) (fun _ h => h) ?_ hext
  generalize tvAPReadFETime c.p.m = R; generalize tvCertTime c.cfg.M = C; omega

theorem tvAP_qTime_le {t R C : ℕ} (ht : t ≤ 30) :
    t + max 0 (15 + (9 + max 6 (R + C + 200) + 2)) + 2 ≤ R + C + 400 := by omega

theorem tvAP_qMem_add_le {Δ R C : ℕ} :
    Δ + 60 + 30 + 18 + R + C + 360 ≤ Δ + (R + C + 800) := by omega

theorem tvAP_qMem_in_le {L Δ R C M : ℕ} (h : L + Δ + (R + C + 800) + 4 ≤ M) :
    L + (Δ + 60 + 30 + 18) + R + C + 500 ≤ M := by
  have h1 : L + (Δ + 60 + 30 + 18) + R + C + 500 = L + Δ + R + C + (60 + 30 + 18 + 500) := by
    ac_rfl
  have h2 : L + Δ + (R + C + 800) + 4 = L + Δ + R + C + (800 + 4) := by ac_rfl
  rw [h1]; rw [h2] at h
  exact le_trans (Nat.add_le_add_left (by decide) _) h

/-- Unified verification of one conditional query block (Q1 or Q2). -/
theorem tvAP_query_ok {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPTailCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits)
    {rSlot : Fin 11} (hrSlot : rSlot = 8 ∨ rSlot = 9)
    {condE jE qOffE : MiniExpr 11} {condB prevOk : Bool} {jq qPtPtr cur r1 r2 tmp Δ : ℕ}
    {qPt : Fin c.p.b → ℕ}
    (hr0 : TVAPTailCtx.setR rSlot r1 r2 0 = (r1, r2))
    (hcur : cur + c.p.m + tvCertStride c.p + (c.cfg.M + 2) ^ 100 < 2 ^ c.cfg.W)
    (hCond : ∀ s, c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) Δ s →
      TcOk c.cfg c.witBits s.mem (c.env cur (if prevOk then 1 else 0) r1 r2 tmp)
        condE (if condB then 1 else 0))
    (hCondM : condE.memCost ≤ 60) (hCondT : condE.timeCost ≤ 30)
    (hJ : ∀ s, c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) (Δ + 60) s →
      TcOk c.cfg c.witBits s.mem (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) jE jq)
    (hJM : jE.memCost ≤ 20) (hJT : jE.timeCost ≤ 10)
    (hQOff : ∀ rVal s,
      c.FI (c.env cur (if prevOk then 1 else 0) (TVAPTailCtx.setR rSlot r1 r2 rVal).1
        (TVAPTailCtx.setR rSlot r1 r2 rVal).2 jq)
        (Δ + 60 + 30 + 18 + 22 + tvAPReadFEMem c.p.m + 12) s →
      TcOk c.cfg c.witBits s.mem
        (c.env cur (if prevOk then 1 else 0) (TVAPTailCtx.setR rSlot r1 r2 rVal).1
          (TVAPTailCtx.setR rSlot r1 r2 rVal).2 jq) qOffE qPtPtr)
    (hQOffM : qOffE.memCost ≤ 30) (hQOffT : qOffE.timeCost ≤ 15)
    (hQPt : XPtMemOk c.cfg c.orig.mem qPtPtr c.p (tvAPExt qPt))
    (hΔ : c.s0.mem.length + Δ + tvAPQMem c.cfg.M + 4 ≤ c.cfg.maxMem) :
    MiniStateOk lib (tvAPQueryCode L condE jE qOffE rSlot) c.cfg c.dataBits c.witBits
      (c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) Δ)
      (fun s' => ∃ (okB : Bool) (cur' r' tmp' : ℕ),
        let rs := TVAPTailCtx.setR rSlot r1 r2 r'
        c.FI (c.env cur' (if okB then 1 else 0) rs.1 rs.2 tmp') (Δ + tvAPQMem c.cfg.M) s' ∧
        r' < 2 ^ c.p.m ∧ cur' ≤ cur + c.p.m + tvCertStride c.p ∧
        ∀ stored, c.ValidStored stored →
          tvAPQStep c.cfg.M c.x c.w c.p c.jj stored jq qPt condB prevOk cur = (okB, cur', r'))
      (tvAPQTime c.cfg.M) := by
  let Q : MiniState → Prop := fun s' => ∃ (okB : Bool) (cur' r' tmp' : ℕ),
    let rs := TVAPTailCtx.setR rSlot r1 r2 r'
    c.FI (c.env cur' (if okB then 1 else 0) rs.1 rs.2 tmp') (Δ + tvAPQMem c.cfg.M) s' ∧
    r' < 2 ^ c.p.m ∧ cur' ≤ cur + c.p.m + tvCertStride c.p ∧
    ∀ stored, c.ValidStored stored →
      tvAPQStep c.cfg.M c.x c.w c.p c.jj stored jq qPt condB prevOk cur = (okB, cur', r')
  have hQSafe : ∀ s, Q s → c.cfg.minAddr ≤ s.mem.length ∧ s.mem.length + 4 ≤ c.cfg.maxMem := by
    intro _ ⟨_, _, _, _, hf, _⟩; exact ⟨hf.1.1.hLen, by have := hf.2.2; omega⟩
  have hQPc : ∀ s pc, Q s → Q { s with pc := pc } := fun _ pc ⟨a, b, d, f, hf, h1, h2, h3⟩ =>
    ⟨a, b, d, f, frameInv_with_pc pc hf, h1, h2, h3⟩
  have h0lt : 0 < 2 ^ c.p.m := Nat.two_pow_pos _
  have hqm : tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 800 = tvAPQMem c.cfg.M :=
    (tvAP_qMem_eq c.cfg.M).symm
  have hqt : tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 400 = tvAPQTime c.cfg.M :=
    (tvAP_qTime_eq c.cfg.M).symm
  have houter : MiniStateOk lib (tvAPQueryCode L condE jE qOffE rSlot) c.cfg c.dataBits c.witBits
      (c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) Δ) Q
      (condE.timeCost + max 0 (15 + (9 +
        max 6 (tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 200) + 2)) + 2) :=
    tvAP_if_ok (lib := lib) (mc := 60) (Q := Q)
      (env := c.env cur (if prevOk then 1 else 0) r1 r2 tmp) (s0 := c.s0) (Δ := Δ)
      hCondM (by omega) hCond
    (BThen := 0) (BElse := 15 + (9 + max 6 (tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 200) + 2))
    (fun hz => by
      have hcf : condB = false := by cases condB <;> simp at hz ⊢
      refine fun {_} hext => miniStateOk_post (dataBits := c.dataBits) (witBits := c.witBits)
        miniStateOk_nil (fun _ hf => ?_) le_rfl hext
      refine ⟨prevOk, cur, 0, tmp, ?_, h0lt, by omega, fun stored _ => by
        unfold tvAPQStep; rw [hcf]; rfl⟩
      rw [hr0]; exact frameInv_mono_delta hf (by omega))
    (fun hnz => by
      have hct : condB = true := by cases condB <;> simp at hnz ⊢
      have hsetJ : MiniStateOk lib (tvAPSetVar 10 jE) c.cfg c.dataBits c.witBits
          (c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) (Δ + 60))
          (c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 jq) (Δ + 60 + 30)) 15 :=
        miniStateOk_post (miniStateOk_setVar
          (P := c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 tmp) (Δ + 60))
          (Q := c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 jq) (Δ + 60 + 30))
          (i := 10) (e := jE) (envOf := readEnv c.fp 11) (Δ := Δ + 60) (s0 := c.s0)
          (fun s hs => by
            rw [miniFrameOk_readEnv_eq hs.1]
            exact ⟨hs, (hJ s hs).1, by have := hs.2.2; omega⟩)
          (fun s _ hs hf' _ => by
            rw [miniFrameOk_readEnv_eq hs.1, (hJ s hs).2, tvAPTailEnv_upd10] at hf'
            exact frameInv_mono_delta hf' (by omega)))
          (fun _ h => h) (by omega)
      have hinner : MiniStateOk lib
          (seqMini ((MiniExpr.bin (K := 11) .lt (.var 10) (.var 1)).compile 0)
            (ifJzMini (tvAPSetVar 7 (.const 0))
              (seqMini (tvAPCallSet coreOffs.offReadFEWit [slotE 0 3, .var 3] rSlot)
                (seqMini (tvAPCallSet L.certOff (tvAPCertArgs rSlot qOffE) 7)
                  (tvAPSetVar 3 tvAPNextCurE)))))
          c.cfg c.dataBits c.witBits
          (c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 jq) (Δ + 60 + 30)) Q
          (9 + max 6 (tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 200) + 2) :=
        tvAP_if_ok (lib := lib) (Q := Q)
        (env := c.env cur (if prevOk then 1 else 0) r1 r2 jq) (s0 := c.s0) (Δ := Δ + 60 + 30)
        (condE := (MiniExpr.bin (K := 11) .lt (.var 10) (.var 1)))
        (c := if jq < c.jj then 1 else 0) (mc := 18) (by decide) (by omega)
        (fun _ _ => tvAPOk_lt (tcOk_var 10) (tcOk_var 1))
        (BThen := 6) (BElse := tvAPReadFETime c.p.m + tvCertTime c.cfg.M + 200)
        (fun hjz => by
          have hjge : ¬ jq < c.jj := by
            by_cases h : jq < c.jj
            · simp [h] at hjz
            · exact h
          refine fun {_} hext => miniStateOk_post (miniStateOk_setVar
            (P := c.FI (c.env cur (if prevOk then 1 else 0) r1 r2 jq) (Δ + 60 + 30 + 18))
            (Q := c.FI (c.env cur 0 r1 r2 jq) (Δ + tvAPQMem c.cfg.M))
            (i := 7) (e := .const 0) (envOf := readEnv c.fp 11) (Δ := Δ + 60 + 30 + 18) (s0 := c.s0)
            (fun _ hs => ⟨by rw [miniFrameOk_readEnv_eq hs.1]; exact hs,
              hc.cW (k := 0) (by decide), by have := hs.2.2; change _ + 2 + 14 ≤ _; omega⟩)
            (fun _ _ hs hf' _ => by
              rw [miniFrameOk_readEnv_eq hs.1] at hf'
              change FrameInv _ _ _ _ _ _ _ (Function.update _ 7 0) _ _ _ _ at hf'
              rw [tvAPTailEnv_upd7] at hf'
              exact frameInv_mono_delta hf' (by change _ + 2 + 10 ≤ Δ + tvAPQMem c.cfg.M; omega)))
            (fun _ hf => ⟨false, cur, 0, jq, by
                change c.FI (c.env cur 0 (TVAPTailCtx.setR rSlot r1 r2 0).1
                  (TVAPTailCtx.setR rSlot r1 r2 0).2 jq) _ _
                rw [hr0]; exact hf, h0lt, by omega, fun stored _ => by
                  unfold tvAPQStep; rw [hct, if_pos rfl, if_neg hjge]⟩) (by decide) hext)
        (fun hjnz => by
          have hjlt : jq < c.jj := by
            by_cases h : jq < c.jj
            · exact h
            · simp [h] at hjnz
          have hΔ' : c.s0.mem.length + Δ +
              (tvAPReadFEMem c.p.m + tvCertMem c.cfg.M + 800) + 4 ≤ c.cfg.maxMem := by
            rw [hqm]; exact hΔ
          refine fun {_} hext => miniStateOk_post
            (tvAP_query_doCert c hc hS hrSlot hjlt hcur hQOff hQOffM hQOffT hQPt
              (tvAP_qMem_in_le hΔ'))
            (fun _ ⟨okB, hf, hokB⟩ => ?_) le_rfl hext
          refine ⟨okB, cur + c.p.m + tvCertStride c.p, readFieldElem c.p.m (tvWf c.w) cur, jq,
            frameInv_mono_delta hf (by rw [← hqm]; exact tvAP_qMem_add_le),
            readFieldElem_lt_two_pow _ _ _, le_rfl, fun stored hst => ?_⟩
          unfold tvAPQStep; rw [hct, if_pos rfl, if_pos hjlt]
          have h1 := hokB stored hst
          have h2 := tvCert_snd c.cfg.M (tvReadStageParam c.cfg.M c.x c.p jq)
            (stored.getD jq #[]) (tvWf c.w) (cur + c.p.m) qPt
            (readFieldElem c.p.m (tvWf c.w) cur)
          dsimp only [tvCertSpec] at h1
          have heta : (fun i : Fin c.p.b => tvAPExt qPt i.1) = qPt := by
            funext i; exact dif_pos i.isLt
          rw [heta] at h1
          rw [h1, ← h2])
        hQSafe hQPc
      exact fun {_} hext => miniStateOk_seq hsetJ hinner hext)
    hQSafe hQPc
  intro _ hext
  refine miniStateOk_post houter (fun _ h => h) ?_ hext
  rw [← hqt]
  exact tvAP_qTime_le hCondT

theorem tvAP_tail_ret {lib : List MiniInstr} (c : TVAPTailCtx) (hc : c.Ok)
    (ok2B : Bool) (cur2 r1 r2 : ℕ) (hcur2 : cur2 ≤ c.cur0 + tvPatCost c.p)
    (hq2 : ∀ stored, c.ValidStored stored →
      let q1 := tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
        (opUsesQ1 c.op) true c.cur0
      let q2 := tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.2.1 c.qs.2.2
        (q1.1 && opUsesQ2 c.op) q1.1 q1.2.1
      q1.2.2 = r1 ∧ q2 = (ok2B, cur2, r2)) :
    let Δ2 := 20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M + 74 + etsrMem c.p.m + 12 +
      62 + tvAPGfMulMem c.p.m + 12
    let prod := gfMul c.p.irred c.p.m c.uq.2
      (evalT5StageRule c.p.irred c.p.m c.p.b c.op c.uq.1 r1 r2)
    MiniStateOk lib (tvAPRet3 (K := 11) (.var 7) (.var 3) (.bin .mod (.var 10) (.const 2)))
      c.cfg c.dataBits c.witBits (c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 prod) Δ2)
      c.Final 18 := by
  dsimp only
  have hmem : c.s0.mem.length + (20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M + 74 +
      etsrMem c.p.m + 12 + 62 + tvAPGfMulMem c.p.m + 12) + 60 ≤ c.cfg.maxMem := by
    have hm := hc.hmax; rw [tvAP_tailBodyMem_eq] at hm; dsimp only [TVAPTailCtx.p]
    generalize tvAPQMem c.cfg.M = Q at hm ⊢
    generalize etsrMem (tvParams c.cfg.M).m = E at hm ⊢
    generalize tvAPGfMulMem (tvParams c.cfg.M).m = G at hm ⊢
    omega
  have hle : 20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M + 74 + etsrMem c.p.m + 12 +
      62 + tvAPGfMulMem c.p.m + 12 + 60 ≤ tvAPTailBodyMem c.cfg.M := by
    rw [tvAP_tailBodyMem_eq]; dsimp only [TVAPTailCtx.p]
    generalize tvAPQMem c.cfg.M = Q
    generalize etsrMem (tvParams c.cfg.M).m = E
    generalize tvAPGfMulMem (tvParams c.cfg.M).m = G
    omega
  intro _ hext
  refine miniStateOk_post (tvAP_ret3_ok (lib := lib)
    (env := c.env cur2 (if ok2B then 1 else 0) r1 r2
      (gfMul c.p.irred c.p.m c.uq.2 (evalT5StageRule c.p.irred c.p.m c.p.b c.op c.uq.1 r1 r2)))
    (orig := c.orig) (s0 := c.s0) (vs := c.vs) (cs := c.cs) (args := []) (mc := 60)
    (e0 := .var 7) (e1 := .var 3) (e2 := .bin .mod (.var 10) (.const 2))
    (v0 := if ok2B then 1 else 0) (v1 := cur2)
    (v2 := gfMul c.p.irred c.p.m c.uq.2
      (evalT5StageRule c.p.irred c.p.m c.p.b c.op c.uq.1 r1 r2) % 2)
    (PostMem := fun _ _ _ res => ∀ stored, c.ValidStored stored →
      let r := tvPatRes c.cfg.M c.x c.w c.p c.jj stored c.e c.cmn c.cur0 c.pat
      res = [if r.1 then 1 else 0, r.2.1, if r.2.2 then 1 else 0] ∧
        r.2.1 ≤ c.cur0 + tvPatCost c.p)
    hc.hBound
    (fun _ _ => tvAPOk_mod2 (tcOk_var 10) (hc.cW (k := 2) (by decide)))
    (fun _ _ => tcOk_var 3) (fun _ _ => tcOk_var 7) (by decide) hmem
    (fun _ stored hst =>
      tvAP_patRes_pack c.cfg.M c.x c.w c.p c.jj stored c.e c.cmn c.cur0 c.pat
        c.uq c.qs rfl rfl hcur2 (hq2 stored hst)))
    (fun _ ⟨res, hok, hfr, hml, hp⟩ => ⟨res, hok, hfr,
      le_trans hml (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _), hp⟩)
    (by decide) hext

theorem tvAP_tail_afterQ {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPTailCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits)
    (ok2B : Bool) (cur2 r1 r2 tmp2 : ℕ) (hr1 : r1 < 2 ^ c.p.m) (hr2 : r2 < 2 ^ c.p.m)
    (hcur2 : cur2 ≤ c.cur0 + tvPatCost c.p)
    (hq2 : ∀ stored, c.ValidStored stored →
      let q1 := tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
        (opUsesQ1 c.op) true c.cur0
      let q2 := tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.2.1 c.qs.2.2
        (q1.1 && opUsesQ2 c.op) q1.1 q1.2.1
      q1.2.2 = r1 ∧ q2 = (ok2B, cur2, r2)) :
    let Δ := 20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M
    MiniStateOk lib
      (seqMini (tvAPCallSet L.etsrOff tvAPEtsrArgs 10)
        (seqMini (tvAPCallSet fieldOffs.offGfMul tvAPGfMulArgs 10)
          (tvAPRet3 (K := 11) (.var 7) (.var 3) (.bin .mod (.var 10) (.const 2)))))
      c.cfg c.dataBits c.witBits
      (c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2) Δ) c.Final
      (etsrTime c.p.m + tvAPGfMulTime c.p.m + 100) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hem, het, hgm, hgt⟩ := tvAP_tail_costs 8 (.const 0)
  have hUqLt := tvAP_unpack_lt c.p.m c.p.b
    (tvAddr c.p (tvArrPat c.p (tvReadStageParam c.cfg.M c.x c.p c.jj).arrExt c.cmn c.e c.pat) c.e)
  let Δ := 20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M
  let Δ1 := Δ + 74 + etsrMem c.p.m + 12
  let Δ2 := Δ1 + 62 + tvAPGfMulMem c.p.m + 12
  let val := evalT5StageRule c.p.irred c.p.m c.p.b c.op c.uq.1 r1 r2
  let prod := gfMul c.p.irred c.p.m c.uq.2 val
  have hetsr : MiniStateOk lib (tvAPCallSet L.etsrOff tvAPEtsrArgs 10) c.cfg c.dataBits c.witBits
      (c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2) Δ)
      (fun s => c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1 s ∧ val < 2 ^ c.p.m)
      (37 + etsrTime c.p.m + 7) := by
    have hA : ∀ s, c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2) Δ s →
        TcArgsOk c.cfg c.witBits s.mem (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2) tvAPEtsrArgs
          [c.p.irred, c.p.m, c.p.b, c.opPtr, c.xPtr, r1, r2] := fun _ hs =>
      tcArgsOk_cons (hc.slot hs (i := 24) (by decide))
        (tcArgsOk_cons (hc.slot hs (i := 3) (by decide))
        (tcArgsOk_cons (hc.slot hs (i := 7) (by decide))
        (tcArgsOk_cons (tcOk_var 4) (tcArgsOk_cons (tcOk_var 6)
        (tcArgsOk_cons (tcOk_var 8) (tcArgsOk_cons (tcOk_var 9) tcArgsOk_nil))))))
    exact fun {_} hext => miniStateOk_post
      (miniStateOk_callSet (P := c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2) Δ)
      (Q := fun s => c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1 s ∧ val < 2 ^ c.p.m)
      (i := 10) (argEs := tvAPEtsrArgs) (envOf := readEnv c.fp 11)
      (Δ := Δ) (s0 := c.s0) (maxExtra := etsrMem c.p.m) (maxTime := etsrTime c.p.m) hS.etsr
      (fun _ _ _ => tvAP_etsrPre_frame)
      (fun m a _ _ _ _ => tvAP_etsrPre_frame (memFrame_callPush c.cfg m _))
      (fun _ _ _ _ _ h01 _ => tvAP_etsrPost_frame h01) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl)
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1]
        have hX := tvAP_xOk_frame (hc.frameOrig hs) hc.disj hc.hXOk
        have hop := tvAP_opMemOk_frame (hc.frameOrig hs) hc.disj hc.hOp
        dsimp only; rw [(hA s hs).2]
        refine ⟨hs, (hA s hs).1, ⟨c.p.irred, c.p.m, c.p.b, c.opPtr, c.xPtr, r1, r2, c.op, rfl,
          hc.hf.mpos, hc.hf.mW, hc.hf.irred.1, hc.hf.irred.2, hr1, hr2,
          by have := hX.2.1; omega, hop, fun j hj =>
            ⟨(hX.2.2.1 j (by omega)).1, (hX.2.2.1 j (by omega)).2,
              by rw [hX.2.2.2.1 j hj]; exact hUqLt.1 _⟩⟩, le_rfl, le_rfl, ?_⟩
        have hm := hc.hmax; rw [tvAP_tailBodyMem_eq] at hm
        have hle := hs.2.2; dsimp only [Δ] at hle
        change s.mem.length + argsMemCost tvAPEtsrArgs + etsrMem c.p.m + 20 ≤ c.cfg.maxMem
        rw [hem]; generalize tvAPQMem c.cfg.M = Q at hm hle
        generalize etsrMem c.p.m = E at hm ⊢; omega)
      (fun s _ rv hs hf' _ hp => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf' hp; rw [(hA s hs).2] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, ha, hr, hrvLt, hsem⟩
        simp only [List.cons.injEq, and_true] at ha hr
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ha; subst hr
        have hX := tvAP_xOk_frame (hc.frameOrig hs) hc.disj hc.hXOk
        have hop := tvAP_opMemOk_frame (hc.frameOrig hs) hc.disj hc.hOp
        have hv := hsem c.op hop fun j hj =>
          ⟨(hX.2.2.1 j (by omega)).1, (hX.2.2.1 j (by omega)).2,
            by rw [hX.2.2.2.1 j hj]; exact hUqLt.1 _⟩
        dsimp only at hv
        have hxf : (fun idx : Fin c.p.b => s.mem.getD (c.xPtr + idx.1) 0) = c.uq.1 := by
          funext idx; exact hX.2.2.2.1 idx.1 idx.2
        rw [hxf] at hv; change rv = val at hv; subst hv
        rw [tvAPTailEnv_upd10] at hf'
        exact ⟨frameInv_mono_delta hf' (by dsimp only [Δ1]; rw [hem]), hrvLt⟩))
      (fun _ h => h) (by rw [het]) hext
  have hgf : val < 2 ^ c.p.m → MiniStateOk lib (tvAPCallSet fieldOffs.offGfMul tvAPGfMulArgs 10)
      c.cfg c.dataBits c.witBits
      (c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1)
      (c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 prod) Δ2)
      (31 + tvAPGfMulTime c.p.m + 7) := by
    intro hvalLt
    have hA : ∀ s, c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1 s →
        TcArgsOk c.cfg c.witBits s.mem (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) tvAPGfMulArgs
          [c.p.irred, c.p.m, c.uq.2, val] := by
      intro s hs
      have hX := tvAP_xOk_frame (hc.frameOrig hs) hc.disj hc.hXOk
      have hv6 : TcOk c.cfg c.witBits s.mem (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) (.var 6)
          c.xPtr := tcOk_var 6
      have hsb : TcOk c.cfg c.witBits s.mem (c.env cur2 (if ok2B then 1 else 0) r1 r2 val)
          (slotE 0 7) c.p.b := hc.slot hs (i := 7) (by decide)
      have huA := tcOk_add hv6 hsb (by have := hX.2.1; omega)
      have hu := tcOk_congr
        (tcOk_load huA (hX.2.2.1 c.p.b (by omega)).1 (hX.2.2.1 c.p.b (by omega)).2) hX.2.2.2.2
      exact tcArgsOk_cons (hc.slot hs (i := 24) (by decide))
        (tcArgsOk_cons (hc.slot hs (i := 3) (by decide))
        (tcArgsOk_cons hu (tcArgsOk_cons (tcOk_var 10) tcArgsOk_nil)))
    exact fun {_} hext => miniStateOk_post
      (miniStateOk_callSet (P := c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1)
      (Q := c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 prod) Δ2)
      (i := 10) (argEs := tvAPGfMulArgs) (envOf := readEnv c.fp 11)
      (Δ := Δ1) (s0 := c.s0) (maxExtra := tvAPGfMulMem c.p.m) (maxTime := tvAPGfMulTime c.p.m)
      hS.field.specGfMul (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ ⟨_, _, _, _, _, hr⟩ => by rw [hr]; rfl)
      (fun s hs => by
        rw [miniFrameOk_readEnv_eq hs.1]; dsimp only; rw [(hA s hs).2]
        refine ⟨hs, (hA s hs).1, ⟨c.p.irred, c.p.m, c.uq.2, val, rfl, hc.hf.irred.1, hc.hf.irred.2,
          hUqLt.2, hvalLt, hc.hf.mW⟩, le_rfl, le_rfl, ?_⟩
        have hm := hc.hmax; rw [tvAP_tailBodyMem_eq] at hm
        have hle := hs.2.2; dsimp only [Δ1, Δ] at hle
        change s.mem.length + argsMemCost tvAPGfMulArgs + tvAPGfMulMem c.p.m + 20 ≤ c.cfg.maxMem
        rw [hgm]; generalize tvAPQMem c.cfg.M = Q at hm hle
        generalize etsrMem c.p.m = E at hm hle
        generalize tvAPGfMulMem c.p.m = G at hm ⊢; omega)
      (fun s _ rv hs hf' _ hp => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf' hp; rw [(hA s hs).2] at hp
        rcases hp with ⟨_, _, _, _, ha, hr⟩
        simp only [List.cons.injEq, and_true] at ha hr
        obtain ⟨rfl, rfl, rfl, rfl⟩ := ha; subst hr
        rw [tvAPTailEnv_upd10] at hf'
        exact frameInv_mono_delta hf' (by dsimp only [Δ2]; rw [hgm])))
      (fun _ h => h) (by rw [hgt]) hext
  have hrest : MiniStateOk lib
      (seqMini (tvAPCallSet fieldOffs.offGfMul tvAPGfMulArgs 10)
        (tvAPRet3 (K := 11) (.var 7) (.var 3) (.bin .mod (.var 10) (.const 2))))
      c.cfg c.dataBits c.witBits
      (fun s => c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 val) Δ1 s ∧ val < 2 ^ c.p.m)
      c.Final ((31 + tvAPGfMulTime c.p.m + 7) + 18) :=
    miniStateOk_mono (fun _ ⟨a, b⟩ => ⟨b, a⟩) (fun _ h => h) le_rfl
      (miniStateOk_of_pure fun hv =>
        miniStateOk_seq (hgf hv) (tvAP_tail_ret c hc ok2B cur2 r1 r2 hcur2 hq2))
  intro _ hext
  refine miniStateOk_post (miniStateOk_seq hetsr hrest) (fun _ h => h) ?_ hext
  generalize etsrTime c.p.m = E; generalize tvAPGfMulTime c.p.m = G; omega

theorem tvAP_tail_body {lib : List MiniInstr} {L : TVAuditLib} (c : TVAPTailCtx) (hc : c.Ok)
    (hS : TVAuditSpecs lib L c.cfg c.dataBits c.witBits) :
    MiniStateOk lib (tvAPTailBody L) c.cfg c.dataBits c.witBits
      (c.FI (c.env c.cur0 0 0 0 0) 0) c.Final (tvAPTailBodyTime c.cfg.M) := by
  have hd50 := hc.d50
  have hcost : tvPatCost c.p = 2 * (c.p.m + tvCertStride c.p) + c.p.D ^ 50 + 1 := rfl
  have hcur0W := hc.hCur
  have hbud1 : c.s0.mem.length + 20 + tvAPQMem c.cfg.M + 4 ≤ c.cfg.maxMem ∧
      c.s0.mem.length + (20 + tvAPQMem c.cfg.M) + tvAPQMem c.cfg.M + 4 ≤ c.cfg.maxMem := by
    have hm := hc.hmax; rw [tvAP_tailBodyMem_eq] at hm
    generalize tvAPQMem c.cfg.M = Q at hm ⊢; omega
  have hinit : MiniStateOk lib (tvAPSetVar 7 (.const 1)) c.cfg c.dataBits c.witBits
      (c.FI (c.env c.cur0 0 0 0 0) 0) (c.FI (c.env c.cur0 1 0 0 0) 20) 6 :=
    miniStateOk_post (miniStateOk_setVar (P := c.FI (c.env c.cur0 0 0 0 0) 0)
      (Q := c.FI (c.env c.cur0 1 0 0 0) 20) (i := 7) (e := .const 1) (envOf := readEnv c.fp 11)
      (Δ := 0) (s0 := c.s0)
      (fun _ hs => ⟨by rw [miniFrameOk_readEnv_eq hs.1]; exact hs,
        hc.cW (k := 1) (by decide), by have := hs.2.2; change _ + 2 + 14 ≤ _; omega⟩)
      (fun _ _ hs hf' _ => by
        rw [miniFrameOk_readEnv_eq hs.1] at hf'
        change FrameInv _ _ _ _ _ _ _ (Function.update _ 7 1) _ _ _ _ at hf'
        rw [tvAPTailEnv_upd7] at hf'
        exact frameInv_mono_delta hf' (by change 0 + 2 + 10 ≤ 20; omega)))
      (fun _ h => h) (by decide)
  have hq1 : MiniStateOk lib
      (tvAPQueryCode L tvAPCondQ1E (.load (.var 5)) (.bin .add (.var 5) (.const 2)) 8)
      c.cfg c.dataBits c.witBits (c.FI (c.env c.cur0 1 0 0 0) 20)
      (fun s' => ∃ (okB : Bool) (cur' r' tmp' : ℕ),
        let rs := TVAPTailCtx.setR 8 0 0 r'
        c.FI (c.env cur' (if okB then 1 else 0) rs.1 rs.2 tmp') (20 + tvAPQMem c.cfg.M) s' ∧
        r' < 2 ^ c.p.m ∧ cur' ≤ c.cur0 + c.p.m + tvCertStride c.p ∧
        ∀ stored, c.ValidStored stored →
          tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
            (opUsesQ1 c.op) true c.cur0 = (okB, cur', r'))
      (tvAPQTime c.cfg.M) :=
    tvAP_query_ok c hc hS (rSlot := 8) (Or.inl rfl) (condE := tvAPCondQ1E)
    (jE := .load (.var 5)) (qOffE := .bin .add (.var 5) (.const 2)) (condB := opUsesQ1 c.op)
    (prevOk := true) (jq := c.qs.1.1) (qPtPtr := c.qPtr + 2) (qPt := c.qs.1.2)
    (cur := c.cur0) (r1 := 0) (r2 := 0) (tmp := 0) (Δ := 20) rfl (by omega)
    (fun _ hs => by
      obtain ⟨ht, hop⟩ := hc.tag hs
      exact tcOk_congr (tvAPOk_lt (tcOk_const (hc.cW (k := 1) (by decide))) ht) (tvAP_opUsesQ1 hop))
    (by decide) (by decide)
    (fun _ hs => by
      have hQ := tvAP_qOk_frame (hc.frameOrig hs) hc.disj hc.hQOk
      have hc0 := hQ.2.2.1 0 (by omega); rw [Nat.add_zero] at hc0
      exact tcOk_congr (tcOk_load (tcOk_var 5) hc0.1 hc0.2) hQ.2.2.2.1)
    (by decide) (by decide)
    (fun _ _ _ => tcOk_add (tcOk_var 5) (tcOk_const (hc.cW (k := 2) (by decide)))
      (by have := hc.hQOk.2.1; omega))
    (by decide) (by decide) hc.hQOk.2.2.2.2.2.1 hbud1.1
  have hq2Rest : ∀ (ok1B : Bool) (cur1 r1 tmp1 : ℕ),
      r1 < 2 ^ c.p.m → cur1 ≤ c.cur0 + c.p.m + tvCertStride c.p →
      (∀ stored, c.ValidStored stored →
        tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
          (opUsesQ1 c.op) true c.cur0 = (ok1B, cur1, r1)) →
      MiniStateOk lib
        (seqMini (tvAPQueryCode L tvAPCondQ2E (.load (.bin .add (.var 5) (.const 1)))
            (.bin .add (.bin .add (.var 5) (.const 2)) (slotE 0 7)) 9)
          (seqMini (tvAPCallSet L.etsrOff tvAPEtsrArgs 10)
            (seqMini (tvAPCallSet fieldOffs.offGfMul tvAPGfMulArgs 10)
              (tvAPRet3 (K := 11) (.var 7) (.var 3) (.bin .mod (.var 10) (.const 2))))))
        c.cfg c.dataBits c.witBits
        (c.FI (c.env cur1 (if ok1B then 1 else 0) r1 0 tmp1) (20 + tvAPQMem c.cfg.M)) c.Final
        (tvAPQTime c.cfg.M + (etsrTime c.p.m + tvAPGfMulTime c.p.m + 100)) := by
    intro ok1B cur1 r1 tmp1 hr1 hcur1 hspec1
    have hq2 : MiniStateOk lib
        (tvAPQueryCode L tvAPCondQ2E (.load (.bin .add (.var 5) (.const 1)))
          (.bin .add (.bin .add (.var 5) (.const 2)) (slotE 0 7)) 9)
        c.cfg c.dataBits c.witBits
        (c.FI (c.env cur1 (if ok1B then 1 else 0) r1 0 tmp1) (20 + tvAPQMem c.cfg.M))
        (fun s' => ∃ (okB : Bool) (cur' r' tmp' : ℕ),
          let rs := TVAPTailCtx.setR 9 r1 0 r'
          c.FI (c.env cur' (if okB then 1 else 0) rs.1 rs.2 tmp')
            (20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M) s' ∧
          r' < 2 ^ c.p.m ∧ cur' ≤ cur1 + c.p.m + tvCertStride c.p ∧
          ∀ stored, c.ValidStored stored →
            tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.2.1 c.qs.2.2
              (ok1B && opUsesQ2 c.op) ok1B cur1 = (okB, cur', r'))
        (tvAPQTime c.cfg.M) :=
      tvAP_query_ok c hc hS (rSlot := 9) (Or.inr rfl) (condE := tvAPCondQ2E)
      (jE := .load (.bin .add (.var 5) (.const 1)))
      (qOffE := .bin .add (.bin .add (.var 5) (.const 2)) (slotE 0 7))
      (condB := ok1B && opUsesQ2 c.op) (prevOk := ok1B) (jq := c.qs.2.1)
      (qPtPtr := c.qPtr + 2 + c.p.b) (qPt := c.qs.2.2)
      (cur := cur1) (r1 := r1) (r2 := 0) (tmp := tmp1) (Δ := 20 + tvAPQMem c.cfg.M) rfl
      (by omega)
      (fun _ hs => by
        obtain ⟨ht, hop⟩ := hc.tag hs
        have hu2 := tcOk_congr (tvAPOk_bor
          (tvAPOk_bor (tvAPOk_eq ht (tcOk_const (hc.cW (k := 2) (by decide))))
            (tvAPOk_eq ht (tcOk_const (hc.cW (k := 3) (by decide)))))
          (tvAPOk_eq ht (tcOk_const (hc.cW (k := 6) (by decide))))) (tvAP_opUsesQ2 hop)
        exact tcOk_congr (tvAPOk_band (tcOk_var 7) hu2) (tvAP_band01 ok1B (opUsesQ2 c.op)))
      (by decide) (by decide)
      (fun s hs => by
        have hQ := tvAP_qOk_frame (hc.frameOrig hs) hc.disj hc.hQOk
        have hc1 := hQ.2.2.1 1 (by omega)
        have hv5 : TcOk c.cfg c.witBits s.mem (c.env cur1 (if ok1B then 1 else 0) r1 0 tmp1)
            (.var 5) c.qPtr := tcOk_var 5
        exact tcOk_congr (tcOk_load (tcOk_add hv5
          (tcOk_const (hc.cW (k := 1) (by decide))) (by have := hQ.2.1; omega)) hc1.1 hc1.2)
          hQ.2.2.2.2.1)
      (by decide) (by decide)
      (fun rVal s hs =>
        have hv5 : TcOk c.cfg c.witBits s.mem
            (c.env cur1 (if ok1B then 1 else 0) (TVAPTailCtx.setR 9 r1 0 rVal).1
              (TVAPTailCtx.setR 9 r1 0 rVal).2 c.qs.2.1) (.var 5) c.qPtr := tcOk_var 5
        have hsb : TcOk c.cfg c.witBits s.mem
            (c.env cur1 (if ok1B then 1 else 0) (TVAPTailCtx.setR 9 r1 0 rVal).1
              (TVAPTailCtx.setR 9 r1 0 rVal).2 c.qs.2.1) (slotE 0 7) c.p.b :=
          hc.slot hs (i := 7) (by decide)
        tcOk_add (tcOk_add hv5 (tcOk_const (hc.cW (k := 2) (by decide)))
          (by have := hc.hQOk.2.1; omega)) hsb (by have := hc.hQOk.2.1; omega))
      (by decide) (by decide) hc.hQOk.2.2.2.2.2.2 hbud1.2
    exact fun {_} hext => miniStateOk_seq hq2 (miniStateOk_exists_elim fun ok2B =>
      miniStateOk_exists_elim fun cur2 => miniStateOk_exists_elim fun r2 =>
      miniStateOk_exists_elim fun tmp2 =>
      miniStateOk_mono
        (P' := fun s' => c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2)
            (20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M) s' ∧
          r2 < 2 ^ c.p.m ∧ cur2 ≤ cur1 + c.p.m + tvCertStride c.p ∧
          ∀ stored, c.ValidStored stored →
            tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.2.1 c.qs.2.2
              (ok1B && opUsesQ2 c.op) ok1B cur1 = (ok2B, cur2, r2))
        (P := fun s' => (r2 < 2 ^ c.p.m ∧ cur2 ≤ cur1 + c.p.m + tvCertStride c.p ∧
          ∀ stored, c.ValidStored stored →
            tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.2.1 c.qs.2.2
              (ok1B && opUsesQ2 c.op) ok1B cur1 = (ok2B, cur2, r2)) ∧
          c.FI (c.env cur2 (if ok2B then 1 else 0) r1 r2 tmp2)
            (20 + tvAPQMem c.cfg.M + tvAPQMem c.cfg.M) s')
        (fun _ ⟨hf, h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, hf⟩) (fun _ h => h) le_rfl
        (miniStateOk_of_pure fun ⟨hr2, hcur2, hspec2⟩ =>
          tvAP_tail_afterQ c hc hS ok2B cur2 r1 r2 tmp2 hr1 hr2 (by omega) fun stored hst => by
            dsimp only; rw [hspec1 stored hst]
            exact ⟨rfl, hspec2 stored hst⟩)) hext
  intro _ hext
  refine miniStateOk_post (miniStateOk_seq hinit (miniStateOk_seq hq1
    (miniStateOk_exists_elim fun ok1B => miniStateOk_exists_elim fun cur1 =>
      miniStateOk_exists_elim fun r1 => miniStateOk_exists_elim fun tmp1 =>
      miniStateOk_mono
        (P' := fun s' => c.FI (c.env cur1 (if ok1B then 1 else 0) r1 0 tmp1)
            (20 + tvAPQMem c.cfg.M) s' ∧
          r1 < 2 ^ c.p.m ∧ cur1 ≤ c.cur0 + c.p.m + tvCertStride c.p ∧
          ∀ stored, c.ValidStored stored →
            tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
              (opUsesQ1 c.op) true c.cur0 = (ok1B, cur1, r1))
        (P := fun s' => (r1 < 2 ^ c.p.m ∧ cur1 ≤ c.cur0 + c.p.m + tvCertStride c.p ∧
          ∀ stored, c.ValidStored stored →
            tvAPQStep c.cfg.M c.x c.w c.p c.jj stored c.qs.1.1 c.qs.1.2
              (opUsesQ1 c.op) true c.cur0 = (ok1B, cur1, r1)) ∧
          c.FI (c.env cur1 (if ok1B then 1 else 0) r1 0 tmp1)
            (20 + tvAPQMem c.cfg.M) s')
        (fun _ ⟨hf, h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, hf⟩) (fun _ h => h) le_rfl
        (miniStateOk_of_pure fun ⟨hr1, hcur1, hspec1⟩ =>
          hq2Rest ok1B cur1 r1 tmp1 hr1 hcur1 hspec1)))) (fun _ h => h) ?_ hext
  rw [tvAP_tailBodyTime_eq]
  generalize tvAPQTime c.cfg.M = Q; generalize etsrTime c.p.m = E
  generalize tvAPGfMulTime c.p.m = G; omega

theorem tvAP_tail_execOk {lib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hS : TVAuditSpecs lib L cfg dataBits witBits)
    (hW : TVAuditWidth cfg) (m0 : List ℕ) (origArgs : List ℕ) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvAPTailCode L) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVAPMidOk cfg dataBits m0 origArgs s.mem args ∧
          s.mem.length + tvAPTailMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvAPTailMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ TVPatPost cfg dataBits witBits m0 origArgs s'.mem res)
        (fun _ => tvAPTailTime cfg.M) := by
  refine miniExecBlockOk_frameSubBody_mem (lib := lib) (nArgs := 7) (K := 11)
    (fun _ => tvAPTailBodyMem cfg.M) (fun _ => tvAPTailBodyTime cfg.M)
    (body := tvAPTailBody L) (PreMem := TVAPMidOk cfg dataBits m0 origArgs)
    (PostMem := fun _ _ m' res => TVPatPost cfg dataBits witBits m0 origArgs m' res) (by decide)
    (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => by rw [hr]; rfl) ?_
  intro Mut args vs cs fp orig s0 _ _ hfp _ hBound hfr0 hpre
  rcases hpre with ⟨P, jj, tblsPtr, e, cmnPtr, pat, cur0, opPtr, qPtr, xPtr, horig, rfl,
    hP, hv, hjj, hpv, hStLift, hStEx, hOp, hCur, hXOk, hQOk⟩
  intro code hext off ms b rem hcl hrel hlenC hpc ⟨hf, hmm⟩ hcont
  have hmax : s0.mem.length + tvAPTailBodyMem cfg.M ≤ cfg.maxMem := by
    have := hf.2.1.1; generalize tvAPTailBodyMem cfg.M = T at hmm ⊢; omega
  let c : TVAPTailCtx := ⟨cfg, dataBits, witBits, Mut, vs, cs, fp, orig, s0, P, jj, tblsPtr, e,
    cmnPtr, pat, cur0, opPtr, qPtr, xPtr⟩
  have hc : c.Ok := ⟨hfp, hBound, hfr0, hW.2, hP, hv, hjj, hpv, hStEx, hOp, hCur, hXOk, hQOk,
    tvFacts_of_hyp ⟨hW.2, hv⟩, hmax⟩
  rw [tvAPTailEnv_init c] at hf
  exact tvAP_tail_body c hc hS hext hcl hrel hlenC hpc hf fun ms' hpc' ⟨res, hok, hfr, hml, hp⟩ =>
    hcont ms' hpc' ⟨res, hok, hfr, hml, P, jj, tblsPtr, e, cmnPtr, pat, cur0, opPtr, horig,
      fun stored hst hsh => hp stored ⟨hStLift stored hst, hsh⟩⟩

end TailProof

/-! ## Main theorem -/

/-- **Main theorem.** `tvPatStepCode L` computes one pattern step `tvPatRes` on
`[P, jj, tblsPtr, e, cmnPtr, pat, cur, opPtr]`, returning `[ok, cur', bit]`. -/
theorem tvPatStep_execOk {lib : List MiniInstr} {L : TVAuditLib} {cfg : MiniCfg}
    {dataBits witBits : ℕ → Bool} (hS : TVAuditSpecs lib L cfg dataBits witBits)
    (hW : TVAuditWidth cfg) :
    ∀ (Mut : ℕ → Prop) (args vs : List ℕ) (r : ℕ) (cs : List ℕ),
      MiniExecBlockOk lib (tvPatStepCode L) cfg dataBits witBits
        (fun s => MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
          TVPatPre cfg dataBits s.mem args ∧ s.mem.length + tvPatMem cfg.M + 4 ≤ cfg.maxMem)
        (fun s s' => ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
          MemFrame cfg.M (fun _ => False) s s' ∧
          s'.mem.length ≤ s.mem.length + tvPatMem cfg.M ∧
          s'.mem.length + 4 ≤ cfg.maxMem ∧ TVPatPost cfg dataBits witBits s.mem args s'.mem res)
        (fun _ => tvPatTime cfg.M) := by
  intro Mut args vs r cs code hext off ms0 b rem hc hrel hlen hpc hp0 hcont
  let Pre1 : MiniState → Prop := fun s =>
    s = ms0 ∧ MiniMachineOk cfg Mut dataBits witBits s (args ++ vs) (r :: cs) ∧
      TVPatPre cfg dataBits s.mem args ∧ s.mem.length + tvPatMem cfg.M + 4 ≤ cfg.maxMem
  let Mid : MiniState → MiniState → Prop := fun _ s1 =>
    ∃ mid, MiniMachineOk cfg Mut dataBits witBits s1 (mid ++ vs) (r :: cs) ∧
      TVAPMidOk cfg dataBits ms0.mem args s1.mem mid ∧
      MemFrame cfg.M (fun _ => False) ms0 s1 ∧
      s1.mem.length ≤ ms0.mem.length + tvAPHeadMem cfg.M
  let PostOut : MiniState → MiniState → Prop := fun s s' =>
    ∃ res, MiniMachineOk cfg Mut dataBits witBits s' (res ++ vs) (r :: cs) ∧
      MemFrame cfg.M (fun _ => False) s s' ∧
      s'.mem.length ≤ s.mem.length + tvPatMem cfg.M ∧
      s'.mem.length + 4 ≤ cfg.maxMem ∧ TVPatPost cfg dataBits witBits s.mem args s'.mem res
  exact (miniExecBlockOk_seq
    (Pre1 := Pre1)
    (Pre2 := fun s1 => Mid ms0 s1 ∧ s1.mem.length + tvAPTailMem cfg.M + 4 ≤ cfg.maxMem)
    (Post1 := Mid) (Post2 := fun _ s2 => PostOut ms0 s2) (PostSeq := PostOut)
    (B1 := fun _ => tvAPHeadTime cfg.M) (B2 := fun _ => tvAPTailTime cfg.M)
    (BSeq := fun _ => tvPatTime cfg.M)
    (miniExecBlockOk_mono (fun _ ⟨_, a, b, c⟩ => ⟨a, b, by unfold tvPatMem at c; omega⟩)
      (fun _ _ ⟨heq, _⟩ ⟨mid, hok, hfr, hml, _, hmid⟩ => by
        subst heq; exact ⟨mid, hok, hmid, hfr, hml⟩)
      (fun _ _ => le_rfl) (tvAP_head_execOk hS hW Mut args vs r cs))
    (fun {_} he' _ _ _ _ hc' hr' hl' hp' ⟨⟨mid, hok, hmid, hfr01, hml1⟩, hmm⟩ hcont' =>
      tvAP_tail_execOk hS hW ms0.mem args Mut mid vs r cs he' hc' hr' hl' hp' ⟨hok, hmid, hmm⟩
        fun s2 hpc2 ⟨res, hok2, hfr12, hml2, hm4, hp2⟩ =>
          hcont' s2 hpc2 ⟨res, hok2, memFrame_trans hfr01 hfr12 (fun _ _ h => h),
            by unfold tvPatMem; omega, hm4, hp2⟩)
    (fun _ _ ⟨heq, _, _, hmm⟩ ⟨mid, hok, hmid, hfr01, hml1⟩ => by
      subst heq
      exact ⟨⟨mid, hok, hmid, hfr01, hml1⟩, by dsimp only [tvPatMem] at hmm; omega⟩)
    (fun _ _ _ ⟨heq, _⟩ _ hp2 => by subst heq; exact hp2)
    (fun _ _ => by dsimp only [tvPatTime]; omega)
    (fun _ _ _ _ => by dsimp only [tvPatTime]; omega))
    hext hc hrel hlen hpc ⟨rfl, hp0⟩ hcont

end Superlinear.ComputationBridge.TransferAudit
