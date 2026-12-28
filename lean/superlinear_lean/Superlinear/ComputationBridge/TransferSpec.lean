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

public import Superlinear.ComputationBridge.UniversalNPAndDiag

/-!
# Loop-friendly functional specification of `transferVerifies`

This file decomposes the monolithic `T4` audit verifier `transferVerifies`
(`UniversalNPAndDiag.lean`) into small `ℕ`-indexed pieces that later `MiniVM` loop proofs can
target one loop at a time:

* `TVParams` / `tvParams M`: every scalar `let` of `transferVerifies`.
* `tvValid M p`: the `hvalid` side condition (decidable).
* `ℕ`-indexed readers (`tvX`, `tvPay`, `tvReadStageParam`, `tvTrial`, `tvTargetPoly`) and
  hypothesis-free wrappers for the proof-carrying calls (`tvCert`, `tvAddr`).
* Loop step functions over `List.range` instead of `List.finRange`: `tvPadOk`, `tvParamsValid`,
  `tvMode0PayOk`, `tvPatStep` (innermost pattern loop), `tvEntryStep` (table-entry loop),
  `tvStageStep` (stage loop), `tvAudit`, `tvJobStep` / `tvMode1` (Mode-1 job loop + oracle),
  `tvMode0`, and the final conjunction `tvBody`.

The main theorem `transferVerifies_eq_tvBody` states that, for `4 ≤ M` and a witness within
`transferWitBound M`, `transferVerifies M x w` equals `tvBody M x w (tvParams M)` under
`tvValid M (tvParams M)` and `false` otherwise.

Proof strategy: a private-style "mirror" layer (`*F` definitions) reproduces the `finRange`
folds of `transferVerifies` verbatim, so `transferVerifies_eq_tvBodyF` holds by `rfl`; each
mirror piece is then rewritten to its `ℕ`-indexed counterpart by a short lemma built on
`foldl_finRange_eq` / `all_finRange_eq`.
-/

@[expose] public section

namespace Superlinear.ComputationBridge.TransferSpec

open Superlinear.ComputationBridge

/-! ## Generic `finRange` → `range` lemmas -/

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

/-- A `finRange` fold equals a `range` fold whose step agrees on `Fin.val`. -/
theorem foldl_finRange_eq {α : Type} {n : ℕ} (f : α → Fin n → α) (g : α → ℕ → α)
    (hfg : ∀ s i, f s i = g s i.val) (s : α) :
    (List.finRange n).foldl f s = (List.range n).foldl g s := by
  rw [← map_val_finRange, List.foldl_map]
  congr 1
  funext s i
  exact hfg s i

/-- A `finRange` `all` equals a `range` `all` whose predicate agrees on `Fin.val`. -/
theorem all_finRange_eq {n : ℕ} (f : Fin n → Bool) (g : ℕ → Bool)
    (hfg : ∀ i, f i = g i.val) : (List.finRange n).all f = (List.range n).all g := by
  rw [← map_val_finRange, List.all_map]
  congr 1
  funext i
  exact hfg i

/-! ## Parameters -/

/-- Every scalar `let` of `transferVerifies` (plus `irred`, `irredQ`, `jReqBits`,
`coordBits`). -/
structure TVParams where
  n : ℕ
  k : ℕ
  L : ℕ
  m : ℕ
  lQ : ℕ
  cfgBits : ℕ
  lHalf : ℕ
  b : ℕ
  a : ℕ
  J : ℕ
  D : ℕ
  hIdx : ℕ
  wT : ℕ
  wH : ℕ
  tblEntries : ℕ
  jBlkBits : ℕ
  tPosBits : ℕ
  rPrefLen : ℕ
  logQ : ℕ
  Q : ℕ
  T : ℕ
  densBits : ℕ
  trialBits : ℕ
  recBits : ℕ
  irred : ℕ
  irredQ : ℕ
  jReqBits : ℕ
  coordBits : ℕ

/-- The parameters of `transferVerifies M`, mirroring its `let`s exactly. -/
def tvParams (M : ℕ) : TVParams :=
  let n := M / 2
  let k := natRoot200 M
  let L := Nat.clog 2 (M + 2)
  let m := 40 * L
  let lQ := Nat.clog 2 (k + 2)
  let cfgBits := 1 + 4 * lQ + 2 * (k + 1) + (k + 1)
  let lHalf := 2 * k + 3 * cfgBits
  let b := 2 * lHalf
  let a := (b + 1) * m
  let J := (t5Schedule k).length
  let D := (M + 2) ^ 2
  let hIdx := Nat.clog 2 (2 + a + D + 2)
  let wT := 32 * L
  let wH := 2 * m + 1
  let tblEntries := (D + 1) * (wT + wH)
  let jBlkBits := Nat.clog 2 (D + 2)
  let tPosBits := Nat.clog 2 (wT + wH + 2)
  let rPrefLen := wT + wH
  let logQ := max (Nat.clog 2 (a + 2)) ((Nat.clog 2 (tblEntries + 2) + 30) / 31)
  let Q := 2 ^ logQ
  let T := a + Nat.clog 2 (J + 1) + 2
  let densBits := Nat.clog 2 (128 * M * M * M * M + 2)
  let trialBits := (2 * b + 2) * m
  let recBits := jBlkBits + tPosBits + 1 + rPrefLen + a * Q + densBits + T * trialBits
  { n, k, L, m, lQ, cfgBits, lHalf, b, a, J, D, hIdx, wT, wH, tblEntries, jBlkBits, tPosBits,
    rPrefLen, logQ, Q, T, densBits, trialBits, recBits, irred := findIrredF2 m,
    irredQ := findIrredF2 logQ, jReqBits := Nat.clog 2 (J + 2),
    coordBits := Nat.clog 2 (m + 2) }

/-- The `hvalid` side condition of `transferVerifies`. -/
def tvValid (M : ℕ) (p : TVParams) : Prop :=
  1 + p.n + p.J * p.recBits ≤ M ∧ 1 ≤ p.m ∧ 1 ≤ p.J ∧ 1 ≤ p.b ∧ 1 ≤ p.n ∧
    p.a = (p.b + 1) * p.m

instance instDecidableTvValid (M : ℕ) (p : TVParams) : Decidable (tvValid M p) :=
  inferInstanceAs (Decidable (1 + p.n + p.J * p.recBits ≤ M ∧ 1 ≤ p.m ∧ 1 ≤ p.J ∧ 1 ≤ p.b ∧
    1 ≤ p.n ∧ p.a = (p.b + 1) * p.m))

theorem tvValid.pay {M : ℕ} {p : TVParams} (h : tvValid M p) : 1 + p.n ≤ M := by
  unfold tvValid at h
  omega

theorem tvValid.pos {M : ℕ} {p : TVParams} (h : tvValid M p) : 0 < M := by
  unfold tvValid at h
  omega

theorem tvValid.payM {M : ℕ} (h : tvValid M (tvParams M)) : 1 + M / 2 ≤ M :=
  h.pay

theorem tvValid.ha {M : ℕ} {p : TVParams} (h : tvValid M p) : p.a = (p.b + 1) * p.m :=
  h.2.2.2.2.2

/-! ## `ℕ`-indexed readers -/

/-- `ℕ`-indexed read of a `Fin n`-indexed bit vector (`false` out of range). -/
def tvX {n : ℕ} (f : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then f ⟨i, h⟩ else false

theorem tvX_mk {n : ℕ} (f : Fin n → Bool) {i : ℕ} (h : i < n) : tvX f i = f ⟨i, h⟩ :=
  dif_pos h

theorem tvX_val {n : ℕ} (f : Fin n → Bool) (i : Fin n) : tvX f i.val = f i :=
  dif_pos i.isLt

/-- Witness bit stream `wf`. -/
def tvWf (w : List Bool) : ℕ → Bool := fun idx => w.getD idx false

/-- Payload `pay j = x (1 + j)`, read via `tvX` (no validity proof needed). -/
def tvPay (M : ℕ) (x : Fin M → Bool) : Fin (M / 2) → Bool := fun j => tvX x (1 + j.val)

/-- Start offset of stage record `j`. -/
def tvRecBase (p : TVParams) (j : ℕ) : ℕ := 1 + p.n + j * p.recBits

/-- Offset of the `cBit` of stage record `j`. -/
def tvCOff (p : TVParams) (j : ℕ) : ℕ := tvRecBase p j + p.jBlkBits + p.tPosBits

/-- Offset of the `arrExt` block of stage record `j`. -/
def tvA0 (p : TVParams) (j : ℕ) : ℕ := tvCOff p j + 1 + p.rPrefLen

/-- Offset of the `densInt` field of stage record `j`. -/
def tvD0 (p : TVParams) (j : ℕ) : ℕ := tvA0 p j + p.a * p.Q

/-- Offset of the trial block of stage record `j`. -/
def tvT0 (p : TVParams) (j : ℕ) : ℕ := tvD0 p j + p.densBits

/-- Trial `t` of stage record `j`: `(aV, zV, v1V, pzV)`. -/
def tvTrial (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j t : ℕ) :
    ℕ × (Fin p.b → ℕ) × (Fin p.b → ℕ) × ℕ :=
  let off := tvT0 p j + t * p.trialBits
  (readFinBE x p.m off, fun idx => readFinBE x p.m (off + p.m + idx.val * p.m),
    fun idx => readFinBE x p.m (off + (p.b + 1) * p.m + idx.val * p.m),
    readFinBE x p.m (off + (2 * p.b + 1) * p.m))

/-- `ℕ`-indexed stage-parameter reader (`readStageParam` of `transferVerifies`). -/
def tvReadStageParam (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j : ℕ) :
    StageAuditParam p.D p.a p.wT p.wH p.Q p.T p.b where
  jBlk := readFinBE x p.jBlkBits (tvRecBase p j)
  tPos := readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits)
  cBit := tvX x (tvCOff p j)
  rPref := fun q => tvX x (tvCOff p j + 1 + q.val)
  arrExt := fun r col => tvX x (tvA0 p j + (r.val * p.Q + col.val))
  densInt := readFinBE x p.densBits (tvD0 p j)
  trials := fun t => tvTrial M x p j t.val

/-- Target polynomial `jBlk * (wT + wH) + tPos` of stage `j`. -/
def tvTargetPoly (M : ℕ) (x : Fin M → Bool) (p : TVParams) (j : ℕ) : ℕ :=
  readFinBE x p.jBlkBits (tvRecBase p j) * (p.wT + p.wH) +
    readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits)

/-- Type of the `T3` certificate checker oracle. -/
abbrev TVCert (p : TVParams) : Type :=
  StageAuditParam p.D p.a p.wT p.wH p.Q p.T p.b → Array (Array Bool) → (ℕ → Bool) → ℕ →
    (Fin p.b → ℕ) → ℕ → Bool × ℕ

/-- Hypothesis-free `checkT3MajorityCert` (returns `(false, 0)` if `a ≠ (b + 1) * m`). -/
def tvCert (M : ℕ) (p : TVParams) : TVCert p := fun prm tbl wf off xPt rep =>
  if ha : p.a = (p.b + 1) * p.m then
    checkT3MajorityCert p.irred p.m p.irredQ p.logQ M (2 * p.b) p.hIdx ha prm tbl wf off xPt rep
  else (false, 0)

/-- Type of the sample-address builder (array, polynomial code) ↦ address bits. -/
abbrev TVAddr (p : TVParams) : Type :=
  (Fin p.a → Fin p.Q → Bool) → ℕ → Fin ((p.b + 1) * p.m) → Bool

/-- Hypothesis-free cast of `evalT2SampleAddr` to `Fin ((b + 1) * m)`. -/
def tvAddr (p : TVParams) : TVAddr p := fun arr e idx =>
  if h : idx.val < p.a then evalT2SampleAddr p.irredQ p.logQ e arr ⟨idx.val, h⟩ else false

/-- Pattern-modified sample array `arrPat` for polynomial `e`, common rows `cmn`, mask `pat`. -/
def tvArrPat (p : TVParams) (arr : Fin p.a → Fin p.Q → Bool) (cmn : List (Fin p.a))
    (e pat : ℕ) : Fin p.a → Fin p.Q → Bool := fun r col =>
  match cmn.idxOf? r with
  | none => arr r col
  | some idx =>
    if col.val = evalDeg30Addr p.irredQ p.logQ e r.val then pat.testBit idx else arr r col

/-! ## Loop steps (generic in the certificate / address oracles) -/

/-- Innermost pattern-loop step (generic in `cert`, `addrC`). -/
def tvPatStepG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool))) (e : ℕ)
    (cmn : List (Fin p.a)) (pst : Bool × ℕ × Array Bool) (pat : ℕ) : Bool × ℕ × Array Bool :=
  if !pst.1 then pst
  else
    let op := (t5Schedule p.k).getD jj (T5StageOp.constBool false)
    let cur := pst.2.1
    let (xPt, uVal) := unpackFieldQuery p.m p.b
      (addrC (tvArrPat p (tvReadStageParam M x p jj).arrExt cmn e pat) e)
    let ((j1, qPt1), (j2, qPt2)) := t5StageQueries p.b op xPt
    let (ok1, cur1, r1) :=
      if opUsesQ1 op then
        if _hj1 : j1 < jj then
          let qRep1 := readFieldElem p.m (tvWf w) cur
          let (c1Ok, d1) := cert (tvReadStageParam M x p j1) (stored.getD j1 #[]) (tvWf w)
            (cur + p.m) qPt1 qRep1
          (c1Ok, cur + p.m + d1, qRep1)
        else (false, cur, 0)
      else (true, cur, 0)
    let (ok2, cur2, r2) :=
      if ok1 && opUsesQ2 op then
        if _hj2 : j2 < jj then
          let qRep2 := readFieldElem p.m (tvWf w) cur1
          let (c2Ok, d2) := cert (tvReadStageParam M x p j2) (stored.getD j2 #[]) (tvWf w)
            (cur1 + p.m) qPt2 qRep2
          (c2Ok, cur1 + p.m + d2, qRep2)
        else (false, cur1, 0)
      else (ok1, cur1, 0)
    let val := evalT5StageRule p.irred p.m p.b op xPt r1 r2
    (ok2, cur2, pst.2.2.push (gfLambda (gfMul p.irred p.m uVal val)))

/-- Pattern loop over `List.range (2 ^ |cmn|)`. -/
def tvPatFoldG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool))) (e : ℕ)
    (cmn : List (Fin p.a)) (cur0 : ℕ) : Bool × ℕ × Array Bool :=
  (List.range (2 ^ cmn.length)).foldl (tvPatStepG M x w p cert addrC jj stored e cmn)
    (true, cur0, Array.mkEmpty (2 ^ cmn.length))

/-- Finish a table entry: push the pattern table. -/
def tvEntryFin (est : Bool × ℕ × Array (Array Bool)) (r : Bool × ℕ × Array Bool) :
    Bool × ℕ × Array (Array Bool) :=
  let (entOk, patCur, patArr) := r
  (entOk, patCur, est.2.2.push patArr)

/-- Table-entry loop step (generic in `cert`, `addrC`). -/
def tvEntryStepG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool)))
    (est : Bool × ℕ × Array (Array Bool)) (e : ℕ) : Bool × ℕ × Array (Array Bool) :=
  if !est.1 then est
  else
    let cmn := findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)
    if cmn.length > 30 then (false, est.2.1, est.2.2)
    else tvEntryFin est (tvPatFoldG M x w p cert addrC jj stored e cmn est.2.1)

/-- Table-entry loop over `List.range tblEntries` for stage `jj`. -/
def tvEntryFoldG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (st : Bool × ℕ × Array (Array (Array Bool))) :
    Bool × ℕ × Array (Array Bool) :=
  (List.range p.tblEntries).foldl (tvEntryStepG M x w p cert addrC jj st.2.2)
    (true, st.2.1, Array.mkEmpty p.tblEntries)

/-- Finish a stage: push the stage table. -/
def tvStageFin (st : Bool × ℕ × Array (Array (Array Bool)))
    (r : Bool × ℕ × Array (Array Bool)) : Bool × ℕ × Array (Array (Array Bool)) :=
  let (stageOk, cur', curTbl) := r
  (stageOk, cur', st.2.2.push curTbl)

/-- Stage loop step (generic in `cert`, `addrC`). -/
def tvStageStepG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (st : Bool × ℕ × Array (Array (Array Bool))) (j : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  if !st.1 then st else tvStageFin st (tvEntryFoldG M x w p cert addrC (min j (p.J - 1)) st)

/-- Stage loop over `List.range (stop + 1)`. -/
def tvAuditG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (stop : ℕ) : Bool × ℕ × Array (Array (Array Bool)) :=
  (List.range (stop + 1)).foldl (tvStageStepG M x w p cert addrC)
    (true, 0, Array.mkEmpty (stop + 1))

/-- Mode-1 job loop step (generic in `cert`). -/
def tvJobStepG (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (stored : Array (Array (Array Bool))) {k : ℕ} (acc : Bool × ℕ × List ((Fin k → Bool) × Bool))
    (jb : Fin k → Bool) : Bool × ℕ × List ((Fin k → Bool) × Bool) :=
  if !acc.1 then acc
  else
    let xJob : Fin p.b → ℕ := fun idx =>
      if hidx : idx.val < k then (if jb ⟨idx.val, hidx⟩ then 1 else 0) else 0
    let cur := acc.2.1
    let rep := readFieldElem p.m (tvWf w) cur
    let (cOk, d) := cert (tvReadStageParam M x p (p.J - 1)) (stored.getD (p.J - 1) #[])
      (tvWf w) (cur + p.m) xJob rep
    (cOk, cur + p.m + d, acc.2.2 ++ [(jb, gfLambda rep)])

/-- Look up the certified answer for a job in `jobCerts` under predicate `pr`. -/
def tvCertLookup {k : ℕ} (jobCerts : List ((Fin k → Bool) × Bool))
    (pr : (Fin k → Bool) × Bool → Bool) : Bool :=
  match jobCerts.find? pr with
  | some (_, ans) => ans
  | none => false

/-- Job-pattern comparison step `q idx == jb idx` (`ℕ`-indexed). -/
def tvPatMatch {k k' : ℕ} (q : Fin k → Bool) (jb : Fin k' → Bool) (idx : ℕ) : Bool :=
  decide (tvX q idx == tvX jb idx)

/-- `ℕ`-indexed `qOracle` built from the Mode-1 job certificates. -/
def tvQOracle {k : ℕ} (jobCerts : List ((Fin k → Bool) × Bool)) :
    (k' : ℕ) → (Fin k' → Bool) → Bool := fun k' jb =>
  if k' = k then tvCertLookup jobCerts (fun q => (List.range k).all (tvPatMatch q.1 jb))
  else false

/-- Mode-1 branch (generic in `cert`, `pay`, `oracle`). -/
def tvMode1G (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (pay : Fin (M / 2) → Bool)
    (oracle : List ((Fin (natRoot200 M) → Bool) × Bool) → (k' : ℕ) → (Fin k' → Bool) → Bool)
    (wCursor : ℕ) (stored : Array (Array (Array Bool))) : Bool × ℕ :=
  let (jobsOk, wEnd, jobCerts) :=
    (extractDiagJobs M pay).foldl (tvJobStepG M x w p cert stored) (true, wCursor, [])
  (jobsOk && diagHWithOracle (oracle jobCerts) M pay, wEnd)

/-- Mode-0 branch (generic in `cert`, `pay`, `payOk`). -/
def tvMode0G (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (pay : Fin (M / 2) → Bool) (payOk : Bool) (wCursor : ℕ)
    (stored : Array (Array (Array Bool))) : Bool × ℕ :=
  let jReq := readFinBE pay p.jReqBits 0
  if _hjReq : jReq < p.J then
    let rep := readFieldElem p.m (tvWf w) wCursor
    let xReq : Fin p.b → ℕ := fun idx =>
      readFinBE pay p.m (p.jReqBits + p.coordBits + idx.val * p.m)
    let (cOk, d) := cert (tvReadStageParam M x p jReq) (stored.getD jReq #[]) (tvWf w)
      (wCursor + p.m) xReq rep
    (payOk && cOk && rep.testBit (readFinBE pay p.coordBits p.jReqBits), wCursor + p.m + d)
  else (false, wCursor)

/-! ## The `ℕ`-indexed specification -/

/-- Padding check over `List.range M`. -/
def tvPadOk (M : ℕ) (x : Fin M → Bool) (p : TVParams) : Bool :=
  (List.range M).all fun idx =>
    if 1 + p.n + p.J * p.recBits ≤ idx then !tvX x idx else true

/-- Stage-parameter validity over `List.range J` / `List.range T`. -/
def tvParamsValid (M : ℕ) (x : Fin M → Bool) (p : TVParams) : Bool :=
  (List.range p.J).all fun j =>
    decide (readFinBE x p.jBlkBits (tvRecBase p j) < p.D + 1 ∧
        readFinBE x p.tPosBits (tvRecBase p j + p.jBlkBits) < p.wT + p.wH) &&
      (List.range p.T).all fun t => decide ((tvTrial M x p j t).1 ≠ 0)

/-- Mode-0 payload check over `List.range n`. -/
def tvMode0PayOk (M : ℕ) (x : Fin M → Bool) (p : TVParams) : Bool :=
  decide (readFinBE (tvPay M x) p.jReqBits 0 < p.J ∧
      readFinBE (tvPay M x) p.coordBits p.jReqBits < p.m ∧
      p.jReqBits + p.coordBits + p.b * p.m ≤ p.n) &&
    (List.range p.n).all fun idx =>
      if p.jReqBits + p.coordBits + p.b * p.m ≤ idx then !tvX x (1 + idx) else true

/-- Innermost pattern-loop step. -/
def tvPatStep (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) :
    ℕ → Array (Array (Array Bool)) → ℕ → List (Fin p.a) → Bool × ℕ × Array Bool → ℕ →
      Bool × ℕ × Array Bool :=
  tvPatStepG M x w p (tvCert M p) (tvAddr p)

/-- Table-entry loop step. -/
def tvEntryStep (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) :
    ℕ → Array (Array (Array Bool)) → Bool × ℕ × Array (Array Bool) → ℕ →
      Bool × ℕ × Array (Array Bool) :=
  tvEntryStepG M x w p (tvCert M p) (tvAddr p)

/-- Stage loop step. -/
def tvStageStep (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) :
    Bool × ℕ × Array (Array (Array Bool)) → ℕ → Bool × ℕ × Array (Array (Array Bool)) :=
  tvStageStepG M x w p (tvCert M p) (tvAddr p)

/-- Stage audit: returns `(auditOk, wCursor, storedTbls)`. -/
def tvAudit (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (stop : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  tvAuditG M x w p (tvCert M p) (tvAddr p) stop

/-- Mode-1 job loop step. -/
def tvJobStep (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (stored : Array (Array (Array Bool))) {k : ℕ} :
    Bool × ℕ × List ((Fin k → Bool) × Bool) → (Fin k → Bool) →
      Bool × ℕ × List ((Fin k → Bool) × Bool) :=
  tvJobStepG M x w p (tvCert M p) stored

/-- Mode-1 branch: job loop, `qOracle`, `diagHWithOracle`. -/
def tvMode1 (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (wCursor : ℕ)
    (stored : Array (Array (Array Bool))) : Bool × ℕ :=
  tvMode1G M x w p (tvCert M p) (tvPay M x) tvQOracle wCursor stored

/-- Mode-0 branch. -/
def tvMode0 (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (wCursor : ℕ)
    (stored : Array (Array (Array Bool))) : Bool × ℕ :=
  tvMode0G M x w p (tvCert M p) (tvPay M x) (tvMode0PayOk M x p) wCursor stored

/-- The body of `transferVerifies` (under `hvalid`) as a total `ℕ`-indexed function. -/
def tvBody (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) : Bool :=
  let mode := tvX x 0
  let jReq := readFinBE (tvPay M x) p.jReqBits 0
  let stopStage := if mode then p.J - 1 else min (p.J - 1) jReq
  let (auditOk, wCursor, storedTbls) := tvAudit M x w p stopStage
  let (modeOk, endCursor) :=
    if mode then tvMode1 M x w p wCursor storedTbls else tvMode0 M x w p wCursor storedTbls
  tvPadOk M x p && tvParamsValid M x p && auditOk && modeOk &&
    decide (endCursor ≤ w.length ∧ endCursor ≤ transferTimeBound M)

/-! ### Unfolding equations of the concrete steps -/

theorem tvPatStep_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) :
    tvPatStep M x w p = tvPatStepG M x w p (tvCert M p) (tvAddr p) := rfl

theorem tvEntryStep_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (jj : ℕ)
    (stored : Array (Array (Array Bool))) (est : Bool × ℕ × Array (Array Bool)) (e : ℕ) :
    tvEntryStep M x w p jj stored est e =
      if !est.1 then est
      else
        let cmn := findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)
        if cmn.length > 30 then (false, est.2.1, est.2.2)
        else tvEntryFin est ((List.range (2 ^ cmn.length)).foldl
          (tvPatStep M x w p jj stored e cmn) (true, est.2.1, Array.mkEmpty (2 ^ cmn.length))) :=
  rfl

theorem tvStageStep_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (st : Bool × ℕ × Array (Array (Array Bool))) (j : ℕ) :
    tvStageStep M x w p st j =
      if !st.1 then st
      else tvStageFin st ((List.range p.tblEntries).foldl
        (tvEntryStep M x w p (min j (p.J - 1)) st.2.2)
        (true, st.2.1, Array.mkEmpty p.tblEntries)) :=
  rfl

theorem tvAudit_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (stop : ℕ) :
    tvAudit M x w p stop =
      (List.range (stop + 1)).foldl (tvStageStep M x w p) (true, 0, Array.mkEmpty (stop + 1)) :=
  rfl

theorem tvMode1_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (wCursor : ℕ)
    (stored : Array (Array (Array Bool))) :
    tvMode1 M x w p wCursor stored =
      let (jobsOk, wEnd, jobCerts) :=
        (extractDiagJobs M (tvPay M x)).foldl (tvJobStep M x w p stored) (true, wCursor, [])
      (jobsOk && diagHWithOracle (tvQOracle jobCerts) M (tvPay M x), wEnd) :=
  rfl

/-! ## Mirror layer (`finRange` folds, verbatim from `transferVerifies`) -/

/-- Mirror of `pay` (needs the validity bound). -/
def tvPayF (M : ℕ) (x : Fin M → Bool) (_h : 1 + M / 2 ≤ M) : Fin (M / 2) → Bool :=
  fun j => x ⟨1 + j.val, by omega⟩

/-- Mirror of `checkT3MajorityCert ... hvalid.2.2.2.2.2`. -/
def tvCertF (M : ℕ) (p : TVParams) (ha : p.a = (p.b + 1) * p.m) : TVCert p :=
  checkT3MajorityCert p.irred p.m p.irredQ p.logQ M (2 * p.b) p.hIdx ha

/-- Mirror of `addrCast`. -/
def tvAddrF (p : TVParams) (ha : p.a = (p.b + 1) * p.m) : TVAddr p := fun arr e idx =>
  evalT2SampleAddr p.irredQ p.logQ e arr ⟨idx.val, by rw [ha]; exact idx.isLt⟩

/-- Mirror pattern loop (`finRange`). -/
def tvPatFoldF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool))) (e : ℕ)
    (cmn : List (Fin p.a)) (cur0 : ℕ) : Bool × ℕ × Array Bool :=
  (List.finRange (2 ^ cmn.length)).foldl
    (fun pst pat => tvPatStepG M x w p cert addrC jj stored e cmn pst pat.val)
    (true, cur0, Array.mkEmpty (2 ^ cmn.length))

/-- Mirror entry step. -/
def tvEntryStepF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool)))
    (est : Bool × ℕ × Array (Array Bool)) (e : ℕ) : Bool × ℕ × Array (Array Bool) :=
  if !est.1 then est
  else
    let cmn := findCommonRows p.irredQ p.logQ p.a e (tvTargetPoly M x p jj)
    if cmn.length > 30 then (false, est.2.1, est.2.2)
    else tvEntryFin est (tvPatFoldF M x w p cert addrC jj stored e cmn est.2.1)

/-- Mirror entry loop (`finRange`). -/
def tvEntryFoldF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (jj : ℕ) (st : Bool × ℕ × Array (Array (Array Bool))) :
    Bool × ℕ × Array (Array Bool) :=
  (List.finRange p.tblEntries).foldl
    (fun est e => tvEntryStepF M x w p cert addrC jj st.2.2 est e.val)
    (true, st.2.1, Array.mkEmpty p.tblEntries)

/-- Mirror stage step. -/
def tvStageStepF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (st : Bool × ℕ × Array (Array (Array Bool))) (j : ℕ) :
    Bool × ℕ × Array (Array (Array Bool)) :=
  if !st.1 then st else tvStageFin st (tvEntryFoldF M x w p cert addrC (min j (p.J - 1)) st)

/-- Mirror stage loop (`finRange`). -/
def tvAuditF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams) (cert : TVCert p)
    (addrC : TVAddr p) (stop : ℕ) : Bool × ℕ × Array (Array (Array Bool)) :=
  (List.finRange (stop + 1)).foldl (fun st j => tvStageStepF M x w p cert addrC st j.val)
    (true, 0, Array.mkEmpty (stop + 1))

/-- Mirror `qOracle` (`finRange`). -/
def tvQOracleF {k : ℕ} (jobCerts : List ((Fin k → Bool) × Bool)) :
    (k' : ℕ) → (Fin k' → Bool) → Bool := fun k' jb =>
  if hk : k' = k then
    tvCertLookup jobCerts (fun q =>
      (List.finRange k).all fun idx => decide (q.1 idx == jb ⟨idx.val, by omega⟩))
  else false

/-- Mirror padding check (`finRange`). -/
def tvPadOkF (M : ℕ) (x : Fin M → Bool) (p : TVParams) : Bool :=
  (List.finRange M).all fun idx => if 1 + p.n + p.J * p.recBits ≤ idx.val then !x idx else true

/-- Mirror stage-parameter validity (`finRange`). -/
def tvParamsValidF (M : ℕ) (x : Fin M → Bool) (p : TVParams) : Bool :=
  (List.finRange p.J).all fun j =>
    let prm := tvReadStageParam M x p j.val
    decide (prm.jBlk < p.D + 1 ∧ prm.tPos < p.wT + p.wH) &&
      (List.finRange p.T).all fun t => decide ((prm.trials t).1 ≠ 0)

/-- Mirror Mode-0 payload check (`finRange`). -/
def tvMode0PayOkF (p : TVParams) {n : ℕ} (pay : Fin n → Bool) : Bool :=
  decide (readFinBE pay p.jReqBits 0 < p.J ∧ readFinBE pay p.coordBits p.jReqBits < p.m ∧
      p.jReqBits + p.coordBits + p.b * p.m ≤ n) &&
    (List.finRange n).all fun idx =>
      if p.jReqBits + p.coordBits + p.b * p.m ≤ idx.val then !pay idx else true

/-- Mirror body of `transferVerifies` under `hvalid`. -/
def tvBodyF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (h : tvValid M (tvParams M)) : Bool :=
  let (auditOk, wCursor, storedTbls) :=
    tvAuditF M x w (tvParams M) (tvCertF M (tvParams M) h.ha) (tvAddrF (tvParams M) h.ha)
      (if x ⟨0, h.pos⟩ then (tvParams M).J - 1
       else min ((tvParams M).J - 1)
        (readFinBE (tvPayF M x h.payM) (tvParams M).jReqBits 0))
  let (modeOk, endCursor) :=
    if x ⟨0, h.pos⟩ then
      tvMode1G M x w (tvParams M) (tvCertF M (tvParams M) h.ha) (tvPayF M x h.payM) tvQOracleF
        wCursor storedTbls
    else
      tvMode0G M x w (tvParams M) (tvCertF M (tvParams M) h.ha) (tvPayF M x h.payM)
        (tvMode0PayOkF (tvParams M) (tvPayF M x h.payM)) wCursor storedTbls
  tvPadOkF M x (tvParams M) && tvParamsValidF M x (tvParams M) && auditOk && modeOk &&
    decide (endCursor ≤ w.length ∧ endCursor ≤ transferTimeBound M)

/-! ## Mirror ↔ `ℕ`-indexed equations -/

theorem tvPayF_eq (M : ℕ) (x : Fin M → Bool) (h : 1 + M / 2 ≤ M) :
    tvPayF M x h = tvPay M x := by
  funext j
  exact (tvX_mk x _).symm

theorem tvModeF_eq {M : ℕ} (x : Fin M → Bool) (h : 0 < M) : x ⟨0, h⟩ = tvX x 0 :=
  (tvX_mk x h).symm

theorem tvCertF_eq (M : ℕ) (p : TVParams) (ha : p.a = (p.b + 1) * p.m) :
    tvCertF M p ha = tvCert M p := by
  funext prm tbl wf off xPt rep
  simp only [tvCertF, tvCert, dif_pos ha]

theorem tvAddrF_eq (p : TVParams) (ha : p.a = (p.b + 1) * p.m) : tvAddrF p ha = tvAddr p := by
  funext arr e idx
  have hidx : idx.val < p.a := by rw [ha]; exact idx.isLt
  simp only [tvAddrF, tvAddr, dif_pos hidx]

theorem tvPatFoldF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cert : TVCert p) (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool)))
    (e : ℕ) (cmn : List (Fin p.a)) (cur0 : ℕ) :
    tvPatFoldF M x w p cert addrC jj stored e cmn cur0 =
      tvPatFoldG M x w p cert addrC jj stored e cmn cur0 :=
  foldl_finRange_eq _ _ (fun _ _ => rfl) _

theorem tvEntryStepF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cert : TVCert p) (addrC : TVAddr p) (jj : ℕ) (stored : Array (Array (Array Bool))) :
    tvEntryStepF M x w p cert addrC jj stored = tvEntryStepG M x w p cert addrC jj stored := by
  funext est e
  simp only [tvEntryStepF, tvEntryStepG, tvPatFoldF_eq]

theorem tvEntryFoldF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cert : TVCert p) (addrC : TVAddr p) (jj : ℕ) (st : Bool × ℕ × Array (Array (Array Bool))) :
    tvEntryFoldF M x w p cert addrC jj st = tvEntryFoldG M x w p cert addrC jj st := by
  unfold tvEntryFoldF tvEntryFoldG
  rw [tvEntryStepF_eq]
  exact foldl_finRange_eq _ _ (fun _ _ => rfl) _

theorem tvStageStepF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cert : TVCert p) (addrC : TVAddr p) :
    tvStageStepF M x w p cert addrC = tvStageStepG M x w p cert addrC := by
  funext st j
  simp only [tvStageStepF, tvStageStepG, tvEntryFoldF_eq]

theorem tvAuditF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (p : TVParams)
    (cert : TVCert p) (addrC : TVAddr p) (stop : ℕ) :
    tvAuditF M x w p cert addrC stop = tvAuditG M x w p cert addrC stop := by
  unfold tvAuditF tvAuditG
  rw [tvStageStepF_eq]
  exact foldl_finRange_eq _ _ (fun _ _ => rfl) _

theorem tvQOracleF_eq {k : ℕ} :
    (tvQOracleF : List ((Fin k → Bool) × Bool) → (k' : ℕ) → (Fin k' → Bool) → Bool) =
      tvQOracle := by
  funext jobCerts k' jb
  unfold tvQOracleF tvQOracle
  by_cases hk : k' = k
  · subst hk
    rw [dif_pos rfl, if_pos rfl]
    congr 1
    funext q
    refine all_finRange_eq _ _ fun i => ?_
    simp only [tvPatMatch, tvX_val]
  · rw [dif_neg hk, if_neg hk]

theorem tvPadOkF_eq (M : ℕ) (x : Fin M → Bool) (p : TVParams) :
    tvPadOkF M x p = tvPadOk M x p :=
  all_finRange_eq _ _ fun i => by simp only [tvX_val]

theorem tvParamsValidF_eq (M : ℕ) (x : Fin M → Bool) (p : TVParams) :
    tvParamsValidF M x p = tvParamsValid M x p := by
  refine all_finRange_eq _ _ fun j => ?_
  dsimp only
  congr 1
  exact all_finRange_eq _ _ fun _ => rfl

theorem tvMode0PayOkF_eq (M : ℕ) (x : Fin M → Bool) :
    tvMode0PayOkF (tvParams M) (tvPay M x) = tvMode0PayOk M x (tvParams M) := by
  unfold tvMode0PayOkF tvMode0PayOk
  congr 1
  exact all_finRange_eq _ _ fun _ => rfl

theorem tvBodyF_eq (M : ℕ) (x : Fin M → Bool) (w : List Bool) (h : tvValid M (tvParams M)) :
    tvBodyF M x w h = tvBody M x w (tvParams M) := by
  unfold tvBodyF tvBody tvAudit tvMode1 tvMode0
  rw [tvModeF_eq x h.pos, tvPayF_eq, tvCertF_eq, tvAddrF_eq, tvQOracleF_eq, tvMode0PayOkF_eq,
    tvPadOkF_eq, tvParamsValidF_eq, tvAuditF_eq]

/-! ## Main theorem

Leaf functions are made locally irreducible so that the elaborator's definitional-equality check
in `transferVerifies_eq_tvBodyF` stays structural (no symbolic evaluation of folds,
`natRoot200`, `Nat.clog`, ...). -/

section RflStep

attribute [local irreducible] List.foldl List.finRange List.range natRoot200 Nat.clog t5Schedule
  findIrredF2 checkT3MajorityCert findCommonRows extractDiagJobs diagHWithOracle
  unpackFieldQuery t5StageQueries evalT5StageRule readFieldElem readFinBE List.idxOf?
  evalT2SampleAddr evalDeg30Addr opUsesQ1 opUsesQ2 List.getD gfMul gfLambda Nat.testBit
  List.find? List.all Array.push Array.mkEmpty

/-- `transferVerifies` unfolds (by `rfl`) to the mirror body. -/
theorem transferVerifies_eq_tvBodyF (M : ℕ) (x : Fin M → Bool) (w : List Bool) (hM : 4 ≤ M)
    (hw : w.length ≤ transferWitBound M) :
    transferVerifies M x w = if h : tvValid M (tvParams M) then tvBodyF M x w h else false := by
  rw [transferVerifies, dif_neg (show ¬ M < 4 by omega),
    dif_neg (show ¬ w.length > transferWitBound M by omega)]
  rfl

end RflStep

/-- **Main theorem.** `transferVerifies` equals the `ℕ`-indexed loop specification `tvBody`
under the validity condition `tvValid`, and `false` otherwise. -/
theorem transferVerifies_eq_tvBody (M : ℕ) (x : Fin M → Bool) (w : List Bool) (hM : 4 ≤ M)
    (hw : w.length ≤ transferWitBound M) :
    transferVerifies M x w =
      (if tvValid M (tvParams M) then tvBody M x w (tvParams M) else false) := by
  rw [transferVerifies_eq_tvBodyF M x w hM hw]
  by_cases h : tvValid M (tvParams M)
  · rw [dif_pos h, if_pos h, tvBodyF_eq]
  · rw [dif_neg h, if_neg h]

end Superlinear.ComputationBridge.TransferSpec
