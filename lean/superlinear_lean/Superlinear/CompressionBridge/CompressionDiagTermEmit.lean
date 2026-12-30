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
public import Superlinear.CompressionBridge.CompressionDiagBridgeSched

/-!
# Compression-to-Diag Terminal Choice Validation, `xIn` Packing, and Job Emission

Defines `hTermEmit` and proves its slot/constant bounds, good-case `evalMemStmt` correctness
(`evalMemStmt_hTermEmit`), and bad-case `evalRStmt` rejection (`evalRStmt_hTermEmit_reject`):
1. Prefix-sum arc widths of the terminal `SymGraphMem` into `[hp0, hp0 + numA)` and compute total
   terminal choice-bit count `T = ∑ e : Fin numA, b (cA e)`.
2. Validate `T < (ce - cp) + 1` (i.e. `cp + T ≤ ce`) and verify all trailing choice bits in
   `[cp + T, ce)` are `0`, rejecting in `evalRStmt` otherwise.
3. Initialize the constant `emitRegs` slots (`[100, 150)`), reading `tblDc0` from `dvTblDc0` and
   `lib0` from `dvLibOff` so `hTermEmit` does not depend on `tblDc0`.
4. Loop `posIdx = 0 .. numPos - 1`, pack `xIn` at `x0 = hp0 + numA` (outgoing slots then incoming
   slots), load the position's `ops` row, and invoke `mEmitSymProgJobTight emitRegs` with reusable
   job buffer `jb0 = x0 + numIn`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section TermEmit

/-! ### 1. Pure helpers: `canonArcEquivAny`, `bridgeSymJobBits`, and `packJobs` -/

/-- Totalized arc enumeration for any `CanonCfg`, agreeing with `canonArcEquiv cf hd` when
`0 < cf.G.d`. -/
def canonArcEquivAny (cf : CanonCfg) :
    Fin (cf.nX * 2 ^ cf.G.L * cf.G.d) ≃ cf.G.Arc :=
  if hd : 0 < cf.G.d then canonArcEquiv cf hd
  else
    { toFun := fun i => absurd (i.isLt.trans_eq (by
        rw [Nat.eq_zero_of_not_pos hd, Nat.mul_zero])) (Nat.not_lt_zero _)
      invFun := fun a => absurd (a.1.2.isLt.trans_eq
        (Nat.eq_zero_of_not_pos hd)) (Nat.not_lt_zero _)
      left_inv := fun i => absurd (i.isLt.trans_eq (by
        rw [Nat.eq_zero_of_not_pos hd, Nat.mul_zero])) (Nat.not_lt_zero _)
      right_inv := fun a => absurd (a.1.2.isLt.trans_eq
        (Nat.eq_zero_of_not_pos hd)) (Nat.not_lt_zero _) }

lemma canonArcEquivAny_eq (cf : CanonCfg) (hd : 0 < cf.G.d) :
    canonArcEquivAny cf = canonArcEquiv cf hd := by
  unfold canonArcEquivAny
  exact dif_pos hd

/-- `bridgeSymJobBits` does not depend on the heap argument-array pointers `opsArg0`. -/
lemma bridgeSymJobBits_congr_opsArg0 {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {F : (laneShape G b).Factors} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots G b) F lib) (k : ℕ) (pos : G.Pos)
    (assign : (f : G.Arc) → Fin (b f) → ZMod 2)
    (f₁ f₂ : Fin (C.p pos).ops.length → ℕ) :
    bridgeSymJobBits C k pos assign f₁ = bridgeSymJobBits C k pos assign f₂ := by
  dsimp only [bridgeSymJobBits]
  rw [memSymData_eq_encodeSymData, memSymData_eq_encodeSymData]

/-- Exact bit length of `bridgeSymJobBits`. -/
lemma bridgeSymJobBits_length {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {F : (laneShape G b).Factors} {lib : List TermCircuit}
    (C : CanonSymFactors (laneCanonSlots G b) F lib) (k : ℕ) (pos : G.Pos)
    (assign : (f : G.Arc) → Fin (b f) → ZMod 2)
    (opsArg0 : Fin (C.p pos).ops.length → ℕ) :
    (bridgeSymJobBits C k pos assign opsArg0).length = symTotalLen (C.p pos) k := by
  dsimp only [bridgeSymJobBits]
  rw [memSymProgBitsTight_length, memSymData_eq_encodeSymData, encodeSymData_length,
    symTableBits_length]
  rfl

private lemma list_finRange_map_sum : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (list_finRange_map_sum (fun i => f i.succ))

/-- Derive `(packJobs w u16 jobs).1 < R` from the `CompMemStmtData.hGood` job-length and
total-length bounds. -/
lemma termEmit_packJobs_proc_lt {w u16 R : ℕ} (hR : 0 < R) (jobs : List (List Bool))
    (hjb : ∀ jb ∈ jobs, 1 + w + jb.length ≤ u16 / 2)
    (htot : (jobs.map (fun jb => 1 + w + jb.length)).sum + u16 / 2 < R * (u16 - u16 / 2) ∨
      jobs = []) :
    (packJobs w u16 jobs).1 < R :=
  packJobs_proc_lt w u16 R hR jobs hjb htot

/-- Derive the `packJobs` fit hypothesis for the canonical `bridgeSymJobBits` list directly from
`symTotalLen` bounds. -/
lemma termEmit_packJobs_fit_of_symTotalLen {w u16 R kQ : ℕ} (hR : 0 < R)
    (cf : CanonCfg) {b : cf.G.Arc → ℕ} {F : (laneShape cf.G b).Factors}
    {lib : List TermCircuit} (C : CanonSymFactors (laneCanonSlots cf.G b) F lib)
    (assign : (f : cf.G.Arc) → Fin (b f) → ZMod 2)
    (opsArg0 : ∀ pos : cf.G.Pos, Fin (C.p pos).ops.length → ℕ)
    (hjb : ∀ pos : cf.G.Pos, 1 + w + symTotalLen (C.p pos) kQ ≤ u16 / 2)
    (htot : (∑ i : Fin (cf.nX * 2 ^ cf.G.L),
        (1 + w + symTotalLen (C.p (canonPosEquiv cf i)) kQ)) + u16 / 2 <
        R * (u16 - u16 / 2) ∨ cf.nX * 2 ^ cf.G.L = 0) :
    (packJobs w u16 ((List.finRange (cf.nX * 2 ^ cf.G.L)).map fun i =>
      bridgeSymJobBits C kQ (canonPosEquiv cf i) assign (opsArg0 (canonPosEquiv cf i)))).1 < R := by
  refine packJobs_proc_lt w u16 R hR _ ?_ ?_
  · intro jb hmem
    rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
    rw [bridgeSymJobBits_length]
    exact hjb (canonPosEquiv cf i)
  · rcases htot with hsum | hzero
    · left
      rw [List.map_map]
      have hfun : ((fun jb : List Bool => 1 + w + jb.length) ∘ fun i =>
          bridgeSymJobBits C kQ (canonPosEquiv cf i) assign (opsArg0 (canonPosEquiv cf i))) =
          fun i => 1 + w + symTotalLen (C.p (canonPosEquiv cf i)) kQ := by
        funext i; simp only [Function.comp_apply, bridgeSymJobBits_length]
      rw [hfun, list_finRange_map_sum]
      exact hsum
    · right
      simp [hzero]

private lemma packJobsStep_proc_le (w u16 : ℕ) (st : ℕ × ℕ × (ℕ → ℕ → Bool)) (jb : List Bool) :
    st.1 ≤ (packJobsStep w u16 st jb).1 := by
  rcases st with ⟨p, c, mem⟩
  dsimp only [packJobsStep]
  split_ifs <;> dsimp only <;> omega

private lemma packJobs_foldl_proc_le (w u16 : ℕ) :
    ∀ (js : List (List Bool)) (st : ℕ × ℕ × (ℕ → ℕ → Bool)),
      st.1 ≤ (js.foldl (packJobsStep w u16) st).1
  | [], _ => le_rfl
  | jb :: rest, st =>
    le_trans (packJobsStep_proc_le w u16 st jb)
      (packJobs_foldl_proc_le w u16 rest (packJobsStep w u16 st jb))

private lemma packJobs_take_proc_le (w u16 : ℕ) (jobs : List (List Bool)) (k : ℕ) :
    (packJobs w u16 (jobs.take k)).1 ≤ (packJobs w u16 jobs).1 := by
  have hsplit : jobs = jobs.take k ++ jobs.drop k := (List.take_append_drop k jobs).symm
  conv_rhs => rw [hsplit]
  unfold packJobs
  rw [List.foldl_append]
  exact packJobs_foldl_proc_le w u16 (jobs.drop k) _

private lemma packJobs_take_succ (w u16 : ℕ) (jobs : List (List Bool)) {k : ℕ}
    (hk : k < jobs.length) :
    packJobs w u16 (jobs.take (k + 1)) =
      packJobsStep w u16 (packJobs w u16 (jobs.take k)) (jobs[k]'hk) := by
  simp only [packJobs, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma packJobs_foldl_pos_le (w u16 : ℕ) :
    ∀ (js : List (List Bool)) (st : ℕ × ℕ × (ℕ → ℕ → Bool)),
      st.2.1 ≤ u16 → (∀ jb ∈ js, 1 + w + jb.length ≤ u16) →
      (js.foldl (packJobsStep w u16) st).2.1 ≤ u16
  | [], _, hst, _ => hst
  | jb :: rest, ⟨p, c, mem⟩, _, hjs => by
    refine packJobs_foldl_pos_le w u16 rest _ ?_
      (fun x hx => hjs x (List.mem_cons_of_mem _ hx))
    have hjb := hjs jb List.mem_cons_self
    dsimp only [packJobsStep]
    rw [serializeJob_length]
    split_ifs <;> dsimp only <;> omega

private lemma finPrefixTake_le_sum {m : ℕ} (f : Fin m → ℕ) (q : ℕ) :
    finPrefixTake f q ≤ ∑ i : Fin m, f i := by
  unfold finPrefixTake
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

private lemma termAssignEquiv_apply_eq {G : LaneBaseGraph} {numA : ℕ}
    (cA : Fin numA ≃ G.Arc) (b : G.Arc → ℕ)
    (s : Fin (∑ e : Fin numA, b (cA e)) → Bool)
    (e : Fin numA) (f : G.Arc) (hf : cA e = f) (l : ℕ) (hl : l < b f) :
    zmod2EquivBool (termAssignEquiv cA b s f ⟨l, hl⟩) =
      s ⟨finPrefixOff (fun i => b (cA i)) e + l,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hf ▸ hl) _)
          (finPrefixOff_add_le (fun i => b (cA i)) e)⟩ := by
  subst hf
  rw [termAssignEquiv_apply, zmod2EquivBool.apply_symm_apply]

private lemma nine_le_of_276_le_two_pow {w : ℕ} (h : 276 ≤ 2 ^ w) : 9 ≤ w := by
  by_contra hlt
  have hle : 2 ^ w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hle
  omega

private lemma two_pow_pred_half {w : ℕ} (hw : 1 ≤ w) : 2 * 2 ^ (w - 1) = 2 ^ w := by
  conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ']

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by nlinarith

private lemma packOut_cost_le (w d t : ℕ) :
    126 + (d * (66 * w + 810) + 500 * t) + d * 174 ≤
      200 + d * (66 * w + 1000) + 500 * t := by nlinarith

private lemma packIn_cost_le (w d t : ℕ) :
    126 + (d * (264 * w + 1866) + 500 * t) + d * 174 ≤
      200 + d * (264 * w + 2100) + 500 * t := by nlinarith

private lemma packXIn_cost_le (w d tOut tIn : ℕ) :
    (200 + d * (66 * w + 1000) + 500 * tOut) +
      (200 + d * (264 * w + 2100) + 500 * tIn) + (192 * w + 450) ≤
      200 * w + 1000 + d * (350 * w + 3200) + 500 * (tOut + tIn) := by nlinarith

private lemma dc_bits_of_getD (xs : List Bool) (tblDc0 : ℕ) (Dc : ℕ → ℕ)
    (h : ∀ m : ℕ, m < xs.length → Dc (tblDc0 + m) = if xs.getD m false then 1 else 0) :
    ∀ m, (hm : m < xs.length) → Dc (tblDc0 + m) = if xs[m]'hm then 1 else 0 := by
  intro m hm
  have hgd : xs.getD m false = xs[m]'hm := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl
  rw [← hgd]
  exact h m hm

private lemma sub_chain3 {rem r1 r2 r3 c1 c2 c3 C : ℕ}
    (hC : c1 + c2 + c3 ≤ C) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2) (h3 : r2 - c3 ≤ r3) :
    rem - C ≤ r3 := by omega

private lemma sub_chain4 {rem r1 r2 r3 r4 c1 c2 c3 c4 C : ℕ}
    (hC : c1 + c2 + c3 + c4 ≤ C) (h1 : rem - c1 ≤ r1) (h2 : r1 - c2 ≤ r2)
    (h3 : r2 - c3 ≤ r3) (h4 : r3 - c4 ≤ r4) :
    rem - C ≤ r4 := by omega

private lemma sub_rem_of_le {rem r1 c1 c2 : ℕ} (h : c1 + c2 ≤ rem) (h1 : rem - c1 ≤ r1) :
    c2 ≤ r1 := by omega

private lemma sub_rem_of_le3 {rem r1 c1 c2 c3 : ℕ}
    (h : c1 + c2 + c3 ≤ rem) (h1 : rem - c1 ≤ r1) : c2 + c3 ≤ r1 := by omega

private lemma sub_rem_of_le4 {rem r1 c1 c2 c3 c4 : ℕ}
    (h : c1 + c2 + c3 + c4 ≤ rem) (h1 : rem - c1 ≤ r1) : c2 + c3 + c4 ≤ r1 := by omega

private lemma not_range_lt {a lo hi : ℕ} (h : a < lo) : ¬ (lo ≤ a ∧ a < hi) :=
  fun ⟨h1, _⟩ => Nat.not_le_of_lt h h1

private lemma not_range_sub {a lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) (h : ¬ (lo₂ ≤ a ∧ a < hi₂)) :
    ¬ (lo₁ ≤ a ∧ a < hi₁) :=
  fun ⟨h1, h2⟩ => h ⟨le_trans hlo h1, lt_of_lt_of_le h2 hhi⟩

private lemma ge32_of_ge300 {a : ℕ} (h : 300 ≤ a) : 32 ≤ a := le_trans (by decide) h
private lemma ne78_of_ge300 {a : ℕ} (h : 300 ≤ a) : a ≠ 78 := by omega
private lemma ne79_of_ge300 {a : ℕ} (h : 300 ≤ a) : a ≠ 79 := by omega
private lemma not_emit_of_ge300 {a : ℕ} (h : 300 ≤ a) : ¬ (100 ≤ a ∧ a < 150) := by omega
private lemma lt_of_two_mul_lt {a B : ℕ} (h : 2 * a < B) : a < B := by omega
private lemma add_assoc3 (a b c d : ℕ) : a + (b + c + d) = a + b + c + d := by omega

private lemma nlib_lt_of_flat {lib0 nLib rest hp0 B : ℕ}
    (h1 : lib0 + (2 * nLib + rest) ≤ hp0) (h2 : hp0 < B) : nLib < B := by omega

private lemma row_lt_hp0 {opsP idx numPos hp0 off : ℕ}
    (hoh : opsP + 4 * numPos ≤ hp0) (hi : idx < numPos) (hoff : off < 4) :
    opsP + 4 * idx + off < hp0 := by omega

private lemma row4_le {opsP idx numPos hp0 B : ℕ}
    (hoh : opsP + 4 * numPos ≤ hp0) (hi : idx < numPos) (hhp : hp0 < B) :
    opsP + 4 * idx + 4 ≤ B := by omega

private lemma op6_lt_hp0 {ops0 j nOps hp0 : ℕ}
    (hhi : ops0 + 7 * nOps ≤ hp0) (hj : j < nOps) :
    ops0 + 7 * j + 6 < hp0 := by omega

private lemma termEmit_layout_bounds {cp ce lib0 libLen hpLo gp nxd wp numA op numPos hp0
    maxNIn maxJbLen B : ℕ}
    (hcp300 : 300 ≤ cp) (hcp_ce : cp ≤ ce) (hce_lib : ce ≤ lib0)
    (hlib_lo : lib0 + libLen ≤ hpLo) (hgp : hpLo ≤ gp) (hgw : gp + nxd ≤ wp)
    (hwo : wp + numA ≤ op) (hoh : op + 4 * numPos ≤ hp0)
    (hhp : hp0 + (numA + maxNIn + maxJbLen) < B) :
    300 ≤ lib0 ∧ 300 ≤ hpLo ∧ 300 ≤ op ∧ 300 ≤ hp0 ∧
    ce ≤ hpLo ∧ ce ≤ hp0 ∧ lib0 + libLen ≤ hp0 ∧
    hp0 + numA < B ∧ 276 ≤ B := by omega

private lemma termEmit_jb_bounds {hp0 numA ni jbLen maxNIn maxJbLen B : ℕ}
    (hni : ni ≤ maxNIn) (hjb : jbLen ≤ maxJbLen)
    (hhp : hp0 + (numA + maxNIn + maxJbLen) < B) :
    hp0 + numA + ni < B ∧
    hp0 + numA + ni + jbLen < B ∧
    hp0 + numA + ni ≤ hp0 + numA + maxNIn + maxJbLen ∧
    hp0 + numA + ni + jbLen ≤ hp0 + numA + maxNIn + maxJbLen := by omega

private lemma termEmit_hdr_bounds {w l tl dl jbLen u16 B : ℕ}
    (hd : 3 * l + tl + dl = jbLen) (hu : 1 + w + jbLen ≤ u16) (h2u : 2 * u16 < B) :
    jbLen < B ∧ 3 * l + tl < B ∧ tl < B := by omega

private lemma packJobs_take_succ_map {n : ℕ} (w u16 : ℕ) (f : Fin n → List Bool)
    {k : ℕ} (hk : k < n) :
    packJobs w u16 (((List.finRange n).map f).take (k + 1)) =
      packJobsStep w u16 (packJobs w u16 (((List.finRange n).map f).take k)) (f ⟨k, hk⟩) := by
  have hlen : k < ((List.finRange n).map f).length := by
    simp only [List.length_map, List.length_finRange]; exact hk
  rw [packJobs_take_succ w u16 _ hlen]
  congr 1
  simp

private lemma evalHExpr_var_eq {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v :=
  congrArg some h

private lemma evalHExpr_load_eq {w R A : ℕ} {Dc wm : ℕ → ℕ} {e : HExpr} {a v : ℕ}
    (he : evalHExpr w R A Dc wm e = some a) (hv : wm a = v) :
    evalHExpr w R A Dc wm (eLoad e) = some v :=
  (evalHExpr_load he).trans (congrArg some hv)

private lemma laneCanonSlots_enc_out_bit {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {numA : ℕ} (cA : Fin numA ≃ G.Arc) (wm0 : ℕ → ℕ) (cp : ℕ)
    (pos : G.Pos) (h : Fin G.d) (e : Fin numA) (he : cA e = G.outArc pos h)
    (m l : ℕ) (hl : l < b (G.outArc pos h))
    (hm_eq : m = finPrefixTake (fun i => b (G.outArc pos i)) h.val + l)
    (hm_lt : m < (laneCanonSlots G b).nBits pos)
    (hbit : wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) < 2) :
    wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) =
      if (laneCanonSlots G b).enc pos
        (fun a => termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1)) a.1,
         fun a => termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1)) a.1)
        ⟨m, hm_lt⟩ then 1 else 0 := by
  let assign := termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1))
  have henc := (canonSlotOffsets_enc_eq G b pos
    (fun a => assign a.1) (fun a => assign a.1)).1 h ⟨l, hl⟩
  have hoff : (canonSlotOffsets G b pos).outOff h =
      finPrefixTake (fun i => b (G.outArc pos i)) h.val :=
    finPrefixOff_eq_finPrefixTake (fun i => b (G.outArc pos i)) h
  have hfin : (⟨m, hm_lt⟩ : Fin ((laneCanonSlots G b).nBits pos)) =
      ⟨(canonSlotOffsets G b pos).outOff h + l,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _)
          ((canonSlotOffsets G b pos).out_le h)⟩ :=
    Fin.ext (by dsimp only; omega)
  have hval : (laneCanonSlots G b).enc pos (fun a => assign a.1, fun a => assign a.1)
      ⟨m, hm_lt⟩ = decide (wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) = 1) := by
    rw [hfin]
    exact henc.trans (termAssignEquiv_apply_eq cA b
      (fun j => decide (wm0 (cp + j.val) = 1)) e (G.outArc pos h) he l hl)
  change _ = if (laneCanonSlots G b).enc pos (fun a => assign a.1, fun a => assign a.1)
    ⟨m, hm_lt⟩ then 1 else 0
  rw [hval]
  by_cases h1 : wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) = 1
  · simp [h1]
  · simp [h1]; omega

private lemma laneCanonSlots_enc_in_bit {G : LaneBaseGraph} {b : G.Arc → ℕ}
    {numA : ℕ} (cA : Fin numA ≃ G.Arc) (wm0 : ℕ → ℕ) (cp : ℕ)
    (pos : G.Pos) (h : Fin G.d) (e : Fin numA) (he : cA e = G.inArc pos h)
    (m l : ℕ) (hl : l < b (G.inArc pos h))
    (hm_eq : m = (laneCanonSlots G b).outTotal pos +
      finPrefixTake (fun i => b (G.inArc pos i)) h.val + l)
    (hm_lt : m < (laneCanonSlots G b).nBits pos)
    (hbit : wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) < 2) :
    wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) =
      if (laneCanonSlots G b).enc pos
        (fun a => termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1)) a.1,
         fun a => termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1)) a.1)
        ⟨m, hm_lt⟩ then 1 else 0 := by
  let assign := termAssignEquiv cA b (fun j => decide (wm0 (cp + j.val) = 1))
  have henc := (canonSlotOffsets_enc_eq G b pos
    (fun a => assign a.1) (fun a => assign a.1)).2 h ⟨l, hl⟩
  have hoff : (canonSlotOffsets G b pos).inOff h =
      (laneCanonSlots G b).outTotal pos +
        finPrefixTake (fun i => b (G.inArc pos i)) h.val := by
    change (laneCanonSlots G b).outTotal pos +
      finPrefixOff (fun i => b (G.inArc pos i)) h = _
    rw [finPrefixOff_eq_finPrefixTake]
  have hfin : (⟨m, hm_lt⟩ : Fin ((laneCanonSlots G b).nBits pos)) =
      ⟨(canonSlotOffsets G b pos).inOff h + l,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _)
          ((canonSlotOffsets G b pos).in_le h)⟩ :=
    Fin.ext (by dsimp only; omega)
  have hval : (laneCanonSlots G b).enc pos (fun a => assign a.1, fun a => assign a.1)
      ⟨m, hm_lt⟩ = decide (wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) = 1) := by
    rw [hfin]
    exact henc.trans (termAssignEquiv_apply_eq cA b
      (fun j => decide (wm0 (cp + j.val) = 1)) e (G.inArc pos h) he l hl)
  change _ = if (laneCanonSlots G b).enc pos (fun a => assign a.1, fun a => assign a.1)
    ⟨m, hm_lt⟩ then 1 else 0
  rw [hval]
  by_cases h1 : wm0 (cp + (finPrefixOff (fun i => b (cA i)) e + l)) = 1
  · simp [h1]
  · simp [h1]; omega

private lemma symGraphMem_width_eq {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) (hd : 0 < cf.G.d)
    (e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d)) :
    wm (wm dvCurWidths + e.val) = b (canonArcEquiv cf hd e) := by
  let q := canonFinMulEquiv (cf.nX * 2 ^ cf.G.L) cf.G.d hd e
  let p := canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _) q.1
  have hq : e.val = q.1.val * cf.G.d + q.2.val :=
    (congrArg Fin.val ((canonFinMulEquiv _ _ hd).symm_apply_apply e)).symm
  have hp : q.1.val = p.1.val * 2 ^ cf.G.L + p.2.val :=
    (congrArg Fin.val ((canonFinMulEquiv _ _ (Nat.two_pow_pos _)).symm_apply_apply q.1)).symm
  have he : e.val = (p.1.val * 2 ^ cf.G.L + p.2.val) * cf.G.d + q.2.val := by rw [hq, hp]
  have hW := hS.2.2.2.2.2.2.2.2.2.1 p.1 p.2 q.2
  have hcA : canonArcEquiv cf hd e = ((cf.eX p.1, q.2), (finVecEquiv cf.G.L).symm p.2) := by
    have hfin : e = ⟨(p.1.val * 2 ^ cf.G.L + p.2.val) * cf.G.d + q.2.val, he ▸ e.isLt⟩ :=
      Fin.ext he
    rw [hfin]
    exact canonArcEquiv_apply cf hd p.1 p.2 q.2
  rw [hcA, he, ← Nat.add_assoc]
  exact hW

/-! ### 2. `hTermEmit` program definitions, heap size, and cost bounds -/

/-- Sequence of `.setConst` instructions for a list of `(slot, value)` pairs. -/
def hTermSetConsts : List (ℕ × ℕ) → MemStmt
  | [] => .nop
  | (d, v) :: rest => .seq (.setConst d v) (hTermSetConsts rest)

/-- Constant `(slot, value)` pairs initialized in `emitRegs` before the terminal emit loop. -/
def termEmitConstPairs (wVal RVal u16Val kQ nLib : ℕ) : List (ℕ × ℕ) :=
  let lVal := Nat.clog 2 (kQ + 2)
  let tblLen := 48 * vSymTM * (8 + lVal)
  [ (emitRegs.c1, 1), (emitRegs.c2, 2), (emitRegs.c3, 3),
    (emitRegs.c6, 6), (emitRegs.c7, 7),
    (emitRegs.cw, wVal), (emitRegs.cu16, u16Val), (emitRegs.cr, RVal),
    (emitRegs.cvSymTM, vSymTM), (emitRegs.clen, lVal),
    (emitRegs.chdrLen, 3 * lVal + tblLen), (emitRegs.ctblLen, tblLen),
    (emitRegs.sProc, 0), (emitRegs.sPos, 0), (emitRegs.sOutAddr, 0),
    (emitRegs.strieStart, 0), (emitRegs.strieCount, 0), (emitRegs.slibCount, nLib) ]

/-- Step 1: compute prefix sums of arc widths at `offPtr = wm dvHeap`, leaving `numA` in
`dvArcPtr`, total width `T` in `dvWUTot`, and `x0 = offPtr + numA` in `dvTermSPtr`. -/
def hTermEmitPrefix : MemStmt :=
  mSeqList
    [ hAssign dvTermBase (eV dvHeap),
      hAssign dvArcPtr (eMul (eV dvCurD) (eV dvCurNumPos)),
      hAssign dvWUTot (eC 0),
      hForRange dvI dvIBnd (eC 0) (eV dvArcPtr)
        (.seq
          (hStore (eAdd (eV dvTermBase) (eV dvI)) (eV dvWUTot))
          (hAssign dvWUTot
            (eAdd (eV dvWUTot) (eLoad (eAdd (eV dvCurWidths) (eV dvI)))))),
      hAssign dvTermSPtr (eAdd (eV dvTermBase) (eV dvArcPtr)) ]

/-- Step 2: assert `T < (ce - cp) + 1` and verify all trailing choice bits in `[cp + T, ce)` are
zero. -/
def hTermEmitValidate : MemStmt :=
  .seq
    (hAssertLt (eV dvWUTot) (eAdd (eSub (eV dvChoiceEnd) (eV dvChoicePtr)) (eC 1)))
    (hForRange dvI dvIBnd (eAdd (eV dvChoicePtr) (eV dvWUTot)) (eV dvChoiceEnd)
      (hAssertZero (eLoad (eV dvI))))

/-- Step 3: initialize constant and stream-start `emitRegs` slots, reading `tblDc0` from
`dvTblDc0` and `lib0` from `dvLibOff`. -/
def hTermEmitInitRegs (wVal RVal u16Val kQ nLib : ℕ) : MemStmt :=
  .seq (hTermSetConsts (termEmitConstPairs wVal RVal u16Val kQ nLib))
    (.seq (.copy emitRegs.ctblDc dvTblDc0) (.copy emitRegs.slibStart dvLibOff))

/-- Copy `wd = wm (widthsP + arcIdx)` choice bits for `arcIdx = wm dvTmp1` into
`[x0 + cur, x0 + cur + wd)` and advance `cur = dvTmpD`. -/
def hTermCopyArc : MemStmt :=
  mSeqList
    [ hAssign dvTmp2 (eLoad (eAdd (eV dvCurWidths) (eV dvTmp1))),
      hAssign dvTmp3 (eAdd (eV dvChoicePtr) (eLoad (eAdd (eV dvTermBase) (eV dvTmp1)))),
      hForRange dvQ dvQBnd (eC 0) (eV dvTmp2)
        (hStore (eAdd (eAdd (eV dvTermSPtr) (eV dvTmpD)) (eV dvQ))
          (eLoad (eAdd (eV dvTmp3) (eV dvQ)))),
      hAssign dvTmpD (eAdd (eV dvTmpD) (eV dvTmp2)) ]

/-- Compute incoming arc index for `(ix = dvTmpB, ig = dvTmpC, h = dvJ)` with `twoL = dvTmpA`
into `dvTmp1`. -/
def hTermInArcIdx : MemStmt :=
  mSeqList
    [ hAssign dvTmp1
        (eAdd (eV dvCurGraph)
          (eMul (eAdd (eMul (eV dvCurD) (eV dvTmpB)) (eV dvJ)) (eC 6))),
      hAssign dvTmp2 (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign dvTmp3 (eLoad (eAdd (eV dvTmp1) (eC 4))),
      hAssign dvTmp4 (eXor (eV dvTmpC) (eLoad (eAdd (eV dvTmp1) (eC 5)))),
      hAssign dvTmp4 (eAdd (eMul (eV dvTmpA) (eV dvTmp2)) (eV dvTmp4)),
      hAssign dvTmp1 (eAdd (eMul (eV dvCurD) (eV dvTmp4)) (eV dvTmp3)) ]

/-- Pack all outgoing-slot choice bits of `posIdx = dvI` starting at `x0 + dvTmpD`. -/
def hTermPackOut : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eV dvCurD)
    (.seq
      (hAssign dvTmp1 (eAdd (eMul (eV dvCurD) (eV dvI)) (eV dvJ)))
      hTermCopyArc)

/-- Pack all incoming-slot choice bits of `(ix = dvTmpB, ig = dvTmpC)` starting at
`x0 + dvTmpD`. -/
def hTermPackIn : MemStmt :=
  hForRange dvJ dvJBnd (eC 0) (eV dvCurD)
    (.seq hTermInArcIdx hTermCopyArc)

/-- Pack the full `xIn` bit vector for `posIdx = dvI` into `[x0, x0 + numIn)`. -/
def hTermPackXIn : MemStmt :=
  mSeqList
    [ hAssign dvTmpA (eShl (eC 1) (eV dvCurL)),
      hAssign dvTmpB (eDiv (eV dvI) (eV dvTmpA)),
      hAssign dvTmpC (eMod (eV dvI) (eV dvTmpA)),
      hAssign dvTmpD (eC 0),
      hTermPackOut,
      hTermPackIn ]

/-- Load the 4-word `ops` row for `posIdx = dvI` into the per-job `emitRegs` slots and set
`sxInStart = x0`, `cjbStart = x0 + numIn`. -/
def hTermLoadJobRegs : MemStmt :=
  mSeqList
    [ hAssign dvTmp1 (eAdd (eV dvCurOpsPtr) (eMul (eV dvI) (eC 4))),
      hAssign emitRegs.snumIn (eLoad (eV dvTmp1)),
      hAssign emitRegs.sNumHid (eLoad (eAdd (eV dvTmp1) (eC 1))),
      hAssign emitRegs.sopsStart (eLoad (eAdd (eV dvTmp1) (eC 2))),
      hAssign emitRegs.sopsCount (eLoad (eAdd (eV dvTmp1) (eC 3))),
      hAssign emitRegs.sxInStart (eV dvTermSPtr),
      hAssign emitRegs.cjbStart (eAdd (eV dvTermSPtr) (eV emitRegs.snumIn)) ]

/-- Single iteration of the terminal emission loop for `posIdx = dvI`. -/
def hTermEmitOne : MemStmt :=
  .seq hTermPackXIn (.seq hTermLoadJobRegs (mEmitSymProgJobTight emitRegs))

/-- Step 4: emit one tight `Q_k` job per terminal position `posIdx = 0 .. numPos - 1`. -/
def hTermEmitLoop : MemStmt :=
  hForRange dvI dvIBnd (eC 0) (eV dvCurNumPos) hTermEmitOne

/-- Full terminal choice-bit validation, `xIn` packing, and tight `Q_k` job emission. Reads
`tblDc0` from `dvTblDc0` (46), `lib0` from `dvLibOff` (265), choice slice from
`dvChoicePtr`/`dvChoiceEnd`, and the terminal `SymGraphMem` from `dvCur*`/`dvHeap`. -/
def hTermEmit (wVal RVal u16Val kQ nLib : ℕ) : MemStmt :=
  .seq hTermEmitPrefix
    (.seq hTermEmitValidate
      (.seq (hTermEmitInitRegs wVal RVal u16Val kQ nLib) hTermEmitLoop))

/-- Scratch heap words used by `hTermEmit` above `hp0 = wm dvHeap`. -/
def termEmitHeapSz (numPos d maxNIn maxJbLen : ℕ) : ℕ :=
  numPos * d + maxNIn + maxJbLen

/-- Microstep fuel upper bound for `hTermEmitPrefix`. -/
def termEmitPrefixCost (w numA : ℕ) : ℕ :=
  66 * w + 500 + 550 * numA

/-- Microstep fuel upper bound for `hTermEmitValidate` (both accept and reject). -/
def termEmitValidateCost (remChoice : ℕ) : ℕ :=
  600 + 300 * remChoice

/-- Microstep fuel upper bound for `hTermEmit` to reject an invalid terminal choice slice. -/
def termEmitRejectCost (w numA remChoice : ℕ) : ℕ :=
  termEmitPrefixCost w numA + termEmitValidateCost remChoice

/-- Microstep fuel upper bound for emitting a single terminal position's job. -/
def termEmitJobCost (w d l tblLen nLib sumLibGates numIn jbLen nOps nArgs : ℕ) : ℕ :=
  4500 + 700 * w + d * (350 * w + 3200) + 500 * numIn + 580 * jbLen + 260 * tblLen +
    (100 * w + 1500 * l + 1500) * (2 + numIn + nLib + sumLibGates + nOps + nArgs)

/-- Microstep fuel upper bound for a full accepting run of `hTermEmit`, linear in the summed
per-position sizes `sumNIn`, `sumJbLen`, `sumOps`, and `sumArgs`. -/
def termEmitCost (w numPos d remChoice l tblLen nLib sumLibGates
    sumNIn sumJbLen sumOps sumArgs : ℕ) : ℕ :=
  termEmitRejectCost w (numPos * d) remChoice + 600 +
    numPos * (4700 + 700 * w + d * (350 * w + 3200) + 260 * tblLen +
      (100 * w + 1500 * l + 1500) * (2 + nLib + sumLibGates)) +
    500 * sumNIn + 580 * sumJbLen +
    (100 * w + 1500 * l + 1500) * (sumNIn + sumOps + sumArgs)

/-- Total argument count across all ops of a `SymbolicTermProg`. -/
def termEmitProgArgs (p : SymbolicTermProg) : ℕ :=
  ∑ j : Fin p.ops.length, (symOpArgsList p.ops[j]).length

/-- Total gate count across all circuits in `lib`. -/
def termEmitLibGates (lib : List TermCircuit) : ℕ :=
  ∑ i : Fin lib.length, (lib[i.val]'i.isLt).gates.length

lemma termEmitRejectCost_le_termEmitCost (w numPos d remChoice l tblLen nLib sumLibGates
    sumNIn sumJbLen sumOps sumArgs : ℕ) :
    termEmitRejectCost w (numPos * d) remChoice ≤
      termEmitCost w numPos d remChoice l tblLen nLib sumLibGates
        sumNIn sumJbLen sumOps sumArgs := by
  unfold termEmitCost
  omega

lemma termEmitCost_mono {w₁ w₂ np₁ np₂ d₁ d₂ rc₁ rc₂ l₁ l₂ tl₁ tl₂ nl₁ nl₂ sg₁ sg₂
    ni₁ ni₂ jb₁ jb₂ op₁ op₂ ar₁ ar₂ : ℕ}
    (hw : w₁ ≤ w₂) (hnp : np₁ ≤ np₂) (hd : d₁ ≤ d₂) (hrc : rc₁ ≤ rc₂)
    (hl : l₁ ≤ l₂) (htl : tl₁ ≤ tl₂) (hnl : nl₁ ≤ nl₂) (hsg : sg₁ ≤ sg₂)
    (hni : ni₁ ≤ ni₂) (hjb : jb₁ ≤ jb₂) (hop : op₁ ≤ op₂) (har : ar₁ ≤ ar₂) :
    termEmitCost w₁ np₁ d₁ rc₁ l₁ tl₁ nl₁ sg₁ ni₁ jb₁ op₁ ar₁ ≤
      termEmitCost w₂ np₂ d₂ rc₂ l₂ tl₂ nl₂ sg₂ ni₂ jb₂ op₂ ar₂ := by
  unfold termEmitCost termEmitRejectCost termEmitPrefixCost termEmitValidateCost
  gcongr

/-- Scalar slots in `[32, 300)` that `hTermEmit` may modify. -/
def TermEmitClob (a : ℕ) : Prop :=
  (78 ≤ a ∧ a ≤ 83) ∨ (88 ≤ a ∧ a ≤ 91) ∨ (100 ≤ a ∧ a < 150) ∨
    (237 ≤ a ∧ a ≤ 240) ∨ a = 255 ∨ a = 261 ∨ a = 262 ∨ a = 264

/-! ### 3. Static slot and constant bounds -/

private def hExprVarsLt (lo hi : ℕ) : HExpr → Bool
  | .const _ => true
  | .var s => decide (lo ≤ s ∧ s < hi)
  | .bin _ e₁ e₂ => hExprVarsLt lo hi e₁ && hExprVarsLt lo hi e₂
  | .load e | .descr e => hExprVarsLt lo hi e

private lemma varsIn_of_bool {lo hi B : ℕ} (hB : hi ≤ B) {e : HExpr} :
    hExprVarsLt lo hi e = true → e.VarsIn lo B := by
  induction e with
  | const _ => intro _; trivial
  | var _ =>
    intro h
    have hs := of_decide_eq_true h
    exact ⟨hs.1, lt_of_lt_of_le hs.2 hB⟩
  | bin _ _ _ ih1 ih2 =>
    intro h
    simp only [hExprVarsLt, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | load _ ih => exact ih
  | descr _ ih => exact ih

private lemma hTermSetConsts_allSlotsLt {B : ℕ} :
    ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.1 < B) → (hTermSetConsts ps).AllSlotsLt B
  | [], _ => trivial
  | (d, _) :: rest, h =>
    ⟨h (d, _) List.mem_cons_self,
      hTermSetConsts_allSlotsLt rest fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private lemma hTermSetConsts_maxConst_lt {B : ℕ} (h0 : 0 < B) :
    ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, p.2 < B) → (hTermSetConsts ps).maxConst < B
  | [], _ => h0
  | (d, v) :: rest, h => by
    dsimp only [hTermSetConsts, MemStmt.maxConst]
    exact max_lt (h (d, v) List.mem_cons_self)
      (hTermSetConsts_maxConst_lt h0 rest fun p hp => h p (List.mem_cons_of_mem _ hp))

private lemma hTermEmitPrefix_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermEmitPrefix.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTermBase]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvArcPtr]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvWUTot]; omega) h32 (by decide) trivial
  · refine hForRange_allSlotsLt w _ _ _ _ _ h32
      ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩ (by dsimp [dvIBnd]; omega)
      (by decide) (by decide) trivial (varsIn_of_bool h276 rfl) ⟨?_, ?_⟩
    · exact hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl)
    · exact hAssign_allSlotsLt w _ _ (by dsimp [dvWUTot]; omega) h32 (by decide)
        (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTermSPtr]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)

private lemma hTermEmitValidate_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermEmitValidate.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  refine ⟨?_, ?_⟩
  · exact hAssertLt_allSlotsLt w _ _ h32 (by decide)
      ⟨varsIn_of_bool h276 rfl, varsIn_of_bool h276 rfl⟩
  · exact hForRange_allSlotsLt w _ _ _ _ _ h32
      ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩ (by dsimp [dvIBnd]; omega)
      (by decide) (by decide) (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl)
      (hAssertZero_allSlotsLt w _ h32 (by decide) (varsIn_of_bool h276 rfl))

private lemma hTermEmitInitRegs_allSlotsLt (w wVal RVal u16Val kQ nLib : ℕ)
    (h276 : 276 ≤ 2 ^ w) :
    (hTermEmitInitRegs wVal RVal u16Val kQ nLib).AllSlotsLt (2 ^ w) := by
  refine ⟨hTermSetConsts_allSlotsLt _ fun p hp => ?_, ?_, ?_⟩
  · simp only [termEmitConstPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [emitRegs]; omega)
  · dsimp only [MemStmt.AllSlotsLt, emitRegs, dvTblDc0]; omega
  · dsimp only [MemStmt.AllSlotsLt, emitRegs, dvLibOff]; omega

private lemma hTermCopyArc_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermCopyArc.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp2]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp3]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hForRange_allSlotsLt w _ _ _ _ _ h32
      ⟨by dsimp [dvQ]; omega, by dsimp [dvQ]; omega⟩ (by dsimp [dvQBnd]; omega)
      (by decide) (by decide) trivial (varsIn_of_bool h276 rfl)
      (hStore_allSlotsLt w _ _ h32 (by decide) (by decide)
        (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl))
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmpD]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)

private lemma hTermInArcIdx_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermInArcIdx.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp1]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp2]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp3]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp4]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp4]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp1]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)

private lemma hTermPackXIn_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermPackXIn.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  have hcp := hTermCopyArc_allSlotsLt w h276
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmpA]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmpB]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmpC]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmpD]; omega) h32 (by decide) trivial
  · exact hForRange_allSlotsLt w _ _ _ _ _ h32
      ⟨by dsimp [dvJ]; omega, by dsimp [dvJ]; omega⟩ (by dsimp [dvJBnd]; omega)
      (by decide) (by decide) trivial (varsIn_of_bool h276 rfl)
      ⟨hAssign_allSlotsLt w _ _ (by dsimp [dvTmp1]; omega) h32 (by decide)
        (varsIn_of_bool h276 rfl), hcp⟩
  · exact hForRange_allSlotsLt w _ _ _ _ _ h32
      ⟨by dsimp [dvJ]; omega, by dsimp [dvJ]; omega⟩ (by dsimp [dvJBnd]; omega)
      (by decide) (by decide) trivial (varsIn_of_bool h276 rfl)
      ⟨hTermInArcIdx_allSlotsLt w h276, hcp⟩

private lemma hTermLoadJobRegs_allSlotsLt (w : ℕ) (h276 : 276 ≤ 2 ^ w) :
    hTermLoadJobRegs.AllSlotsLt (2 ^ w) := by
  have h32 : 32 ≤ 2 ^ w := by omega
  refine hAllSlotsLt_mSeqList _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hAssign_allSlotsLt w _ _ (by dsimp [dvTmp1]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)
  · exact hAssign_allSlotsLt w _ _ (by dsimp [emitRegs]; omega) h32 (by decide)
      (varsIn_of_bool h276 rfl)

/-- Every static slot referenced by `hTermEmit` is strictly below `2 ^ w` whenever
`276 ≤ 2 ^ w`. -/
lemma hTermEmit_allSlotsLt (w wVal RVal u16Val kQ nLib : ℕ) (h276 : 276 ≤ 2 ^ w) :
    (hTermEmit wVal RVal u16Val kQ nLib).AllSlotsLt (2 ^ w) := by
  refine ⟨hTermEmitPrefix_allSlotsLt w h276, hTermEmitValidate_allSlotsLt w h276,
    hTermEmitInitRegs_allSlotsLt w wVal RVal u16Val kQ nLib h276, ?_⟩
  refine hForRange_allSlotsLt w _ _ _ _ _ (by omega)
    ⟨by dsimp [dvI]; omega, by dsimp [dvI]; omega⟩ (by dsimp [dvIBnd]; omega)
    (by decide) (by decide) trivial (varsIn_of_bool h276 rfl)
    ⟨hTermPackXIn_allSlotsLt w h276, hTermLoadJobRegs_allSlotsLt w h276, ?_⟩
  exact memStmt_allSlotsLt_of_maxSlot_lt (by omega) _
    (lt_of_lt_of_le mEmitSymProgJobTight_maxSlot_lt (by omega))

/-- Every immediate constant in `hTermEmit` is strictly below `Bnd`. -/
lemma hTermEmit_maxConst {wVal RVal u16Val kQ nLib Bnd : ℕ}
    (h128 : 128 ≤ Bnd) (hw : wVal < Bnd) (hR : RVal < Bnd) (hu : u16Val < Bnd)
    (hv : vSymTM < Bnd)
    (hhdr : 3 * Nat.clog 2 (kQ + 2) + (symTableBits kQ).length < Bnd)
    (hlib : nLib < Bnd) :
    (hTermEmit wVal RVal u16Val kQ nLib).maxConst < Bnd := by
  have h0 : 0 < Bnd := by omega
  have hpre : hTermEmitPrefix.maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [hAssign_maxConst, hForRange_maxConst, hStore_maxConst, MemStmt.maxConst,
        HExpr.maxConst] <;> omega
  have hval : hTermEmitValidate.maxConst < Bnd := by
    dsimp only [hTermEmitValidate, MemStmt.maxConst]
    refine max_lt ?_ ?_
    · exact (hAssertLt_maxConst _ _).trans_lt (by simp [HExpr.maxConst]; omega)
    · simp [hForRange_maxConst, hAssertZero_maxConst, HExpr.maxConst]; omega
  have hinit : (hTermEmitInitRegs wVal RVal u16Val kQ nLib).maxConst < Bnd := by
    dsimp only [hTermEmitInitRegs, MemStmt.maxConst]
    refine max_lt (hTermSetConsts_maxConst_lt h0 _ fun p hp => ?_) (by omega)
    rw [symTableBits_length] at hhdr
    simp only [termEmitConstPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hcp : hTermCopyArc.maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [hAssign_maxConst, hForRange_maxConst, hStore_maxConst, HExpr.maxConst] <;> omega
  have hia : hTermInArcIdx.maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hAssign_maxConst, HExpr.maxConst] <;> omega
  have hpk : hTermPackXIn.maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hTermPackOut, hTermPackIn, hAssign_maxConst, hForRange_maxConst,
        MemStmt.maxConst, HExpr.maxConst, hcp, hia] <;> omega
  have hld : hTermLoadJobRegs.maxConst < Bnd := by
    refine mSeqList_maxConst_lt _ h0 fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hAssign_maxConst, HExpr.maxConst] <;> omega
  have hem : (mEmitSymProgJobTight emitRegs).maxConst < Bnd :=
    lt_of_lt_of_le mEmitSymProgJobTight_maxConst_lt h128
  have hlp : hTermEmitLoop.maxConst < Bnd := by
    simp [hTermEmitLoop, hTermEmitOne, hForRange_maxConst, MemStmt.maxConst, HExpr.maxConst,
      hpk, hld, hem]
    omega
  dsimp only [hTermEmit, MemStmt.maxConst]
  exact max_lt hpre (max_lt hval (max_lt hinit hlp))

/-! ### 4. Variable-cost `hForRange` rule tracking `outMem` -/

private lemma evalMemStmt_whileLt_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar : ℕ) (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hi : ℕ) (hhi_w : hi < 2 ^ w)
    (sBody : MemStmt) (stepCost : Fin hi → ℕ)
    (Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ k wm₁ wm₂ om, (∀ a, 32 ≤ a → wm₁ a = wm₂ a) →
      Inv k wm₁ om → Inv k wm₂ om)
    (hInv_idx : ∀ k wm om, Inv k wm om → wm idxVar = k ∧ wm boundVar = hi)
    (hStep : ∀ (k : ℕ) (hk : k < hi) wm om rem,
      Inv k wm om → (∀ a, wm a < 2 ^ w) → stepCost ⟨k, hk⟩ ≤ rem →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm om rem = some (wm1, om1, rem1) ∧
        rem - stepCost ⟨k, hk⟩ ≤ rem1 ∧
        wm1 idxVar = k ∧
        Inv (k + 1) (Function.update wm1 idxVar (k + 1)) om1) :
    ∀ (n : ℕ), n ≤ hi → ∀ (wm om : ℕ → ℕ) (rem : ℕ),
      Inv (hi - n) wm om → (∀ a, wm a < 2 ^ w) →
      ((∑ i : Fin hi, stepCost i) - finPrefixTake stepCost (hi - n)) + n * 174 + 36 ≤ rem →
      ∃ wm' om' rem',
        evalMemStmt w R A u Dc (.whileLt idxVar boundVar
          (.seq sBody (hAssign idxVar (.bin .add (.var idxVar) (.const 1))))) wm om rem =
          some (wm', om', rem') ∧
        rem - (((∑ i : Fin hi, stepCost i) - finPrefixTake stepCost (hi - n)) +
          n * 174 + 36) ≤ rem' ∧
        Inv hi wm' om' := by
  intro n
  induction n with
  | zero =>
    intro _ wm om rem hI _ hrem
    rw [Nat.sub_zero] at hI hrem ⊢
    simp only [finPrefixTake_full, Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hrem ⊢
    obtain ⟨hwi, hwb⟩ := hInv_idx hi wm om hI
    rw [evalMemStmt, dif_neg (by omega), if_neg (by omega)]
    exact ⟨wm, om, rem - 36, rfl, le_rfl, hI⟩
  | succ n ih =>
    intro hn wm om rem hI hwm hrem
    set k := hi - (n + 1)
    have hk : k < hi := by omega
    have hk1 : hi - n = k + 1 := by omega
    have hpt_s : finPrefixTake stepCost (k + 1) = finPrefixTake stepCost k + stepCost ⟨k, hk⟩ :=
      finPrefixTake_succ stepCost hk
    have hpt_le : finPrefixTake stepCost (k + 1) ≤ ∑ i : Fin hi, stepCost i :=
      finPrefixTake_le_sum stepCost (k + 1)
    obtain ⟨hwi, hwb⟩ := hInv_idx k wm om hI
    have hlt : wm idxVar < wm boundVar := by omega
    have hrem_step : stepCost ⟨k, hk⟩ ≤ rem - 36 := by
      have : (n + 1) * 174 = n * 174 + 174 := by ring
      omega
    obtain ⟨wm1, om1, rem1, hev1, hrem1, hi1, hInext⟩ :=
      hStep k hk wm om (rem - 36) hI hwm hrem_step
    have hwm1_lt := (evalMemStmt_props w R A u Dc hw (rem - 36) sBody wm om wm1 om1 rem1
      hev1 hwm).2
    have heinc : evalHExpr w R A Dc wm1 (eAdd (eV idxVar) (eC 1)) = some (k + 1) :=
      evalHExpr_add (by rw [evalHExpr_var, hi1])
        (evalHExpr_const (Nat.one_lt_two_pow (by omega))) (by omega)
    have hinc_cost : hExprCost w (eAdd (eV idxVar) (eC 1)) + 24 = 108 := rfl
    obtain ⟨wm2, rem2, hev2, hrem2, hwm2_lt, hval2, hfr2⟩ :=
      hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw (dst := idxVar)
        (e := eAdd (eV idxVar) (eC 1)) (om := om1) (rem := rem1)
        (by simp [HExpr.depth]) ⟨hidx, trivial⟩ hwm1_lt ⟨trivial, trivial⟩ heinc
        (by rw [hinc_cost]; omega)
    rw [hinc_cost] at hrem2
    have hI2 : Inv (hi - n) wm2 om1 := by
      rw [hk1]
      refine hInv_frame (k + 1) (Function.update wm1 idxVar (k + 1)) wm2 om1
        (fun a ha => ?_) hInext
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hval2]
      · rw [Function.update_of_ne hia, hfr2 a ha hia]
    have hseq := hMemStmt_seq_eq hw hwm hev1 hev2
    have hrem2_le : rem2 ≤ rem - 36 :=
      (evalMemStmt_props w R A u Dc hw (rem - 36) _ wm om wm2 om1 rem2 hseq hwm).1
    have hrem_rec : ((∑ i : Fin hi, stepCost i) - finPrefixTake stepCost (hi - n)) +
        n * 174 + 36 ≤ rem2 - 30 := by
      rw [hk1, hpt_s]
      have : (n + 1) * 174 = n * 174 + 174 := by ring
      omega
    obtain ⟨wm', om', rem', hevRec, hremRec, hIF⟩ :=
      ih (by omega) wm2 om1 (rem2 - 30) hI2 hwm2_lt hrem_rec
    rw [evalMemStmt, dif_neg (by omega), if_pos hlt, hseq]
    dsimp only
    rw [dif_neg (by omega), hevRec]
    refine ⟨wm', om', rem', rfl, ?_, hIF⟩
    rw [hk1, hpt_s] at hremRec
    have : (n + 1) * 174 = n * 174 + 174 := by ring
    omega

private lemma evalMemStmt_hForRange_sum {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w)
    (idxVar boundVar hiSlot : ℕ)
    (hidx : 32 ≤ idxVar ∧ idxVar < 2 ^ w)
    (hhiS : 32 ≤ hiSlot ∧ hiSlot < 2 ^ w)
    (hne_ib : idxVar ≠ boundVar) (hne_is : hiSlot ≠ idxVar)
    (sBody : MemStmt) (hi : ℕ) (stepCost : Fin hi → ℕ)
    (wm om : ℕ → ℕ) (rem : ℕ)
    (hwm : ∀ a, wm a < 2 ^ w) (hhi_eq : wm hiSlot = hi)
    (Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hInv_frame : ∀ k wm₁ wm₂ om', (∀ a, 32 ≤ a → wm₁ a = wm₂ a) →
      Inv k wm₁ om' → Inv k wm₂ om')
    (hInv_init : ∀ wm2, (∀ a, 32 ≤ a → wm2 a =
        Function.update (Function.update wm idxVar 0) boundVar hi a) →
      Inv 0 wm2 om)
    (hInv_idx : ∀ k wm' om', Inv k wm' om' → wm' idxVar = k ∧ wm' boundVar = hi)
    (hStep : ∀ (k : ℕ) (hk : k < hi) wm' om' rem',
      Inv k wm' om' → (∀ a, wm' a < 2 ^ w) → stepCost ⟨k, hk⟩ ≤ rem' →
      ∃ wm1 om1 rem1,
        evalMemStmt w R A u Dc sBody wm' om' rem' = some (wm1, om1, rem1) ∧
        rem' - stepCost ⟨k, hk⟩ ≤ rem1 ∧
        wm1 idxVar = k ∧
        Inv (k + 1) (Function.update wm1 idxVar (k + 1)) om1)
    (hrem : 126 + (∑ i : Fin hi, stepCost i) + hi * 174 ≤ rem) :
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc (hForRange idxVar boundVar (eC 0) (eV hiSlot) sBody) wm om rem =
        some (wm', om', rem') ∧
      rem - (126 + (∑ i : Fin hi, stepCost i) + hi * 174) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      Inv hi wm' om' := by
  have hhi_w : hi < 2 ^ w := hhi_eq ▸ hwm hiSlot
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw (dst := idxVar) (e := eC 0)
      (om := om) (rem := rem)
      (by decide) trivial hwm trivial (evalHExpr_const (Nat.two_pow_pos w))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have hhi1 : wm1 hiSlot = hi := (hfr1 hiSlot hhiS.1 hne_is).trans hhi_eq
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw (dst := boundVar) (e := eV hiSlot)
      (om := om) (rem := rem1)
      (by simp [HExpr.depth]) hhiS hwm1 trivial (evalHExpr_var_eq hhi1)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have hI0 : Inv (hi - hi) wm2 om := by
    rw [Nat.sub_self]
    refine hInv_init wm2 fun a ha => ?_
    by_cases hba : a = boundVar
    · subst hba; rw [Function.update_self, hv2]
    · rw [Function.update_of_ne hba, hfr2 a ha hba]
      by_cases hia : a = idxVar
      · subst hia; rw [Function.update_self, hv1]
      · rw [Function.update_of_ne hia, hfr1 a ha hia]
  have _ := hne_ib
  obtain ⟨wm', om', rem', hevW, hremW, hIF⟩ :=
    evalMemStmt_whileLt_sum hw idxVar boundVar hidx hi hhi_w sBody stepCost Inv
      hInv_frame hInv_idx hStep hi le_rfl wm2 om rem2 hI0 hwm2
      (by rw [Nat.sub_self, finPrefixTake_zero, Nat.sub_zero]; omega)
  rw [Nat.sub_self, finPrefixTake_zero, Nat.sub_zero] at hremW
  have hev : evalMemStmt w R A u Dc (hForRange idxVar boundVar (eC 0) (eV hiSlot) sBody)
      wm om rem = some (wm', om', rem') :=
    hMemStmt_mSeqList_cons hw _ _ wm om wm1 om _ _ rem rem1 rem' hwm hev1
      (hMemStmt_mSeqList_cons hw _ _ wm1 om wm2 om _ _ rem1 rem2 rem' hwm1 hev2
        (by simpa [mSeqList] using hevW))
  exact ⟨wm', om', rem', hev, by omega,
    (evalMemStmt_props w R A u Dc hw rem _ wm om wm' om' rem' hev hwm).2, hIF⟩

/-! ### 5. Steps 1–3: prefix sums, choice-tape validation (run & reject), and `emitRegs` init -/

private def TermPrefixClob (a : ℕ) : Prop :=
  a = 78 ∨ a = 79 ∨ a = 255 ∨ a = 261 ∨ a = 262 ∨ a = 264

private lemma not_prefixClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermPrefixClob a := by
  dsimp only [TermPrefixClob]; omega

private lemma evalMemStmt_hTermEmitPrefix {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    {hpLo hp0 : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (hd : 0 < cf.G.d) (hwm : ∀ a, wm a < 2 ^ w)
    (hS : SymGraphMem wm cf b C hpLo) (hhp0 : wm dvHeap = hp0)
    (hlo300 : 300 ≤ hpLo)
    (hhp_w : hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d < 2 ^ w)
    (hT_w : (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) < 2 ^ w)
    (hrem : termEmitPrefixCost w (cf.nX * 2 ^ cf.G.L * cf.G.d) ≤ rem) :
    let numA := cf.nX * 2 ^ cf.G.L * cf.G.d
    let arcW : Fin numA → ℕ := fun e => b (canonArcEquiv cf hd e)
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermEmitPrefix wm om rem = some (wm', om, rem') ∧
      rem - termEmitPrefixCost w numA ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTermBase = hp0 ∧ wm' dvArcPtr = numA ∧
      wm' dvWUTot = ∑ e : Fin numA, arcW e ∧ wm' dvTermSPtr = hp0 + numA ∧
      (∀ e : Fin numA, wm' (hp0 + e.val) = finPrefixOff arcW e) ∧
      (∀ a, 32 ≤ a → ¬ TermPrefixClob a → ¬ (hp0 ≤ a ∧ a < hp0 + numA) → wm' a = wm a) := by
  intro numA arcW
  change hp0 + numA < 2 ^ w at hhp_w
  change (∑ e : Fin numA, arcW e) < 2 ^ w at hT_w
  change termEmitPrefixCost w numA ≤ rem at hrem
  let numPos := cf.nX * 2 ^ cf.G.L
  let widthsP := wm dvCurWidths
  have hnumA_eq : numPos * cf.G.d = numA := rfl
  have hD : wm dvCurD = cf.G.d := hS.2.1
  have hNP : wm dvCurNumPos = numPos := hS.2.2.2.1
  have hgp : hpLo ≤ wm dvCurGraph := hS.2.2.2.2.1
  have hgw : wm dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ widthsP := hS.2.2.2.2.2.1
  have hwo : widthsP + numA ≤ wm dvCurOpsPtr := hS.2.2.2.2.2.2.1
  have hoh : wm dvCurOpsPtr + 4 * numPos ≤ hp0 := hhp0 ▸ hS.2.2.2.2.2.2.2.1
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  have hw1 : 1 ≤ w := by omega
  have hhalf : 2 * 2 ^ (w - 1) = 2 ^ w := two_pow_pred_half hw1
  have hnp_half : numPos < 2 ^ (w - 1) := by omega
  have hW_eq : ∀ e : Fin numA, wm (widthsP + e.val) = arcW e :=
    fun e => symGraphMem_width_eq hS hd e
  dsimp only [termEmitPrefixCost] at hrem
  -- 1. dvTermBase := hp0
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTermBase) (e := eV dvHeap)
      (om := om) (rem := rem) (by decide) (varsIn_of_bool h276 rfl) hwm trivial
      (evalHExpr_var_eq hhp0) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  -- 2. dvArcPtr := d * numPos = numA
  have hmul_ev : evalHExpr w R A Dc wm1 (eMul (eV dvCurD) (eV dvCurNumPos)) = some numA := by
    have hd1 : wm1 dvCurD = cf.G.d := (hfr1 _ (by decide) (by decide)).trans hD
    have hnp1 : wm1 dvCurNumPos = numPos := (hfr1 _ (by decide) (by decide)).trans hNP
    rw [show numA = cf.G.d * numPos by rw [Nat.mul_comm, hnumA_eq]]
    exact evalHExpr_mul (evalHExpr_var_eq hd1) (evalHExpr_var_eq hnp1)
      (by rw [Nat.mul_comm, hnumA_eq]; omega) hnp_half
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvArcPtr)
      (e := eMul (eV dvCurD) (eV dvCurNumPos))
      (om := om) (rem := rem1) (by decide) (varsIn_of_bool h276 rfl) hwm1
      ⟨trivial, trivial⟩ hmul_ev (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  -- 3. dvWUTot := 0
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3, hv3, hfr3⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvWUTot) (e := eC 0)
      (om := om) (rem := rem2) (by decide) trivial hwm2 trivial
      (evalHExpr_const (Nat.two_pow_pos w)) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  have h3_tb : wm3 dvTermBase = hp0 :=
    (hfr3 _ (by decide) (by decide)).trans ((hfr2 _ (by decide) (by decide)).trans hv1)
  have h3_ap : wm3 dvArcPtr = numA := (hfr3 _ (by decide) (by decide)).trans hv2
  have h3_keep : ∀ a, 32 ≤ a → a ≠ 255 → a ≠ 261 → a ≠ 262 → wm3 a = wm a :=
    fun a ha h1 h2 h3 => (hfr3 a ha h2).trans ((hfr2 a ha h3).trans (hfr1 a ha h1))
  -- 4. Loop e = 0 .. numA - 1
  let body : MemStmt := .seq
    (hStore (eAdd (eV dvTermBase) (eV dvI)) (eV dvWUTot))
    (hAssign dvWUTot (eAdd (eV dvWUTot) (eLoad (eAdd (eV dvCurWidths) (eV dvI)))))
  let Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun k w' o' =>
    o' = om ∧ w' dvI = k ∧ w' dvIBnd = numA ∧
    w' dvTermBase = hp0 ∧ w' dvArcPtr = numA ∧
    w' dvWUTot = finPrefixTake arcW k ∧
    (∀ e : Fin numA, e.val < k → w' (hp0 + e.val) = finPrefixOff arcW e) ∧
    (∀ a, 32 ≤ a → a ≠ 78 → a ≠ 79 → a ≠ 255 → a ≠ 261 → a ≠ 262 →
      ¬ (hp0 ≤ a ∧ a < hp0 + k) → w' a = wm a)
  have hsum354 : (∑ _i : Fin numA, (354 : ℕ)) = numA * 354 := by simp
  obtain ⟨wm4, om4, rem4, hev4, hrem4, hwm4, hI4⟩ :=
    evalMemStmt_hForRange_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd dvArcPtr
      ⟨by decide, by dsimp [dvI]; omega⟩ ⟨by decide, by dsimp [dvArcPtr]; omega⟩
      (by decide) (by decide) body numA (fun _ => 354) wm3 om rem3 hwm3 h3_ap Inv
      (fun k w1 w2 o' heq ⟨ho, hi, hb, htb, hap, htot, hoffs, hkp⟩ =>
        ⟨ho, (heq _ (by decide)).symm.trans hi, (heq _ (by decide)).symm.trans hb,
          (heq _ (by decide)).symm.trans htb, (heq _ (by decide)).symm.trans hap,
          (heq _ (by decide)).symm.trans htot,
          fun e he => (heq _ (by omega)).symm.trans (hoffs e he),
          fun a ha h1 h2 h3 h4 h5 hr => (heq a ha).symm.trans (hkp a ha h1 h2 h3 h4 h5 hr)⟩)
      (fun w2 h2 => by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h3_tb]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h3_ap]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hv3, finPrefixTake_zero]
        · intro a ha h1 h2' h3 h4 h5 _
          rw [h2 a ha, Function.update_of_ne (show a ≠ dvIBnd from h2'),
            Function.update_of_ne (show a ≠ dvI from h1)]
          exact h3_keep a ha h3 h4 h5)
      (fun _ _ _ hI => ⟨hI.2.1, hI.2.2.1⟩)
      (fun k hk w' o' r' ⟨ho, hi, hb, htb, hap, htot, hoffs, hkp⟩ hw' hr' => by
        have haddr_ev : evalHExpr w R A Dc w' (eAdd (eV dvTermBase) (eV dvI)) = some (hp0 + k) :=
          evalHExpr_add (evalHExpr_var_eq htb) (evalHExpr_var_eq hi) (by omega)
        obtain ⟨wa, ra, heva, hra, hwa, hva, hfra⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc) hw1
            (addrE := eAdd (eV dvTermBase) (eV dvI)) (valE := eV dvWUTot)
            (om := o') (rem := r') (by decide) (by decide)
            (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl) hw'
            ⟨trivial, trivial⟩ trivial haddr_ev (evalHExpr_var_eq htot)
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hra
        have hwa_wp : wa dvCurWidths = widthsP :=
          (hfra _ (by decide) (by dsimp [dvCurWidths]; omega)).trans
            (hkp _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by dsimp [dvCurWidths]; omega))
        have hwa_i : wa dvI = k := (hfra _ (by decide) (by dsimp [dvI]; omega)).trans hi
        have hwa_tot : wa dvWUTot = finPrefixTake arcW k :=
          (hfra _ (by decide) (by dsimp [dvWUTot]; omega)).trans htot
        have hwa_wk : wa (widthsP + k) = arcW ⟨k, hk⟩ :=
          (hfra _ (by omega) (by omega)).trans
            ((hkp _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans (hW_eq ⟨k, hk⟩))
        have hpt_s := finPrefixTake_succ arcW hk
        have hpt_le := finPrefixTake_le_sum arcW (k + 1)
        have hwk_addr : evalHExpr w R A Dc wa (eAdd (eV dvCurWidths) (eV dvI)) =
            some (widthsP + k) :=
          evalHExpr_add (by rw [evalHExpr_var, hwa_wp]) (by rw [evalHExpr_var, hwa_i]) (by omega)
        have hsum_ev : evalHExpr w R A Dc wa
            (eAdd (eV dvWUTot) (eLoad (eAdd (eV dvCurWidths) (eV dvI)))) =
            some (finPrefixTake arcW k + arcW ⟨k, hk⟩) :=
          evalHExpr_add (by rw [evalHExpr_var, hwa_tot])
            (by rw [evalHExpr_load hwk_addr, hwa_wk]) (by omega)
        obtain ⟨wb, rb, hevb, hrb, _, hvb, hfrb⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvWUTot)
            (e := eAdd (eV dvWUTot) (eLoad (eAdd (eV dvCurWidths) (eV dvI))))
            (om := o') (rem := ra) (by decide)
            (varsIn_of_bool h276 rfl) hwa
            ⟨trivial, ⟨trivial, trivial⟩, widthsP + k, hwk_addr, by omega⟩ hsum_ev
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hrb
        have hwb_i : wb dvI = k := (hfrb _ (by decide) (by decide)).trans hwa_i
        refine ⟨wb, o', rb, hMemStmt_seq_eq hw1 hw' heva hevb, by omega, hwb_i, ?_⟩
        refine ⟨ho, Function.update_self _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hfrb _ (by decide) (by decide)).trans
            ((hfra _ (by decide) (by dsimp [dvIBnd]; omega)).trans hb)
        · rw [Function.update_of_ne (by decide)]
          exact (hfrb _ (by decide) (by decide)).trans
            ((hfra _ (by decide) (by dsimp [dvTermBase]; omega)).trans htb)
        · rw [Function.update_of_ne (by decide)]
          exact (hfrb _ (by decide) (by decide)).trans
            ((hfra _ (by decide) (by dsimp [dvArcPtr]; omega)).trans hap)
        · rw [Function.update_of_ne (by decide), hvb, hpt_s]
        · intro e he
          rw [Function.update_of_ne (by dsimp [dvI]; omega),
            hfrb _ (by omega) (by dsimp [dvWUTot]; omega)]
          by_cases hek : e.val = k
          · rw [hek, hva, finPrefixOff_eq_finPrefixTake, hek]
          · rw [hfra _ (by omega) (by omega)]
            exact hoffs e (by omega)
        · intro a ha h1 h2' h3 h4 h5 hr
          rw [Function.update_of_ne (show a ≠ dvI from h1), hfrb a ha h4, hfra a ha (by omega)]
          exact hkp a ha h1 h2' h3 h4 h5 (by omega))
      (by rw [hsum354]; omega)
  rw [hsum354] at hrem4
  rcases hI4 with ⟨hom4, _, _, h4_tb, h4_ap, h4_tot, h4_offs, h4_kp⟩
  rw [hom4] at hev4
  -- 5. dvTermSPtr := hp0 + numA
  have hx0_ev : evalHExpr w R A Dc wm4 (eAdd (eV dvTermBase) (eV dvArcPtr)) = some (hp0 + numA) :=
    evalHExpr_add (evalHExpr_var_eq h4_tb) (evalHExpr_var_eq h4_ap) hhp_w
  obtain ⟨wm5, rem5, hev5, hrem5, hwm5, hv5, hfr5⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTermSPtr)
      (e := eAdd (eV dvTermBase) (eV dvArcPtr))
      (om := om) (rem := rem4) (by decide) (varsIn_of_bool h276 rfl) hwm4
      ⟨trivial, trivial⟩ hx0_ev (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem5
  have hev : evalMemStmt w R A u Dc hTermEmitPrefix wm om rem = some (wm5, om, rem5) :=
    hMemStmt_mSeqList_cons hw1 _ _ wm om wm1 om _ _ rem rem1 rem5 hwm hev1
      (hMemStmt_mSeqList_cons hw1 _ _ wm1 om wm2 om _ _ rem1 rem2 rem5 hwm1 hev2
        (hMemStmt_mSeqList_cons hw1 _ _ wm2 om wm3 om _ _ rem2 rem3 rem5 hwm2 hev3
          (hMemStmt_mSeqList_cons hw1 _ _ wm3 om wm4 om _ _ rem3 rem4 rem5 hwm3 hev4
            (by simpa [mSeqList] using hev5))))
  refine ⟨wm5, rem5, hev, by dsimp only [termEmitPrefixCost]; omega, hwm5,
    (hfr5 _ (by decide) (by decide)).trans h4_tb,
    (hfr5 _ (by decide) (by decide)).trans h4_ap,
    (hfr5 _ (by decide) (by decide)).trans (h4_tot.trans (finPrefixTake_full arcW)),
    hv5,
    fun e => (hfr5 _ (by omega) (by dsimp [dvTermSPtr]; omega)).trans (h4_offs e e.isLt),
    fun a ha hnc hr => ?_⟩
  dsimp only [TermPrefixClob] at hnc
  exact (hfr5 a ha (by dsimp [dvTermSPtr]; omega)).trans
    (h4_kp a ha (by omega) (by omega) (by omega) (by omega) (by omega) hr)

private lemma evalMemStmt_hTermEmitValidate {w R A u : ℕ} {Dc : ℕ → ℕ}
    {wm om : ℕ → ℕ} {rem cp ce T : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp : wm dvChoicePtr = cp) (hce : wm dvChoiceEnd = ce) (hT : wm dvWUTot = T)
    (hcp300 : 300 ≤ cp) (hfit : cp + T ≤ ce)
    (hzero : ∀ i, cp + T ≤ i → i < ce → wm i = 0)
    (hrem : termEmitValidateCost (ce - cp) ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermEmitValidate wm om rem = some (wm', om, rem') ∧
      rem - termEmitValidateCost (ce - cp) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → a ≠ 78 → a ≠ 79 → wm' a = wm a) := by
  have hce_w : ce < 2 ^ w := hce ▸ hwm dvChoiceEnd
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  dsimp only [termEmitValidateCost] at hrem
  let limE : HExpr := eAdd (eSub (eV dvChoiceEnd) (eV dvChoicePtr)) (eC 1)
  have hlim_ev : evalHExpr w R A Dc wm limE = some (ce - cp + 1) :=
    evalHExpr_add
      (evalHExpr_sub (by rw [evalHExpr_var, hce]) (by rw [evalHExpr_var, hcp])
        hce_w (by omega) (by omega))
      (evalHExpr_const (by omega)) (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hfr1⟩ :=
    hRun_hAssertLt (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      (e₁ := eV dvWUTot) (e₂ := limE) (om := om) (rem := rem) (by decide)
      ⟨varsIn_of_bool h276 rfl, varsIn_of_bool h276 rfl⟩ hwm
      ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
      (by rw [evalHExpr_var, hT]) hlim_ev (by omega)
      (by dsimp only [limE, hExprCost]; omega)
  dsimp only [limE, hExprCost] at hrem1
  have hwm1 := (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm1 om rem1 hev1 hwm).2
  have h1_cp : wm1 dvChoicePtr = cp := (hfr1 _ (by decide)).trans hcp
  have h1_ce : wm1 dvChoiceEnd = ce := (hfr1 _ (by decide)).trans hce
  have h1_T : wm1 dvWUTot = T := (hfr1 _ (by decide)).trans hT
  have hlo_ev : evalHExpr w R A Dc wm1 (eAdd (eV dvChoicePtr) (eV dvWUTot)) = some (cp + T) :=
    evalHExpr_add (by rw [evalHExpr_var, h1_cp]) (by rw [evalHExpr_var, h1_T]) (by omega)
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
    n ≤ ce - (cp + T) ∧ w' dvIBnd = ce ∧ w' dvI = ce - n ∧
    (∀ a, 32 ≤ a → a ≠ 78 → a ≠ 79 → w' a = wm a)
  obtain ⟨wm2, om2, rem2, hev2, hrem2, hI2⟩ :=
    evalMemStmt_hForRange_run (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      dvI dvIBnd ⟨by decide, by dsimp [dvI]; omega⟩ ⟨by decide, by dsimp [dvIBnd]; omega⟩
      (by decide) (eAdd (eV dvChoicePtr) (eV dvWUTot)) (eV dvChoiceEnd)
      (hAssertZero (eLoad (eV dvI))) 120 (by decide) (by decide)
      (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl)
      wm1 om rem1 (cp + T) ce hwm1 ⟨trivial, trivial⟩ hlo_ev
      (fun w1 hf => ⟨trivial, by
        rw [evalHExpr_var, hf _ (by decide) (by decide), h1_ce]⟩)
      hfit hce_w Inv
      (fun n w1 w2 heq ⟨hn, hb, hi, hkp⟩ =>
        ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
          fun a ha h1 h2 => (heq a ha).symm.trans (hkp a ha h1 h2)⟩)
      (fun w2 h2 => by
        refine ⟨le_rfl, ?_, ?_, ?_⟩
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · intro a ha h1 h2'
          rw [h2 a ha, Function.update_of_ne (show a ≠ dvIBnd from h2'),
            Function.update_of_ne (show a ≠ dvI from h1)]
          exact hfr1 a ha)
      (fun n w' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
      (fun n w' o' r' hn_pos ⟨hn, hb, hi, hkp⟩ hw' hr' => by
        have hz : w' (ce - n) = 0 :=
          (hkp (ce - n) (by omega) (by omega) (by omega)).trans
            (hzero (ce - n) (by omega) (by omega))
        obtain ⟨wa, ra, heva, hra, hfra⟩ :=
          hRun_hAssertZero (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
            (e := eLoad (eV dvI)) (om := o') (rem := r') (by decide)
            (varsIn_of_bool h276 rfl) hw'
            ⟨trivial, ce - n, by rw [evalHExpr_var, hi], by omega⟩
            (by rw [evalHExpr_load (by rw [evalHExpr_var, hi]), hz])
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hra
        refine ⟨wa, o', ra, heva, by omega, hfra _ (by decide), hfra _ (by decide),
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), hfra _ (by decide), hb]
        · rw [Function.update_self, hi]; omega
        · intro a ha h1 h2'
          rw [Function.update_of_ne (show a ≠ dvI from h1), hfra a ha]
          exact hkp a ha h1 h2')
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have hom2 : om2 = om :=
    evalMemStmt_om_eq (by omega) rem1 _ wm1 om wm2 om2 rem2
      (hForRange_noStoreOut _ _ _ _ (hAssertZero_noStoreOut _)) hev2
  rw [hom2] at hev2
  have hev := hMemStmt_seq_eq (by omega) hwm hev1 hev2
  exact ⟨wm2, rem2, hev, by dsimp only [termEmitValidateCost]; omega,
    (evalMemStmt_props w R A u Dc (by omega) rem _ wm om wm2 om rem2 hev hwm).2,
    hI2.2.2.2⟩

private lemma evalRStmt_hTermEmitValidate_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (m : SeqMachine) (r rem cp ce T : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hcp : m.workMem dvChoicePtr = cp) (hce : m.workMem dvChoiceEnd = ce)
    (hT : m.workMem dvWUTot = T)
    (hcp300 : 300 ≤ cp) (hcp_le : cp ≤ ce)
    (hbad : ¬ (cp + T ≤ ce ∧ ∀ i, cp + T ≤ i → i < ce → m.workMem i = 0))
    (hrem : termEmitValidateCost (ce - cp) ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w hTermEmitValidate).instrCount < 2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false) (compileMemStmt w hTermEmitValidate) m r rem = none := by
  have hce_w : ce < 2 ^ w := hce ▸ hwm dvChoiceEnd
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  dsimp only [termEmitValidateCost] at hrem
  let limE : HExpr := eAdd (eSub (eV dvChoiceEnd) (eV dvChoicePtr)) (eC 1)
  let s0 : MemStmt := hAssertLt (eV dvWUTot) limE
  let sLoop : MemStmt :=
    hForRange dvI dvIBnd (eAdd (eV dvChoicePtr) (eV dvWUTot)) (eV dvChoiceEnd)
      (hAssertZero (eLoad (eV dvI)))
  have hlim_ev : evalHExpr w R A Dc m.workMem limE = some (ce - cp + 1) :=
    evalHExpr_add
      (evalHExpr_sub (by rw [evalHExpr_var, hce]) (by rw [evalHExpr_var, hcp])
        hce_w (by omega) hcp_le)
      (evalHExpr_const (by omega)) (by omega)
  by_cases hfit : cp + T ≤ ce
  · have hex : ∃ k, k < ce - (cp + T) ∧ m.workMem (cp + T + k) ≠ 0 := by
      by_contra hno
      apply hbad
      refine ⟨hfit, fun i h1 h2 => ?_⟩
      by_contra hne
      exact hno ⟨i - (cp + T), by omega, by rwa [show cp + T + (i - (cp + T)) = i by omega]⟩
    let k := Nat.find hex
    have hk_spec : k < ce - (cp + T) ∧ m.workMem (cp + T + k) ≠ 0 := Nat.find_spec hex
    have hk_min : ∀ j < k, m.workMem (cp + T + j) = 0 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨by omega, hne⟩
    obtain ⟨wm1, rem1, hev1, hrem1, hfr1⟩ :=
      hRun_hAssertLt (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
        (e₁ := eV dvWUTot) (e₂ := limE) (om := m.outMem) (rem := rem) (by decide)
        ⟨varsIn_of_bool h276 rfl, varsIn_of_bool h276 rfl⟩ hwm
        ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
        (by rw [evalHExpr_var, hT]) hlim_ev (by omega)
        (by dsimp only [limE, hExprCost]; omega)
    dsimp only [limE, hExprCost] at hrem1
    have hwm1 := (evalMemStmt_props w R A u Dc (by omega) rem _ m.workMem m.outMem wm1
      m.outMem rem1 hev1 hwm).2
    have hs0 : s0.AllSlotsLt (2 ^ w) :=
      hAssertLt_allSlotsLt w _ _ (by omega) (by decide)
        ⟨varsIn_of_bool h276 rfl, varsIn_of_bool h276 rfl⟩
    refine hReject_seq_right (by omega) s0 sLoop hs0 m r rem hwm hp hh hz hpc hev1 ?_
    intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hm1_eq _ hrem1' _
    have hm1_lt : ∀ a, m1.workMem a < 2 ^ w := hm1_eq ▸ hwm1
    have h1_cp : m1.workMem dvChoicePtr = cp := by
      rw [hm1_eq]; exact (hfr1 _ (by decide)).trans hcp
    have h1_ce : m1.workMem dvChoiceEnd = ce := by
      rw [hm1_eq]; exact (hfr1 _ (by decide)).trans hce
    have h1_T : m1.workMem dvWUTot = T := by
      rw [hm1_eq]; exact (hfr1 _ (by decide)).trans hT
    have hpcL : m1.pc + 5 * (compileMemStmt w sLoop).instrCount < 2 ^ w := by
      rw [hpc1]
      dsimp only [hTermEmitValidate, s0, sLoop, limE, compileMemStmt, RStmt.instrCount] at hpc ⊢
      omega
    let Inv : ℕ → (ℕ → ℕ) → Prop := fun n w' =>
      n ≤ ce - (cp + T) ∧ w' dvIBnd = ce ∧ w' dvI = ce - n ∧
      (∀ a, 32 ≤ a → a ≠ 78 → a ≠ 79 → w' a = m.workMem a)
    refine hReject_hForRange_at (by omega) (by omega) dvI dvIBnd
      ⟨by decide, by dsimp [dvI]; omega⟩ ⟨by decide, by dsimp [dvIBnd]; omega⟩ (by decide)
      (eAdd (eV dvChoicePtr) (eV dvWUTot)) (eV dvChoiceEnd) (hAssertZero (eLoad (eV dvI)))
      (hAssertZero_allSlotsLt w _ (by omega) (by decide) (varsIn_of_bool h276 rfl))
      120 120 (by decide) (by decide) (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl)
      m1 r1 rem1' k (cp + T) ce hm1_lt hp1 hh1 hz1 ⟨trivial, trivial⟩
      (evalHExpr_add (by rw [evalHExpr_var, h1_cp]) (by rw [evalHExpr_var, h1_T]) (by omega))
      (fun w1 hf => ⟨trivial, by
        rw [evalHExpr_var, hf _ (by decide) (by decide), h1_ce]⟩)
      hk_spec.1 hce_w Inv
      (fun n w1 w2 heq ⟨hn, hb, hi, hkp⟩ =>
        ⟨hn, (heq _ (by decide)).symm.trans hb, (heq _ (by decide)).symm.trans hi,
          fun a ha h1 h2 => (heq a ha).symm.trans (hkp a ha h1 h2)⟩)
      (fun w2 h2 => by
        refine ⟨le_rfl, ?_, ?_, ?_⟩
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]; omega
        · intro a ha h1 h2'
          rw [h2 a ha, Function.update_of_ne (show a ≠ dvIBnd from h2'),
            Function.update_of_ne (show a ≠ dvI from h1), hm1_eq]
          exact hfr1 a ha)
      (fun n w' ⟨hn, hb, hi, _⟩ => ⟨hb, hi, fun _ => by omega⟩)
      (fun n w' o' r' hn_gt ⟨hn, hb, hi, hkp⟩ hw' hr' => by
        have hidx_eq : ce - n = cp + T + (ce - n - (cp + T)) := by omega
        have hz0 : w' (ce - n) = 0 := by
          rw [hkp (ce - n) (by omega) (by omega) (by omega), hidx_eq]
          exact hk_min _ (by omega)
        obtain ⟨wa, ra, heva, hra, hfra⟩ :=
          hRun_hAssertZero (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
            (e := eLoad (eV dvI)) (om := o') (rem := r') (by decide)
            (varsIn_of_bool h276 rfl) hw'
            ⟨trivial, ce - n, by rw [evalHExpr_var, hi], by omega⟩
            (by rw [evalHExpr_load (by rw [evalHExpr_var, hi]), hz0])
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hra
        refine ⟨wa, o', ra, heva, by omega, hfra _ (by decide), hfra _ (by decide),
          by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), hfra _ (by decide), hb]
        · rw [Function.update_self, hi]; omega
        · intro a ha h1 h2'
          rw [Function.update_of_ne (show a ≠ dvI from h1), hfra a ha]
          exact hkp a ha h1 h2')
      (fun m2 r2 rem2 hp2 hh2 hz2 hm2_lt ⟨_, _, hi, hkp⟩ hrem2 hpc2 => by
        have hpos_eq : ce - (ce - (cp + T) - k) = cp + T + k := by omega
        have hi' : m2.workMem dvI = cp + T + k := hi.trans hpos_eq
        have hval_eq : m2.workMem (cp + T + k) = m.workMem (cp + T + k) :=
          hkp _ (by omega) (by omega) (by omega)
        exact hReject_hAssertZero (by omega) (e := eLoad (eV dvI))
          (val := m.workMem (cp + T + k)) (by decide) (varsIn_of_bool h276 rfl)
          m2 r2 rem2 hm2_lt hp2 hh2 hz2
          ⟨trivial, cp + T + k, by rw [evalHExpr_var, hi'], by omega⟩
          (by rw [evalHExpr_load (by rw [evalHExpr_var, hi']), hval_eq])
          hk_spec.2 (by dsimp only [hExprCost]; omega) hpc2)
      (by dsimp only [hExprCost]; omega) hpcL
  · have hpc0 : m.pc + 5 * (compileMemStmt w s0).instrCount < 2 ^ w := by
      dsimp only [hTermEmitValidate, s0, limE, compileMemStmt, RStmt.instrCount] at hpc ⊢
      omega
    have hrej := hReject_hAssertLt (R := R) (A := A) (u := u) (Dc := Dc) (by omega)
      (e₁ := eV dvWUTot) (e₂ := limE) (by decide)
      ⟨varsIn_of_bool h276 rfl, varsIn_of_bool h276 rfl⟩
      m r rem T (ce - cp + 1) hwm hp hh hz ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
      (by rw [evalHExpr_var, hT]) hlim_ev (by omega)
      (by dsimp only [limE, hExprCost]; omega) hpc0
    dsimp only [hTermEmitValidate]
    rw [compileMemStmt, evalRStmt_seq, hrej]

private lemma evalMemStmt_hTermSetConsts {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 1 ≤ w) :
    ∀ (ps : List (ℕ × ℕ)) (wm om : ℕ → ℕ) (rem : ℕ),
      (ps.map Prod.fst).Nodup →
      (∀ a, wm a < 2 ^ w) →
      18 * ps.length ≤ rem →
      ∃ wm',
        evalMemStmt w R A u Dc (hTermSetConsts ps) wm om rem =
          some (wm', om, rem - 18 * ps.length) ∧
        (∀ a, wm' a < 2 ^ w) ∧
        (∀ p ∈ ps, wm' p.1 = ramWordMask w p.2) ∧
        (∀ a, a ∉ ps.map Prod.fst → wm' a = wm a)
  | [], wm, om, rem, _, hwm, _ =>
    ⟨wm, by simp [hTermSetConsts, evalMemStmt], hwm,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | (d, v) :: rest, wm, om, rem, hnd, hwm, hrem => by
    obtain ⟨hd_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.length_cons] at hrem ⊢
    let wm1 := Function.update wm d (ramWordMask w v)
    have hev1 : evalMemStmt w R A u Dc (.setConst d v) wm om rem = some (wm1, om, rem - 18) := by
      simp only [evalMemStmt, show ¬ rem < 18 by omega, ↓reduceIte, wm1]
    have hwm1 : ∀ a, wm1 a < 2 ^ w := fun a => by
      dsimp only [wm1]
      by_cases ha : a = d
      · subst ha; rw [Function.update_self]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      · rw [Function.update_of_ne ha]; exact hwm a
    obtain ⟨wm', hev2, hwm', hvals, hfr⟩ :=
      evalMemStmt_hTermSetConsts hw rest wm1 om (rem - 18) hrest_nd hwm1 (by omega)
    have hrem_eq : rem - 18 - 18 * rest.length = rem - 18 * (rest.length + 1) := by omega
    rw [hrem_eq] at hev2
    refine ⟨wm', hMemStmt_seq_eq hw hwm hev1 hev2, hwm', fun p hp => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hpr
      · exact (hfr d hd_not).trans (Function.update_self d _ wm)
      · exact hvals p hpr
    · simp only [List.map_cons, List.mem_cons, not_or] at ha
      exact (hfr a ha.2).trans (Function.update_of_ne ha.1 _ wm)

private def EmitConstRegsOK (w R u16 kQ nLib tblDc0 lib0 : ℕ) (wm : ℕ → ℕ) : Prop :=
  let l := Nat.clog 2 (kQ + 2)
  let tblLen := (symTableBits kQ).length
  wm emitRegs.c1 = 1 ∧ wm emitRegs.c2 = 2 ∧ wm emitRegs.c3 = 3 ∧
  wm emitRegs.c6 = 6 ∧ wm emitRegs.c7 = 7 ∧
  wm emitRegs.cw = w ∧ wm emitRegs.cu16 = u16 ∧ wm emitRegs.cr = R ∧
  wm emitRegs.cvSymTM = vSymTM ∧ wm emitRegs.clen = l ∧
  wm emitRegs.chdrLen = ramWordMask w (3 * l + tblLen) ∧
  wm emitRegs.ctblDc = tblDc0 ∧ wm emitRegs.ctblLen = ramWordMask w tblLen ∧
  wm emitRegs.strieStart = 0 ∧ wm emitRegs.strieCount = 0 ∧
  wm emitRegs.slibStart = lib0 ∧ wm emitRegs.slibCount = nLib

private lemma emitConstRegsOK_frame {w R u16 kQ nLib tblDc0 lib0 : ℕ} {wm wm' : ℕ → ℕ}
    (h : EmitConstRegsOK w R u16 kQ nLib tblDc0 lib0 wm)
    (hfr : ∀ a, (100 ≤ a ∧ a ≤ 113) ∨ (121 ≤ a ∧ a ≤ 124) → wm' a = wm a) :
    EmitConstRegsOK w R u16 kQ nLib tblDc0 lib0 wm' := by
  rcases h with ⟨h1, h2, h3, h6, h7, hw, hu, hR, hv, hl, hh, htd, htl, hts, htc, hls, hlc⟩
  exact ⟨(hfr 100 (by omega)).trans h1, (hfr 101 (by omega)).trans h2,
    (hfr 102 (by omega)).trans h3, (hfr 103 (by omega)).trans h6,
    (hfr 104 (by omega)).trans h7, (hfr 105 (by omega)).trans hw,
    (hfr 106 (by omega)).trans hu, (hfr 107 (by omega)).trans hR,
    (hfr 108 (by omega)).trans hv, (hfr 110 (by omega)).trans hl,
    (hfr 111 (by omega)).trans hh, (hfr 112 (by omega)).trans htd,
    (hfr 113 (by omega)).trans htl, (hfr 121 (by omega)).trans hts,
    (hfr 122 (by omega)).trans htc, (hfr 123 (by omega)).trans hls,
    (hfr 124 (by omega)).trans hlc⟩

private lemma evalMemStmt_hTermEmitInitRegs {w R A u : ℕ} {Dc : ℕ → ℕ}
    {u16 kQ nLib tblDc0 lib0 : ℕ} {wm om : ℕ → ℕ} {rem : ℕ}
    (h276 : 276 ≤ 2 ^ w) (hwm : ∀ a, wm a < 2 ^ w)
    (hu_w : u16 < 2 ^ w) (hR_w : R < 2 ^ w) (hv_w : vSymTM < 2 ^ w)
    (hl_w : Nat.clog 2 (kQ + 2) < w) (hnl_w : nLib < 2 ^ w)
    (htdc : wm dvTblDc0 = tblDc0) (hlib : wm dvLibOff = lib0)
    (hrem : 400 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hTermEmitInitRegs w R u16 kQ nLib) wm om rem =
        some (wm', om, rem') ∧
      rem - 400 ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      EmitConstRegsOK w R u16 kQ nLib tblDc0 lib0 wm' ∧
      wm' emitRegs.sProc = 0 ∧ wm' emitRegs.sPos = 0 ∧ wm' emitRegs.sOutAddr = 0 ∧
      (∀ a, ¬ (100 ≤ a ∧ a < 150) → wm' a = wm a) := by
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  let ps := termEmitConstPairs w R u16 kQ nLib
  have hnd : (ps.map Prod.fst).Nodup := by
    simp only [ps, termEmitConstPairs, List.map_cons, List.map_nil, emitRegs]
    decide
  have hlen : ps.length = 18 := rfl
  obtain ⟨wm1, hev1, hwm1, hvals, hfr1⟩ :=
    evalMemStmt_hTermSetConsts (R := R) (A := A) (u := u) (Dc := Dc) hw1
      ps wm om rem hnd hwm (by rw [hlen]; omega)
  rw [hlen] at hev1
  have hps_in : ∀ a ∈ ps.map Prod.fst, 100 ≤ a ∧ a < 150 := by
    intro a ha
    simp only [ps, termEmitConstPairs, List.map_cons, List.map_nil, emitRegs,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  let wm2 := Function.update wm1 emitRegs.ctblDc (wm1 dvTblDc0)
  have hev2 : evalMemStmt w R A u Dc (.copy emitRegs.ctblDc dvTblDc0) wm1 om (rem - 324) =
      some (wm2, om, rem - 324 - 24) := by
    simp only [evalMemStmt, show ¬ rem - 324 < 24 by omega, ↓reduceIte, wm2]
  have hwm2 : ∀ a, wm2 a < 2 ^ w := fun a => by
    dsimp only [wm2]; by_cases ha : a = emitRegs.ctblDc
    · subst ha; rw [Function.update_self]; exact hwm1 _
    · rw [Function.update_of_ne ha]; exact hwm1 a
  let wm3 := Function.update wm2 emitRegs.slibStart (wm2 dvLibOff)
  have hev3 : evalMemStmt w R A u Dc (.copy emitRegs.slibStart dvLibOff) wm2 om
      (rem - 324 - 24) = some (wm3, om, rem - 324 - 24 - 24) := by
    simp only [evalMemStmt, show ¬ rem - 324 - 24 < 24 by omega, ↓reduceIte, wm3]
  have hwm3 : ∀ a, wm3 a < 2 ^ w := fun a => by
    dsimp only [wm3]; by_cases ha : a = emitRegs.slibStart
    · subst ha; rw [Function.update_self]; exact hwm2 _
    · rw [Function.update_of_ne ha]; exact hwm2 a
  have hget : ∀ d v, (d, v) ∈ ps → d ≠ 112 → d ≠ 123 → wm3 d = ramWordMask w v := by
    intro d v hmem h1 h2
    dsimp only [wm3, wm2, emitRegs]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    exact hvals (d, v) hmem
  have hmk : ∀ v, v < 2 ^ w → ramWordMask w v = v := fun v hv => Nat.mod_eq_of_lt hv
  have hw_w : w < 2 ^ w := Nat.lt_two_pow_self
  have h1_tdc : wm1 dvTblDc0 = tblDc0 :=
    (hfr1 _ fun h => by have := hps_in _ h; dsimp [dvTblDc0] at this; omega).trans htdc
  have h2_lib : wm2 dvLibOff = lib0 := by
    dsimp only [wm2, emitRegs]
    rw [Function.update_of_ne (by decide)]
    exact (hfr1 _ fun h => by have := hps_in _ h; dsimp [dvLibOff] at this; omega).trans hlib
  have hev := hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1 hev2 hev3)
  refine ⟨wm3, rem - 324 - 24 - 24, hev, by omega, hwm3, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [EmitConstRegsOK]
    rw [symTableBits_length]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hget emitRegs.c1 1 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.c2 2 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.c3 3 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.c6 6 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.c7 7 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.cw w (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ hw_w)
    · exact (hget emitRegs.cu16 u16 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ hu_w)
    · exact (hget emitRegs.cr R (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ hR_w)
    · exact (hget emitRegs.cvSymTM vSymTM (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ hv_w)
    · exact (hget emitRegs.clen (Nat.clog 2 (kQ + 2)) (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (lt_trans hl_w hw_w))
    · exact hget emitRegs.chdrLen _ (by simp [ps, termEmitConstPairs]) (by decide) (by decide)
    · dsimp only [wm3, wm2, emitRegs]
      rw [Function.update_of_ne (by decide), Function.update_self, h1_tdc]
    · exact hget emitRegs.ctblLen _ (by simp [ps, termEmitConstPairs]) (by decide) (by decide)
    · exact (hget emitRegs.strieStart 0 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · exact (hget emitRegs.strieCount 0 (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ (by omega))
    · dsimp only [wm3, emitRegs]; rw [Function.update_self, h2_lib]
    · exact (hget emitRegs.slibCount nLib (by simp [ps, termEmitConstPairs])
        (by decide) (by decide)).trans (hmk _ hnl_w)
  · exact (hget emitRegs.sProc 0 (by simp [ps, termEmitConstPairs])
      (by decide) (by decide)).trans (hmk _ (by omega))
  · exact (hget emitRegs.sPos 0 (by simp [ps, termEmitConstPairs])
      (by decide) (by decide)).trans (hmk _ (by omega))
  · exact (hget emitRegs.sOutAddr 0 (by simp [ps, termEmitConstPairs])
      (by decide) (by decide)).trans (hmk _ (by omega))
  · intro a ha
    dsimp only [wm3, wm2, emitRegs]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hfr1 a fun h => ha (hps_in a h)

/-! ### 6. Step 4a: `xIn` packing (`hTermCopyArc`, `hTermPackOut`, `hTermPackIn`, `hTermPackXIn`)
-/

private def TermCopyClob (a : ℕ) : Prop :=
  a = 82 ∨ a = 83 ∨ a = 89 ∨ a = 90 ∨ a = 240

private def TermPackSlotClob (a : ℕ) : Prop :=
  (80 ≤ a ∧ a ≤ 83) ∨ (88 ≤ a ∧ a ≤ 91) ∨ a = 240

private def TermPackClob (a : ℕ) : Prop :=
  (80 ≤ a ∧ a ≤ 83) ∨ (88 ≤ a ∧ a ≤ 91) ∨ (237 ≤ a ∧ a ≤ 240)

private lemma not_copyClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermCopyClob a := by
  dsimp only [TermCopyClob]; omega

private lemma not_packSlotClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermPackSlotClob a := by
  dsimp only [TermPackSlotClob]; omega

private lemma not_packClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermPackClob a := by
  dsimp only [TermPackClob]; omega

private lemma not_copyClob_of_packSlot {a : ℕ} (h : ¬ TermPackSlotClob a) : ¬ TermCopyClob a := by
  dsimp only [TermPackSlotClob, TermCopyClob] at h ⊢; omega

private lemma not_packSlotClob_of_pack {a : ℕ} (h : ¬ TermPackClob a) : ¬ TermPackSlotClob a := by
  dsimp only [TermPackClob, TermPackSlotClob] at h ⊢; omega

private lemma evalMemStmt_hTermCopyArc {w R A u : ℕ} {Dc : ℕ → ℕ}
    {wm om : ℕ → ℕ} {rem widthsP offPtr cp x0 cur arcIdx wd off : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hwp : wm dvCurWidths = widthsP) (htb : wm dvTermBase = offPtr)
    (hcp : wm dvChoicePtr = cp) (hx0 : wm dvTermSPtr = x0)
    (hcur : wm dvTmpD = cur) (ha : wm dvTmp1 = arcIdx)
    (hwd : wm (widthsP + arcIdx) = wd) (hoff : wm (offPtr + arcIdx) = off)
    (hcp300 : 300 ≤ cp) (hwp300 : 300 ≤ widthsP) (htb300 : 300 ≤ offPtr)
    (hsrc_le : cp + off + wd ≤ x0)
    (hwp_w : widthsP + arcIdx < 2 ^ w) (htb_w : offPtr + arcIdx < 2 ^ w)
    (hdst_w : x0 + cur + wd < 2 ^ w)
    (hrem : 600 + 500 * wd ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermCopyArc wm om rem = some (wm', om, rem') ∧
      rem - (600 + 500 * wd) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmpD = cur + wd ∧
      (∀ q < wd, wm' (x0 + cur + q) = wm (cp + off + q)) ∧
      (∀ a, 32 ≤ a → ¬ TermCopyClob a → ¬ (x0 + cur ≤ a ∧ a < x0 + cur + wd) → wm' a = wm a) := by
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  have hwa_ev : evalHExpr w R A Dc wm (eAdd (eV dvCurWidths) (eV dvTmp1)) =
      some (widthsP + arcIdx) :=
    evalHExpr_add (by rw [evalHExpr_var, hwp]) (by rw [evalHExpr_var, ha]) hwp_w
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp2)
      (e := eLoad (eAdd (eV dvCurWidths) (eV dvTmp1))) (om := om) (rem := rem) (by decide)
      (varsIn_of_bool h276 rfl) hwm ⟨⟨trivial, trivial⟩, widthsP + arcIdx, hwa_ev, by omega⟩
      (evalHExpr_load_eq hwa_ev hwd) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have h1_cp : wm1 dvChoicePtr = cp := (hfr1 _ (by decide) (by decide)).trans hcp
  have h1_tb : wm1 dvTermBase = offPtr := (hfr1 _ (by decide) (by decide)).trans htb
  have h1_a : wm1 dvTmp1 = arcIdx := (hfr1 _ (by decide) (by decide)).trans ha
  have h1_off : wm1 (offPtr + arcIdx) = off :=
    (hfr1 _ (by omega) (by dsimp [dvTmp2]; omega)).trans hoff
  have hoa_ev : evalHExpr w R A Dc wm1 (eAdd (eV dvTermBase) (eV dvTmp1)) =
      some (offPtr + arcIdx) :=
    evalHExpr_add (by rw [evalHExpr_var, h1_tb]) (by rw [evalHExpr_var, h1_a]) htb_w
  have hsrc_ev : evalHExpr w R A Dc wm1
      (eAdd (eV dvChoicePtr) (eLoad (eAdd (eV dvTermBase) (eV dvTmp1)))) = some (cp + off) :=
    evalHExpr_add (by rw [evalHExpr_var, h1_cp])
      (by rw [evalHExpr_load hoa_ev, h1_off]) (by omega)
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp3)
      (e := eAdd (eV dvChoicePtr) (eLoad (eAdd (eV dvTermBase) (eV dvTmp1))))
      (om := om) (rem := rem1) (by decide)
      (varsIn_of_bool h276 rfl) hwm1
      ⟨trivial, ⟨trivial, trivial⟩, offPtr + arcIdx, hoa_ev, by omega⟩ hsrc_ev
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have h2_wd : wm2 dvTmp2 = wd := (hfr2 _ (by decide) (by decide)).trans hv1
  have h2_x0 : wm2 dvTermSPtr = x0 :=
    (hfr2 _ (by decide) (by decide)).trans ((hfr1 _ (by decide) (by decide)).trans hx0)
  have h2_cur : wm2 dvTmpD = cur :=
    (hfr2 _ (by decide) (by decide)).trans ((hfr1 _ (by decide) (by decide)).trans hcur)
  let body : MemStmt :=
    hStore (eAdd (eAdd (eV dvTermSPtr) (eV dvTmpD)) (eV dvQ)) (eLoad (eAdd (eV dvTmp3) (eV dvQ)))
  let Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun k w' o' =>
    o' = om ∧ w' dvQ = k ∧ w' dvQBnd = wd ∧
    w' dvTmp2 = wd ∧ w' dvTmp3 = cp + off ∧ w' dvTermSPtr = x0 ∧ w' dvTmpD = cur ∧
    (∀ q < k, w' (x0 + cur + q) = wm (cp + off + q)) ∧
    (∀ a, 32 ≤ a → a ≠ 82 → a ≠ 83 → a ≠ 89 → a ≠ 90 →
      ¬ (x0 + cur ≤ a ∧ a < x0 + cur + k) → w' a = wm a)
  have hsum306 : (∑ _i : Fin wd, (306 : ℕ)) = wd * 306 := by simp
  obtain ⟨wm3, om3, rem3, hev3, hrem3, hwm3, hI3⟩ :=
    evalMemStmt_hForRange_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvQ dvQBnd dvTmp2
      ⟨by decide, by dsimp [dvQ]; omega⟩ ⟨by decide, by dsimp [dvTmp2]; omega⟩
      (by decide) (by decide) body wd (fun _ => 306) wm2 om rem2 hwm2 h2_wd Inv
      (fun k w1 w2 o' heq ⟨ho, hq, hb, hw', hs, hx, hc, hcp', hkp⟩ =>
        ⟨ho, (heq _ (by decide)).symm.trans hq, (heq _ (by decide)).symm.trans hb,
          (heq _ (by decide)).symm.trans hw', (heq _ (by decide)).symm.trans hs,
          (heq _ (by decide)).symm.trans hx, (heq _ (by decide)).symm.trans hc,
          fun q hqk => (heq _ (by omega)).symm.trans (hcp' q hqk),
          fun a ha h1 h2 h3 h4 hr => (heq a ha).symm.trans (hkp a ha h1 h2 h3 h4 hr)⟩)
      (fun w2 h2 => by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h2_wd]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hv2]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h2_x0]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h2_cur]
        · intro a ha h1 h2' h3 h4 _
          rw [h2 a ha, Function.update_of_ne (show a ≠ dvQBnd from h2'),
            Function.update_of_ne (show a ≠ dvQ from h1)]
          exact (hfr2 a ha h4).trans (hfr1 a ha h3))
      (fun _ _ _ hI => ⟨hI.2.1, hI.2.2.1⟩)
      (fun k hk w' o' r' ⟨ho, hq, hb, hwd', hs, hx, hc, hcp', hkp⟩ hw' hr' => by
        have hd_ev : evalHExpr w R A Dc w' (eAdd (eAdd (eV dvTermSPtr) (eV dvTmpD)) (eV dvQ)) =
            some (x0 + cur + k) :=
          evalHExpr_add
            (evalHExpr_add (by rw [evalHExpr_var, hx]) (by rw [evalHExpr_var, hc]) (by omega))
            (by rw [evalHExpr_var, hq]) (by omega)
        have hs_ev : evalHExpr w R A Dc w' (eAdd (eV dvTmp3) (eV dvQ)) = some (cp + off + k) :=
          evalHExpr_add (by rw [evalHExpr_var, hs]) (by rw [evalHExpr_var, hq]) (by omega)
        have hbit : w' (cp + off + k) = wm (cp + off + k) :=
          hkp _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨wa, ra, heva, hra, _, hva, hfra⟩ :=
          hDoStore (R := R) (A := A) (u := u) (Dc := Dc) hw1
            (addrE := eAdd (eAdd (eV dvTermSPtr) (eV dvTmpD)) (eV dvQ))
            (valE := eLoad (eAdd (eV dvTmp3) (eV dvQ)))
            (om := o') (rem := r') (by decide) (by decide)
            (varsIn_of_bool h276 rfl) (varsIn_of_bool h276 rfl) hw'
            ⟨⟨trivial, trivial⟩, trivial⟩
            ⟨⟨trivial, trivial⟩, cp + off + k, hs_ev, by omega⟩
            hd_ev (evalHExpr_load_eq hs_ev hbit) (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hra
        have hwa_q : wa dvQ = k := (hfra _ (by decide) (by dsimp [dvQ]; omega)).trans hq
        refine ⟨wa, o', ra, heva, by omega, hwa_q, ho, Function.update_self _ _ _, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [dvQBnd]; omega)).trans hb
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [dvTmp2]; omega)).trans hwd'
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [dvTmp3]; omega)).trans hs
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [dvTermSPtr]; omega)).trans hx
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [dvTmpD]; omega)).trans hc
        · intro q hqk
          rw [Function.update_of_ne (by dsimp [dvQ]; omega)]
          by_cases hqk' : q = k
          · subst hqk'; exact hva
          · rw [hfra _ (by omega) (by omega)]; exact hcp' q (by omega)
        · intro a ha h1 h2' h3 h4 hr
          rw [Function.update_of_ne (show a ≠ dvQ from h1), hfra a ha (by omega)]
          exact hkp a ha h1 h2' h3 h4 (by omega))
      (by rw [hsum306]; omega)
  rw [hsum306] at hrem3
  rcases hI3 with ⟨hom3, _, _, h3_wd, _, _, h3_cur, h3_cp, h3_kp⟩
  rw [hom3] at hev3
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4, hv4, hfr4⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmpD)
      (e := eAdd (eV dvTmpD) (eV dvTmp2))
      (om := om) (rem := rem3) (by decide) (varsIn_of_bool h276 rfl) hwm3
      ⟨trivial, trivial⟩
      (evalHExpr_add (evalHExpr_var_eq h3_cur) (evalHExpr_var_eq h3_wd) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  have hev : evalMemStmt w R A u Dc hTermCopyArc wm om rem = some (wm4, om, rem4) :=
    hMemStmt_mSeqList_cons hw1 _ _ wm om wm1 om _ _ rem rem1 rem4 hwm hev1
      (hMemStmt_mSeqList_cons hw1 _ _ wm1 om wm2 om _ _ rem1 rem2 rem4 hwm1 hev2
        (hMemStmt_mSeqList_cons hw1 _ _ wm2 om wm3 om _ _ rem2 rem3 rem4 hwm2 hev3
          (by simpa [mSeqList] using hev4)))
  refine ⟨wm4, rem4, hev, by omega, hwm4, hv4,
    fun q hq => (hfr4 _ (by omega) (by dsimp [dvTmpD]; omega)).trans (h3_cp q hq),
    fun a ha hnc hr => ?_⟩
  dsimp only [TermCopyClob] at hnc
  exact (hfr4 a ha (by dsimp [dvTmpD]; omega)).trans
    (h3_kp a ha (by omega) (by omega) (by omega) (by omega) hr)

private lemma evalMemStmt_hTermInArcIdx {w R A u : ℕ} {Dc : ℕ → ℕ}
    {wm om : ℕ → ℕ} {rem graphP nX d L ix ig h inX inH disp : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hgp : wm dvCurGraph = graphP) (hd : wm dvCurD = d)
    (htA : wm dvTmpA = 2 ^ L) (htB : wm dvTmpB = ix)
    (htC : wm dvTmpC = ig) (hj : wm dvJ = h)
    (hgp300 : 300 ≤ graphP)
    (hix : ix < nX) (hig : ig < 2 ^ L) (hh : h < d)
    (hinX : inX < nX) (hinH : inH < d) (hdisp : disp < 2 ^ L)
    (hgp_w : graphP + 6 * (nX * d) < 2 ^ w)
    (hnp_half : nX * 2 ^ L < 2 ^ (w - 1))
    (hnumA_w : nX * 2 ^ L * d < 2 ^ w)
    (he3 : wm (graphP + 6 * (ix * d + h) + 3) = inX)
    (he4 : wm (graphP + 6 * (ix * d + h) + 4) = inH)
    (he5 : wm (graphP + 6 * (ix * d + h) + 5) = disp)
    (hrem : 264 * w + 1266 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermInArcIdx wm om rem = some (wm', om, rem') ∧
      rem - (264 * w + 1266) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmp1 = (inX * 2 ^ L + (ig ^^^ disp)) * d + inH ∧
      (∀ a, 32 ≤ a → ¬ (88 ≤ a ∧ a ≤ 91) → wm' a = wm a) := by
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  have hw1 : 1 ≤ w := by omega
  have hhalf : 2 * 2 ^ (w - 1) = 2 ^ w := two_pow_pred_half hw1
  have h2L_pos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hnX_le : nX ≤ nX * 2 ^ L := Nat.le_mul_of_pos_right nX h2L_pos
  have hixh : ix * d + h < nX * d := mul_add_lt_mul hix hh
  have hinG : ig ^^^ disp < 2 ^ L := Nat.xor_lt_two_pow hig hdisp
  have hinPos : inX * 2 ^ L + (ig ^^^ disp) < nX * 2 ^ L := mul_add_lt_mul hinX hinG
  have hinArc : (inX * 2 ^ L + (ig ^^^ disp)) * d + inH < nX * 2 ^ L * d :=
    mul_add_lt_mul hinPos hinH
  set entry := graphP + 6 * (ix * d + h)
  -- 1. dvTmp1 := entry
  have hent_ev : evalHExpr w R A Dc wm
      (eAdd (eV dvCurGraph) (eMul (eAdd (eMul (eV dvCurD) (eV dvTmpB)) (eV dvJ)) (eC 6))) =
      some entry := by
    have hm1 : evalHExpr w R A Dc wm (eMul (eV dvCurD) (eV dvTmpB)) = some (d * ix) :=
      evalHExpr_mul (evalHExpr_var_eq hd) (evalHExpr_var_eq htB)
        (by rw [Nat.mul_comm]; omega) (by omega)
    rw [Nat.mul_comm d ix] at hm1
    have ha1 : evalHExpr w R A Dc wm (eAdd (eMul (eV dvCurD) (eV dvTmpB)) (eV dvJ)) =
        some (ix * d + h) := evalHExpr_add hm1 (evalHExpr_var_eq hj) (by omega)
    have hm2 : evalHExpr w R A Dc wm
        (eMul (eAdd (eMul (eV dvCurD) (eV dvTmpB)) (eV dvJ)) (eC 6)) =
        some ((ix * d + h) * 6) :=
      evalHExpr_mul ha1 (evalHExpr_const (by omega))
        (by rw [Nat.mul_comm]; omega) (by omega)
    rw [Nat.mul_comm _ 6] at hm2
    exact evalHExpr_add (evalHExpr_var_eq hgp) hm2 (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp1)
      (e := eAdd (eV dvCurGraph) (eMul (eAdd (eMul (eV dvCurD) (eV dvTmpB)) (eV dvJ)) (eC 6)))
      (om := om) (rem := rem) (by decide)
      (varsIn_of_bool h276 rfl) hwm ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩
      hent_ev (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  -- 2. dvTmp2 := wm (entry + 3) = inX
  have ha3 : evalHExpr w R A Dc wm1 (eAdd (eV dvTmp1) (eC 3)) = some (entry + 3) :=
    evalHExpr_add (evalHExpr_var_eq hv1) (evalHExpr_const (by omega)) (by omega)
  have h1_e3 : wm1 (entry + 3) = inX :=
    (hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans he3
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp2)
      (e := eLoad (eAdd (eV dvTmp1) (eC 3))) (om := om) (rem := rem1) (by decide)
      (varsIn_of_bool h276 rfl) hwm1 ⟨⟨trivial, trivial⟩, entry + 3, ha3, by omega⟩
      (evalHExpr_load_eq ha3 h1_e3) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  -- 3. dvTmp3 := wm (entry + 4) = inH
  have h2_t1 : wm2 dvTmp1 = entry := (hfr2 _ (by decide) (by decide)).trans hv1
  have ha4 : evalHExpr w R A Dc wm2 (eAdd (eV dvTmp1) (eC 4)) = some (entry + 4) :=
    evalHExpr_add (evalHExpr_var_eq h2_t1) (evalHExpr_const (by omega)) (by omega)
  have h2_e4 : wm2 (entry + 4) = inH :=
    (hfr2 _ (by omega) (by dsimp [dvTmp2]; omega)).trans
      ((hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans he4)
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3, hv3, hfr3⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp3)
      (e := eLoad (eAdd (eV dvTmp1) (eC 4))) (om := om) (rem := rem2) (by decide)
      (varsIn_of_bool h276 rfl) hwm2 ⟨⟨trivial, trivial⟩, entry + 4, ha4, by omega⟩
      (evalHExpr_load_eq ha4 h2_e4) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  -- 4. dvTmp4 := ig ^^^ wm (entry + 5)
  have h3_t1 : wm3 dvTmp1 = entry := (hfr3 _ (by decide) (by decide)).trans h2_t1
  have h3_ig : wm3 dvTmpC = ig :=
    (hfr3 _ (by decide) (by decide)).trans ((hfr2 _ (by decide) (by decide)).trans
      ((hfr1 _ (by decide) (by decide)).trans htC))
  have ha5 : evalHExpr w R A Dc wm3 (eAdd (eV dvTmp1) (eC 5)) = some (entry + 5) :=
    evalHExpr_add (evalHExpr_var_eq h3_t1) (evalHExpr_const (by omega)) (by omega)
  have h3_e5 : wm3 (entry + 5) = disp :=
    (hfr3 _ (by omega) (by dsimp [dvTmp3]; omega)).trans
      ((hfr2 _ (by omega) (by dsimp [dvTmp2]; omega)).trans
        ((hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans he5))
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4, hv4, hfr4⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp4)
      (e := eXor (eV dvTmpC) (eLoad (eAdd (eV dvTmp1) (eC 5))))
      (om := om) (rem := rem3) (by decide)
      (varsIn_of_bool h276 rfl) hwm3 ⟨trivial, ⟨trivial, trivial⟩, entry + 5, ha5, by omega⟩
      (evalHExpr_xor (evalHExpr_var_eq h3_ig) (evalHExpr_load_eq ha5 h3_e5))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  -- 5. dvTmp4 := 2^L * inX + inG
  have h4_tA : wm4 dvTmpA = 2 ^ L :=
    (hfr4 _ (by decide) (by decide)).trans ((hfr3 _ (by decide) (by decide)).trans
      ((hfr2 _ (by decide) (by decide)).trans ((hfr1 _ (by decide) (by decide)).trans htA)))
  have h4_t2 : wm4 dvTmp2 = inX :=
    (hfr4 _ (by decide) (by decide)).trans ((hfr3 _ (by decide) (by decide)).trans hv2)
  have hpos_ev : evalHExpr w R A Dc wm4 (eAdd (eMul (eV dvTmpA) (eV dvTmp2)) (eV dvTmp4)) =
      some (inX * 2 ^ L + (ig ^^^ disp)) := by
    have hm : evalHExpr w R A Dc wm4 (eMul (eV dvTmpA) (eV dvTmp2)) = some (2 ^ L * inX) :=
      evalHExpr_mul (evalHExpr_var_eq h4_tA) (evalHExpr_var_eq h4_t2)
        (by rw [Nat.mul_comm]; omega) (by omega)
    rw [Nat.mul_comm (2 ^ L) inX] at hm
    exact evalHExpr_add hm (evalHExpr_var_eq hv4) (by omega)
  obtain ⟨wm5, rem5, hev5, hrem5, hwm5, hv5, hfr5⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp4)
      (e := eAdd (eMul (eV dvTmpA) (eV dvTmp2)) (eV dvTmp4))
      (om := om) (rem := rem4) (by decide)
      (varsIn_of_bool h276 rfl) hwm4 ⟨⟨trivial, trivial⟩, trivial⟩ hpos_ev
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem5
  -- 6. dvTmp1 := d * inPos + inH
  have h5_d : wm5 dvCurD = d :=
    (hfr5 _ (by decide) (by decide)).trans ((hfr4 _ (by decide) (by decide)).trans
      ((hfr3 _ (by decide) (by decide)).trans ((hfr2 _ (by decide) (by decide)).trans
        ((hfr1 _ (by decide) (by decide)).trans hd))))
  have h5_t3 : wm5 dvTmp3 = inH :=
    (hfr5 _ (by decide) (by decide)).trans ((hfr4 _ (by decide) (by decide)).trans hv3)
  have harc_ev : evalHExpr w R A Dc wm5 (eAdd (eMul (eV dvCurD) (eV dvTmp4)) (eV dvTmp3)) =
      some ((inX * 2 ^ L + (ig ^^^ disp)) * d + inH) := by
    have hm : evalHExpr w R A Dc wm5 (eMul (eV dvCurD) (eV dvTmp4)) =
        some (d * (inX * 2 ^ L + (ig ^^^ disp))) :=
      evalHExpr_mul (evalHExpr_var_eq h5_d) (evalHExpr_var_eq hv5)
        (by rw [Nat.mul_comm]; omega) (by omega)
    rw [Nat.mul_comm d _] at hm
    exact evalHExpr_add hm (evalHExpr_var_eq h5_t3) (by omega)
  obtain ⟨wm6, rem6, hev6, hrem6, hwm6, hv6, hfr6⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp1)
      (e := eAdd (eMul (eV dvCurD) (eV dvTmp4)) (eV dvTmp3))
      (om := om) (rem := rem5) (by decide)
      (varsIn_of_bool h276 rfl) hwm5 ⟨⟨trivial, trivial⟩, trivial⟩ harc_ev
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem6
  have hev : evalMemStmt w R A u Dc hTermInArcIdx wm om rem = some (wm6, om, rem6) :=
    hMemStmt_mSeqList_cons hw1 _ _ wm om wm1 om _ _ rem rem1 rem6 hwm hev1
      (hMemStmt_mSeqList_cons hw1 _ _ wm1 om wm2 om _ _ rem1 rem2 rem6 hwm1 hev2
        (hMemStmt_mSeqList_cons hw1 _ _ wm2 om wm3 om _ _ rem2 rem3 rem6 hwm2 hev3
          (hMemStmt_mSeqList_cons hw1 _ _ wm3 om wm4 om _ _ rem3 rem4 rem6 hwm3 hev4
            (hMemStmt_mSeqList_cons hw1 _ _ wm4 om wm5 om _ _ rem4 rem5 rem6 hwm4 hev5
              (by simpa [mSeqList] using hev6)))))
  refine ⟨wm6, rem6, hev, by omega, hwm6, hv6, fun a ha hnc => ?_⟩
  exact (hfr6 a ha (by dsimp [dvTmp1]; omega)).trans
    ((hfr5 a ha (by dsimp [dvTmp4]; omega)).trans
      ((hfr4 a ha (by dsimp [dvTmp4]; omega)).trans
        ((hfr3 a ha (by dsimp [dvTmp3]; omega)).trans
          ((hfr2 a ha (by dsimp [dvTmp2]; omega)).trans
            (hfr1 a ha (by dsimp [dvTmp1]; omega))))))

private lemma evalMemStmt_hTermPackOut {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} (hd : 0 < cf.G.d)
    {wm0 wm om : ℕ → ℕ} {rem widthsP cp ce hp0 : ℕ}
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp300 : 300 ≤ cp) (hce_le : ce ≤ hp0)
    (hwp300 : 300 ≤ widthsP) (hwp_le : widthsP + cf.nX * 2 ^ cf.G.L * cf.G.d ≤ hp0)
    (hnp_half : cf.nX * 2 ^ cf.G.L < 2 ^ (w - 1))
    (hfit : cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ ce)
    (hbits : ∀ i, cp ≤ i → i < ce → wm0 i < 2)
    (hW : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm0 (widthsP + e.val) = b (canonArcEquiv cf hd e))
    (hOff : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm (hp0 + e.val) = finPrefixOff (fun i => b (canonArcEquiv cf hd i)) e)
    (hlow : ∀ a, 300 ≤ a → a < hp0 → wm a = wm0 a)
    (hD : wm dvCurD = cf.G.d) (hwp : wm dvCurWidths = widthsP)
    (hcp : wm dvChoicePtr = cp) (htb : wm dvTermBase = hp0)
    (hx0 : wm dvTermSPtr = hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d)
    (hI : wm dvI = ix.val * 2 ^ cf.G.L + ig.val) (hcur0 : wm dvTmpD = 0)
    (hx_w : hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d +
      (laneCanonSlots cf.G b).outTotal (cf.eX ix, (finVecEquiv cf.G.L).symm ig) < 2 ^ w)
    (hrem : 200 + cf.G.d * (66 * w + 1000) +
      500 * (laneCanonSlots cf.G b).outTotal (cf.eX ix, (finVecEquiv cf.G.L).symm ig) ≤ rem) :
    let numA := cf.nX * 2 ^ cf.G.L * cf.G.d
    let x0 := hp0 + numA
    let pos : cf.G.Pos := (cf.eX ix, (finVecEquiv cf.G.L).symm ig)
    let S := laneCanonSlots cf.G b
    let assign := termAssignEquiv (canonArcEquiv cf hd) b
      (fun j => decide (wm0 (cp + j.val) = 1))
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermPackOut wm om rem = some (wm', om, rem') ∧
      rem - (200 + cf.G.d * (66 * w + 1000) + 500 * S.outTotal pos) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' dvTmpD = S.outTotal pos ∧
      (∀ m (hm : m < S.outTotal pos),
        wm' (x0 + m) = if S.enc pos (fun e => assign e.1, fun e => assign e.1)
          ⟨m, lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩ then 1 else 0) ∧
      (∀ a, 32 ≤ a → ¬ TermPackSlotClob a →
        ¬ (x0 ≤ a ∧ a < x0 + S.outTotal pos) → wm' a = wm a) := by
  intro numA x0 pos S assign
  let posIdx := ix.val * 2 ^ cf.G.L + ig.val
  let cA := canonArcEquiv cf hd
  let arcW : Fin numA → ℕ := fun e => b (cA e)
  let outW : Fin cf.G.d → ℕ := fun h => b (cf.G.outArc pos h)
  let outTot := S.outTotal pos
  have hx0_eq : x0 = hp0 + numA := rfl
  change widthsP + numA ≤ hp0 at hwp_le
  change cp + ∑ e : Fin numA, arcW e ≤ ce at hfit
  change wm dvTermSPtr = x0 at hx0
  change wm dvI = posIdx at hI
  change x0 + outTot < 2 ^ w at hx_w
  change 200 + cf.G.d * (66 * w + 1000) + 500 * outTot ≤ rem at hrem
  have houtTot : outTot = ∑ h : Fin cf.G.d, outW h := rfl
  have hpos_lt : posIdx < cf.nX * 2 ^ cf.G.L := mul_add_lt_mul ix.isLt ig.isLt
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  let sc : Fin cf.G.d → ℕ := fun h => (66 * w + 810) + 500 * outW h
  have hsc_sum : ∑ h : Fin cf.G.d, sc h = cf.G.d * (66 * w + 810) + 500 * outTot := by
    dsimp only [sc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, houtTot]
  have hcost_le := packOut_cost_le w cf.G.d outTot
  let body : MemStmt :=
    .seq (hAssign dvTmp1 (eAdd (eMul (eV dvCurD) (eV dvI)) (eV dvJ))) hTermCopyArc
  let Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun k w' o' =>
    o' = om ∧ w' dvJ = k ∧ w' dvJBnd = cf.G.d ∧
    w' dvTmpD = finPrefixTake outW k ∧
    (∀ m (hm : m < finPrefixTake outW k),
      w' (x0 + m) = if S.enc pos (fun e => assign e.1, fun e => assign e.1)
        ⟨m, lt_of_lt_of_le (lt_of_lt_of_le hm (finPrefixTake_le_sum outW k))
          (Nat.le_add_right _ _)⟩ then 1 else 0) ∧
    (∀ a, 32 ≤ a → ¬ TermPackSlotClob a →
      ¬ (x0 ≤ a ∧ a < x0 + finPrefixTake outW k) → w' a = wm a)
  obtain ⟨wm', om', rem', hev, hrem', hwm', hIF⟩ :=
    evalMemStmt_hForRange_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvJ dvJBnd dvCurD
      ⟨by decide, by dsimp [dvJ]; omega⟩ ⟨by decide, by dsimp [dvCurD]; omega⟩
      (by decide) (by decide) body cf.G.d sc wm om rem hwm hD Inv
      (fun k w1 w2 o' heq ⟨ho, hj, hb, hc, hbits', hkp⟩ =>
        ⟨ho, (heq _ (by decide)).symm.trans hj, (heq _ (by decide)).symm.trans hb,
          (heq _ (by decide)).symm.trans hc,
          fun m hm => (heq _ (by omega)).symm.trans (hbits' m hm),
          fun a ha hnc hr => (heq a ha).symm.trans (hkp a ha hnc hr)⟩)
      (fun w2 h2 => by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hcur0, finPrefixTake_zero]
        · intro m hm; rw [finPrefixTake_zero] at hm; exact absurd hm (Nat.not_lt_zero _)
        · intro a ha hnc _
          rw [h2 a ha,
            Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide)),
            Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide))])
      (fun _ _ _ hI => ⟨hI.2.1, hI.2.2.1⟩)
      (fun k hk w' o' r' ⟨ho, hj, hb, hc, hbits', hkp⟩ hw' hr' => by
        let hFin : Fin cf.G.d := ⟨k, hk⟩
        have ha_lt : posIdx * cf.G.d + k < numA := mul_add_lt_mul hpos_lt hk
        let eFin : Fin numA := ⟨posIdx * cf.G.d + k, ha_lt⟩
        have hcA_eq : cA eFin = cf.G.outArc pos hFin := canonArcEquiv_apply cf hd ix ig hFin
        have hwd_eq : arcW eFin = outW hFin := congrArg b hcA_eq
        have hpt_s : finPrefixTake outW (k + 1) = finPrefixTake outW k + outW hFin :=
          finPrefixTake_succ outW hk
        have hpt_le : finPrefixTake outW (k + 1) ≤ outTot :=
          houtTot.symm ▸ finPrefixTake_le_sum outW (k + 1)
        have hr'_eq : (66 * w + 810) + 500 * outW hFin ≤ r' := hr'
        have hkeep_s : ∀ s, 32 ≤ s → ¬ TermPackSlotClob s → s < 300 → w' s = wm s :=
          fun s hs1 hs2 hs3 => hkp s hs1 hs2 (by omega)
        have hw_d : w' dvCurD = cf.G.d :=
          (hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hD
        have hw_i : w' dvI = posIdx :=
          (hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hI
        have ha_ev : evalHExpr w R A Dc w' (eAdd (eMul (eV dvCurD) (eV dvI)) (eV dvJ)) =
            some (posIdx * cf.G.d + k) := by
          have hm : evalHExpr w R A Dc w' (eMul (eV dvCurD) (eV dvI)) =
              some (cf.G.d * posIdx) :=
            evalHExpr_mul (evalHExpr_var_eq hw_d) (evalHExpr_var_eq hw_i)
              (by rw [Nat.mul_comm]; omega) (by omega)
          rw [Nat.mul_comm cf.G.d posIdx] at hm
          exact evalHExpr_add hm (evalHExpr_var_eq hj) (by omega)
        obtain ⟨wa, ra, heva, hra, hwa, hva, hfra⟩ :=
          hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp1)
            (e := eAdd (eMul (eV dvCurD) (eV dvI)) (eV dvJ))
            (om := o') (rem := r') (by decide)
            (varsIn_of_bool h276 rfl) hw' ⟨⟨trivial, trivial⟩, trivial⟩ ha_ev
            (by dsimp only [hExprCost]; omega)
        dsimp only [hExprCost] at hra
        have hwa_low : ∀ a, 300 ≤ a → a < x0 → wa a = wm a := fun a h1 h2 =>
          (hfra a (by omega) (by dsimp [dvTmp1]; omega)).trans
            (hkp a (by omega) (not_packSlotClob_ge h1) (by omega))
        have hwa_wd : wa (widthsP + (posIdx * cf.G.d + k)) = outW hFin := by
          rw [hwa_low _ (by omega) (by omega), hlow _ (by omega) (by omega)]
          exact (hW eFin).trans hwd_eq
        have hwa_off : wa (hp0 + (posIdx * cf.G.d + k)) = finPrefixOff arcW eFin := by
          rw [hwa_low _ (by omega) (by omega)]; exact hOff eFin
        have hoff_le : finPrefixOff arcW eFin + outW hFin ≤ ∑ e : Fin numA, arcW e :=
          hwd_eq ▸ finPrefixOff_add_le arcW eFin
        obtain ⟨wb, rb, hevb, hrb, _, hvb_cur, hvb_cp, hfrb⟩ :=
          evalMemStmt_hTermCopyArc (R := R) (A := A) (u := u) (Dc := Dc)
            (om := o') (rem := ra) hwa
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hwp))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans htb))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hcp))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hx0))
            ((hfra _ (by decide) (by decide)).trans hc) hva hwa_wd hwa_off
            hcp300 hwp300 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hwb_j : wb dvJ = k :=
          (hfrb _ (by decide) (by dsimp [TermCopyClob]; decide)
            (by dsimp [dvJ]; omega)).trans ((hfra _ (by decide) (by decide)).trans hj)
        refine ⟨wb, o', rb, hMemStmt_seq_eq hw1 hw' heva hevb,
          by change r' - ((66 * w + 810) + 500 * outW hFin) ≤ rb; omega,
          hwb_j, ho, Function.update_self _ _ _, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hfrb _ (by decide) (by dsimp [TermCopyClob]; decide)
            (by dsimp [dvJBnd]; omega)).trans ((hfra _ (by decide) (by decide)).trans hb)
        · rw [Function.update_of_ne (by decide), hvb_cur, hpt_s]
        · intro m hm
          rw [Function.update_of_ne (by dsimp [dvJ]; omega)]
          by_cases hlt : m < finPrefixTake outW k
          · rw [hfrb _ (by omega) (not_copyClob_ge (by omega)) (by omega),
              hfra _ (by omega) (by dsimp [dvTmp1]; omega)]
            exact hbits' m hlt
          · let l := m - finPrefixTake outW k
            have hl : l < outW hFin := by omega
            have hm_eq : m = finPrefixTake outW k + l := by omega
            have hmem_eq : wb (x0 + m) = wm0 (cp + (finPrefixOff arcW eFin + l)) := by
              rw [hm_eq, ← Nat.add_assoc, hvb_cp l hl, hwa_low _ (by omega) (by omega),
                hlow _ (by omega) (by omega), Nat.add_assoc]
            rw [hmem_eq]
            exact laneCanonSlots_enc_out_bit cA wm0 cp pos hFin eFin hcA_eq m l hl hm_eq _
              (hbits (cp + (finPrefixOff arcW eFin + l)) (by omega) (by omega))
        · intro a ha hnc hr
          rw [Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide)),
            hfrb a ha (not_copyClob_of_packSlot hnc) (by omega),
            hfra a ha (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide))]
          exact hkp a ha hnc (by omega))
      (by rw [hsc_sum]; exact le_trans hcost_le hrem)
  rw [hsc_sum] at hrem'
  rcases hIF with ⟨hom', _, _, hcurF, hbitsF, hkpF⟩
  rw [hom'] at hev
  have hfull : finPrefixTake outW cf.G.d = outTot :=
    (finPrefixTake_full outW).trans houtTot.symm
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost_le rem) hrem',
    hwm', hcurF.trans hfull,
    fun m hm => hbitsF m (hfull.symm ▸ hm),
    fun a ha hnc hr => hkpF a ha hnc (by rwa [hfull])⟩

private lemma evalMemStmt_hTermPackIn {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} (hd : 0 < cf.G.d)
    {wm0 wm om : ℕ → ℕ} {rem graphP widthsP cp ce hp0 : ℕ}
    (ix : Fin cf.nX) (ig : Fin (2 ^ cf.G.L))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp300 : 300 ≤ cp) (hce_le : ce ≤ hp0)
    (hgp300 : 300 ≤ graphP) (hgw : graphP + 6 * (cf.nX * cf.G.d) ≤ widthsP)
    (hwp_le : widthsP + cf.nX * 2 ^ cf.G.L * cf.G.d ≤ hp0)
    (hnp_half : cf.nX * 2 ^ cf.G.L < 2 ^ (w - 1))
    (hfit : cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ ce)
    (hbits : ∀ i, cp ≤ i → i < ce → wm0 i < 2)
    (hG : ∀ h : Fin cf.G.d,
      let entry := graphP + 6 * (ix.val * cf.G.d + h.val)
      let inA := cf.G.inBase (cf.eX ix) h
      wm0 (entry + 3) = (cf.eX.symm inA.1).val ∧
      wm0 (entry + 4) = inA.2.val ∧
      wm0 (entry + 5) = (finVecEquiv cf.G.L (cf.G.displ inA)).val)
    (hW : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm0 (widthsP + e.val) = b (canonArcEquiv cf hd e))
    (hOff : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm (hp0 + e.val) = finPrefixOff (fun i => b (canonArcEquiv cf hd i)) e)
    (hlow : ∀ a, 300 ≤ a → a < hp0 → wm a = wm0 a)
    (hD : wm dvCurD = cf.G.d) (hgp : wm dvCurGraph = graphP) (hwp : wm dvCurWidths = widthsP)
    (hcp : wm dvChoicePtr = cp) (htb : wm dvTermBase = hp0)
    (hx0 : wm dvTermSPtr = hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d)
    (htA : wm dvTmpA = 2 ^ cf.G.L) (htB : wm dvTmpB = ix.val) (htC : wm dvTmpC = ig.val)
    (hcur0 : wm dvTmpD =
      (laneCanonSlots cf.G b).outTotal (cf.eX ix, (finVecEquiv cf.G.L).symm ig))
    (hx_w : hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d +
      (laneCanonSlots cf.G b).nBits (cf.eX ix, (finVecEquiv cf.G.L).symm ig) < 2 ^ w)
    (hrem : 200 + cf.G.d * (264 * w + 2100) +
      500 * (laneCanonSlots cf.G b).inTotal (cf.eX ix, (finVecEquiv cf.G.L).symm ig) ≤ rem) :
    let numA := cf.nX * 2 ^ cf.G.L * cf.G.d
    let x0 := hp0 + numA
    let pos : cf.G.Pos := (cf.eX ix, (finVecEquiv cf.G.L).symm ig)
    let S := laneCanonSlots cf.G b
    let assign := termAssignEquiv (canonArcEquiv cf hd) b
      (fun j => decide (wm0 (cp + j.val) = 1))
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermPackIn wm om rem = some (wm', om, rem') ∧
      rem - (200 + cf.G.d * (264 * w + 2100) + 500 * S.inTotal pos) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ m (hm : m < S.inTotal pos),
        wm' (x0 + (S.outTotal pos + m)) = if S.enc pos (fun e => assign e.1, fun e => assign e.1)
          ⟨S.outTotal pos + m, Nat.add_lt_add_left hm _⟩ then 1 else 0) ∧
      (∀ a, 32 ≤ a → ¬ TermPackSlotClob a →
        ¬ (x0 + S.outTotal pos ≤ a ∧ a < x0 + S.nBits pos) → wm' a = wm a) := by
  intro numA x0 pos S assign
  let cA := canonArcEquiv cf hd
  let arcW : Fin numA → ℕ := fun e => b (cA e)
  let inW : Fin cf.G.d → ℕ := fun h => b (cf.G.inArc pos h)
  let outTot := S.outTotal pos
  let inTot := S.inTotal pos
  have hx0_eq : x0 = hp0 + numA := rfl
  have hinTot : inTot = ∑ h : Fin cf.G.d, inW h := rfl
  have hnBits : S.nBits pos = outTot + inTot := rfl
  change widthsP + numA ≤ hp0 at hwp_le
  change cp + ∑ e : Fin numA, arcW e ≤ ce at hfit
  change wm dvTermSPtr = x0 at hx0
  change wm dvTmpD = outTot at hcur0
  change x0 + (outTot + inTot) < 2 ^ w at hx_w
  change 200 + cf.G.d * (264 * w + 2100) + 500 * inTot ≤ rem at hrem
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  let sc : Fin cf.G.d → ℕ := fun h => (264 * w + 1866) + 500 * inW h
  have hsc_sum : ∑ h : Fin cf.G.d, sc h = cf.G.d * (264 * w + 1866) + 500 * inTot := by
    dsimp only [sc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, hinTot]
  have hcost_le := packIn_cost_le w cf.G.d inTot
  let Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun k w' o' =>
    o' = om ∧ w' dvJ = k ∧ w' dvJBnd = cf.G.d ∧
    w' dvTmpD = outTot + finPrefixTake inW k ∧
    (∀ m (hm : m < finPrefixTake inW k),
      w' (x0 + (outTot + m)) = if S.enc pos (fun e => assign e.1, fun e => assign e.1)
        ⟨outTot + m,
          Nat.add_lt_add_left (lt_of_lt_of_le hm (finPrefixTake_le_sum inW k)) _⟩
        then 1 else 0) ∧
    (∀ a, 32 ≤ a → ¬ TermPackSlotClob a →
      ¬ (x0 + outTot ≤ a ∧ a < x0 + outTot + finPrefixTake inW k) → w' a = wm a)
  obtain ⟨wm', om', rem', hev, hrem', hwm', hIF⟩ :=
    evalMemStmt_hForRange_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvJ dvJBnd dvCurD
      ⟨by decide, by dsimp [dvJ]; omega⟩ ⟨by decide, by dsimp [dvCurD]; omega⟩
      (by decide) (by decide) (.seq hTermInArcIdx hTermCopyArc) cf.G.d sc wm om rem hwm hD Inv
      (fun k w1 w2 o' heq ⟨ho, hj, hb, hc, hbits', hkp⟩ =>
        ⟨ho, (heq _ (by decide)).symm.trans hj, (heq _ (by decide)).symm.trans hb,
          (heq _ (by decide)).symm.trans hc,
          fun m hm => (heq _ (by omega)).symm.trans (hbits' m hm),
          fun a ha hnc hr => (heq a ha).symm.trans (hkp a ha hnc hr)⟩)
      (fun w2 h2 => by
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hcur0, finPrefixTake_zero, Nat.add_zero]
        · intro m hm; rw [finPrefixTake_zero] at hm; exact absurd hm (Nat.not_lt_zero _)
        · intro a ha hnc _
          rw [h2 a ha,
            Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide)),
            Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide))])
      (fun _ _ _ hI => ⟨hI.2.1, hI.2.2.1⟩)
      (fun k hk w' o' r' ⟨ho, hj, hb, hc, hbits', hkp⟩ hw' hr' => by
        let hFin : Fin cf.G.d := ⟨k, hk⟩
        let inA := cf.G.inBase (cf.eX ix) hFin
        let inX : Fin cf.nX := cf.eX.symm inA.1
        let inH : Fin cf.G.d := inA.2
        let disp : Fin (2 ^ cf.G.L) := finVecEquiv cf.G.L (cf.G.displ inA)
        let inG : Fin (2 ^ cf.G.L) :=
          ⟨ig.val ^^^ disp.val, Nat.xor_lt_two_pow ig.isLt disp.isLt⟩
        have ha_lt : (inX.val * 2 ^ cf.G.L + inG.val) * cf.G.d + inH.val < numA :=
          mul_add_lt_mul (mul_add_lt_mul inX.isLt inG.isLt) inH.isLt
        let eFin : Fin numA := ⟨(inX.val * 2 ^ cf.G.L + inG.val) * cf.G.d + inH.val, ha_lt⟩
        have hcA_eq : cA eFin = cf.G.inArc pos hFin := by
          have h1 : cA eFin = ((cf.eX inX, inH), (finVecEquiv cf.G.L).symm inG) :=
            canonArcEquiv_apply cf hd inX inG inH
          rw [h1]
          refine Prod.ext (Prod.ext (cf.eX.apply_symm_apply inA.1) rfl) ?_
          apply (finVecEquiv cf.G.L).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          change ig.val ^^^ disp.val =
            (finVecEquiv cf.G.L ((finVecEquiv cf.G.L).symm ig + cf.G.displ inA)).val
          rw [finVecEquiv_add, Equiv.apply_symm_apply]
        have hwd_eq : arcW eFin = inW hFin := congrArg b hcA_eq
        have hpt_s : finPrefixTake inW (k + 1) = finPrefixTake inW k + inW hFin :=
          finPrefixTake_succ inW hk
        have hpt_le : finPrefixTake inW (k + 1) ≤ inTot :=
          hinTot.symm ▸ finPrefixTake_le_sum inW (k + 1)
        have hr'_eq : (264 * w + 1866) + 500 * inW hFin ≤ r' := hr'
        have hkeep_s : ∀ s, 32 ≤ s → ¬ TermPackSlotClob s → s < 300 → w' s = wm s :=
          fun s hs1 hs2 hs3 => hkp s hs1 hs2 (by omega)
        have hkeep_low : ∀ a, 300 ≤ a → a < x0 → w' a = wm a :=
          fun a h1 h2 => hkp a (by omega) (not_packSlotClob_ge h1) (by omega)
        have hixh : ix.val * cf.G.d + k < cf.nX * cf.G.d := mul_add_lt_mul ix.isLt hk
        obtain ⟨hg3, hg4, hg5⟩ := hG hFin
        obtain ⟨wa, ra, heva, hra, hwa, hva, hfra⟩ :=
          evalMemStmt_hTermInArcIdx (R := R) (A := A) (u := u) (Dc := Dc)
            (om := o') (rem := r') hw'
            ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hgp)
            ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hD)
            ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans htA)
            ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans htB)
            ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans htC)
            hj hgp300 ix.isLt ig.isLt hk inX.isLt inH.isLt disp.isLt
            (by omega) hnp_half (show numA < 2 ^ w by omega)
            ((hkeep_low _ (by omega) (by omega)).trans ((hlow _ (by omega) (by omega)).trans hg3))
            ((hkeep_low _ (by omega) (by omega)).trans ((hlow _ (by omega) (by omega)).trans hg4))
            ((hkeep_low _ (by omega) (by omega)).trans ((hlow _ (by omega) (by omega)).trans hg5))
            (by omega)
        have hwa_low : ∀ a, 300 ≤ a → a < x0 → wa a = wm a := fun a h1 h2 =>
          (hfra a (by omega) (by omega)).trans (hkeep_low a h1 h2)
        have hwa_wd : wa (widthsP + eFin.val) = inW hFin := by
          rw [hwa_low _ (by omega) (by omega), hlow _ (by omega) (by omega)]
          exact (hW eFin).trans hwd_eq
        have hwa_off : wa (hp0 + eFin.val) = finPrefixOff arcW eFin := by
          rw [hwa_low _ (by omega) (by omega)]; exact hOff eFin
        have hoff_le : finPrefixOff arcW eFin + inW hFin ≤ ∑ e : Fin numA, arcW e :=
          hwd_eq ▸ finPrefixOff_add_le arcW eFin
        have hva' : wa dvTmp1 = eFin.val := hva
        obtain ⟨wb, rb, hevb, hrb, _, hvb_cur, hvb_cp, hfrb⟩ :=
          evalMemStmt_hTermCopyArc (R := R) (A := A) (u := u) (Dc := Dc)
            (om := o') (rem := ra) hwa
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hwp))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans htb))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hcp))
            ((hfra _ (by decide) (by decide)).trans
              ((hkeep_s _ (by decide) (by dsimp [TermPackSlotClob]; decide) (by decide)).trans hx0))
            ((hfra _ (by decide) (by decide)).trans hc) hva' hwa_wd hwa_off
            hcp300 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hwb_j : wb dvJ = k :=
          (hfrb _ (by decide) (by dsimp [TermCopyClob]; decide)
            (by dsimp [dvJ]; omega)).trans ((hfra _ (by decide) (by decide)).trans hj)
        refine ⟨wb, o', rb, hMemStmt_seq_eq hw1 hw' heva hevb,
          by change r' - ((264 * w + 1866) + 500 * inW hFin) ≤ rb; omega,
          hwb_j, ho, Function.update_self _ _ _, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hfrb _ (by decide) (by dsimp [TermCopyClob]; decide)
            (by dsimp [dvJBnd]; omega)).trans ((hfra _ (by decide) (by decide)).trans hb)
        · rw [Function.update_of_ne (by decide), hvb_cur, hpt_s, Nat.add_assoc]
        · intro m hm
          rw [Function.update_of_ne (by dsimp [dvJ]; omega)]
          by_cases hlt : m < finPrefixTake inW k
          · rw [hfrb _ (by omega) (not_copyClob_ge (by omega)) (by omega),
              hfra _ (by omega) (by omega)]
            exact hbits' m hlt
          · let l := m - finPrefixTake inW k
            have hl : l < inW hFin := by omega
            have haddr_eq : x0 + (outTot + m) = x0 + (outTot + finPrefixTake inW k) + l := by omega
            have hmem_eq : wb (x0 + (outTot + m)) = wm0 (cp + (finPrefixOff arcW eFin + l)) := by
              rw [haddr_eq, hvb_cp l hl, hwa_low _ (by omega) (by omega),
                hlow _ (by omega) (by omega), Nat.add_assoc]
            rw [hmem_eq]
            exact laneCanonSlots_enc_in_bit cA wm0 cp pos hFin eFin hcA_eq (outTot + m) l hl
              (by change outTot + m = outTot + finPrefixTake inW k + l; omega) _
              (hbits (cp + (finPrefixOff arcW eFin + l)) (by omega) (by omega))
        · intro a ha hnc hr
          rw [Function.update_of_ne (fun h => hnc (by rw [h]; dsimp [TermPackSlotClob]; decide)),
            hfrb a ha (not_copyClob_of_packSlot hnc) (by omega),
            hfra a ha (fun h => hnc (Or.inr (Or.inl h)))]
          exact hkp a ha hnc (by omega))
      (by rw [hsc_sum]; exact le_trans hcost_le hrem)
  rw [hsc_sum] at hrem'
  rcases hIF with ⟨hom', _, _, _, hbitsF, hkpF⟩
  rw [hom'] at hev
  have hfull : finPrefixTake inW cf.G.d = inTot :=
    (finPrefixTake_full inW).trans hinTot.symm
  exact ⟨wm', rem', hev, le_trans (Nat.sub_le_sub_left hcost_le rem) hrem',
    hwm', fun m hm => hbitsF m (hfull.symm ▸ hm),
    fun a ha hnc hr => hkpF a ha hnc (by rw [hfull]; rw [hnBits] at hr; omega)⟩

private lemma evalMemStmt_hTermPackXIn {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    (hd : 0 < cf.G.d) {wm0 wm om : ℕ → ℕ} {rem cp ce hpLo hp0 : ℕ}
    (posIdx : Fin (cf.nX * 2 ^ cf.G.L))
    (hS : SymGraphMem wm0 cf b C hpLo) (hhp0 : wm0 dvHeap = hp0)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp300 : 300 ≤ cp) (hce_le : ce ≤ hpLo)
    (hfit : cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ ce)
    (hbits : ∀ i, cp ≤ i → i < ce → wm0 i < 2)
    (hOff : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm (hp0 + e.val) = finPrefixOff (fun i => b (canonArcEquiv cf hd i)) e)
    (hlow : ∀ a, 300 ≤ a → a < hp0 → wm a = wm0 a)
    (hD : wm dvCurD = cf.G.d) (hL : wm dvCurL = cf.G.L)
    (hgp : wm dvCurGraph = wm0 dvCurGraph) (hwp : wm dvCurWidths = wm0 dvCurWidths)
    (hcp : wm dvChoicePtr = cp) (htb : wm dvTermBase = hp0)
    (hx0 : wm dvTermSPtr = hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d)
    (hI : wm dvI = posIdx.val)
    (hx_w : hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d + (C.p (canonPosEquiv cf posIdx)).numIn < 2 ^ w)
    (hrem : 200 * w + 1000 + cf.G.d * (350 * w + 3200) +
      500 * (C.p (canonPosEquiv cf posIdx)).numIn ≤ rem) :
    let numA := cf.nX * 2 ^ cf.G.L * cf.G.d
    let x0 := hp0 + numA
    let pos := canonPosEquiv cf posIdx
    let assign := termAssignEquiv (canonArcEquiv cf hd) b
      (fun j => decide (wm0 (cp + j.val) = 1))
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermPackXIn wm om rem = some (wm', om, rem') ∧
      rem - (200 * w + 1000 + cf.G.d * (350 * w + 3200) + 500 * (C.p pos).numIn) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ m (hm : m < (C.p pos).numIn),
        wm' (x0 + m) = if (laneCanonSlots cf.G b).enc pos
          (fun e => assign e.1, fun e => assign e.1) (Fin.cast (C.numIn pos) ⟨m, hm⟩)
          then 1 else 0) ∧
      (∀ a, 32 ≤ a → ¬ TermPackClob a →
        ¬ (x0 ≤ a ∧ a < x0 + (C.p pos).numIn) → wm' a = wm a) := by
  intro numA x0 pos assign
  let numPos := cf.nX * 2 ^ cf.G.L
  let graphP := wm0 dvCurGraph
  let widthsP := wm0 dvCurWidths
  let S := laneCanonSlots cf.G b
  have hx0_eq : x0 = hp0 + numA := rfl
  change x0 + (C.p pos).numIn < 2 ^ w at hx_w
  change 200 * w + 1000 + cf.G.d * (350 * w + 3200) + 500 * (C.p pos).numIn ≤ rem at hrem
  have hgp_lo : hpLo ≤ graphP := hS.2.2.2.2.1
  have hgw : graphP + 6 * (cf.nX * cf.G.d) ≤ widthsP := hS.2.2.2.2.2.1
  have hwo : widthsP + numA ≤ wm0 dvCurOpsPtr := hS.2.2.2.2.2.2.1
  have hoh : wm0 dvCurOpsPtr + 4 * numPos ≤ hp0 := hhp0 ▸ hS.2.2.2.2.2.2.2.1
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  have hhalf : 2 * 2 ^ (w - 1) = 2 ^ w := two_pow_pred_half hw1
  have hnp_half : numPos < 2 ^ (w - 1) := by omega
  have hnX_pos : 0 < cf.nX := by
    by_contra h0
    have hnp0 : cf.nX * 2 ^ cf.G.L = 0 := by rw [Nat.eq_zero_of_not_pos h0, Nat.zero_mul]
    exact absurd (posIdx.isLt.trans_eq hnp0) (Nat.not_lt_zero _)
  have h2L_le : 2 ^ cf.G.L ≤ numPos := Nat.le_mul_of_pos_left _ hnX_pos
  have hL_lt : cf.G.L < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  let pair := canonFinMulEquiv cf.nX (2 ^ cf.G.L) (Nat.two_pow_pos _) posIdx
  let ix : Fin cf.nX := pair.1
  let ig : Fin (2 ^ cf.G.L) := pair.2
  have hidx_eq : posIdx.val = ix.val * 2 ^ cf.G.L + ig.val :=
    (congrArg Fin.val ((canonFinMulEquiv _ _ (Nat.two_pow_pos _)).symm_apply_apply posIdx)).symm
  have hpos_eq : pos = (cf.eX ix, (finVecEquiv cf.G.L).symm ig) := by
    have hp : posIdx = ⟨ix.val * 2 ^ cf.G.L + ig.val, mul_add_lt_mul ix.isLt ig.isLt⟩ :=
      Fin.ext hidx_eq
    dsimp only [pos]; rw [hp]; exact canonPosEquiv_apply cf ix ig
  have hnIn_eq : (C.p pos).numIn = S.nBits pos := C.numIn pos
  have hnBits_eq : S.nBits pos = S.outTotal pos + S.inTotal pos := rfl
  -- 1. dvTmpA := 1 <<< L = 2 ^ L
  have hshl_ev : evalHExpr w R A Dc wm (eShl (eC 1) (eV dvCurL)) = some (2 ^ cf.G.L) := by
    rw [evalHExpr_shl (evalHExpr_const (by omega)) (evalHExpr_var_eq hL) hL_lt,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmpA)
      (e := eShl (eC 1) (eV dvCurL)) (om := om) (rem := rem) (by decide)
      (varsIn_of_bool h276 rfl) hwm ⟨trivial, trivial⟩ hshl_ev
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  -- 2. dvTmpB := posIdx / 2^L = ix.val
  have h1_i : wm1 dvI = posIdx.val := (hfr1 _ (by decide) (by decide)).trans hI
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmpB)
      (e := eDiv (eV dvI) (eV dvTmpA)) (om := om) (rem := rem1) (by decide)
      (varsIn_of_bool h276 rfl) hwm1 ⟨trivial, trivial⟩
      (evalHExpr_div (evalHExpr_var_eq h1_i) (evalHExpr_var_eq hv1)
        (lt_trans posIdx.isLt hnp_half) (Nat.two_pow_pos _) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  -- 3. dvTmpC := posIdx % 2^L = ig.val
  have h2_i : wm2 dvI = posIdx.val := (hfr2 _ (by decide) (by decide)).trans h1_i
  have h2_tA : wm2 dvTmpA = 2 ^ cf.G.L := (hfr2 _ (by decide) (by decide)).trans hv1
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3, hv3, hfr3⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmpC)
      (e := eMod (eV dvI) (eV dvTmpA)) (om := om) (rem := rem2) (by decide)
      (varsIn_of_bool h276 rfl) hwm2 ⟨trivial, trivial⟩
      (evalHExpr_mod (evalHExpr_var_eq h2_i) (evalHExpr_var_eq h2_tA)
        (lt_trans posIdx.isLt hnp_half) (Nat.two_pow_pos _) (by omega))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  -- 4. dvTmpD := 0
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4, hv4, hfr4⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmpD) (e := eC 0)
      (om := om) (rem := rem3) (by decide)
      trivial hwm3 trivial (evalHExpr_const (Nat.two_pow_pos w))
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  have h4_keep : ∀ a, 32 ≤ a → ¬ (237 ≤ a ∧ a ≤ 240) → wm4 a = wm a := fun a ha hnc =>
    (hfr4 a ha (by dsimp [dvTmpD]; omega)).trans
      ((hfr3 a ha (by dsimp [dvTmpC]; omega)).trans
        ((hfr2 a ha (by dsimp [dvTmpB]; omega)).trans
          (hfr1 a ha (by dsimp [dvTmpA]; omega))))
  have hW : ∀ e : Fin numA, wm0 (widthsP + e.val) = b (canonArcEquiv cf hd e) :=
    fun e => symGraphMem_width_eq hS hd e
  have hcost_split :
      (200 + cf.G.d * (66 * w + 1000) + 500 * S.outTotal pos) +
      (200 + cf.G.d * (264 * w + 2100) + 500 * S.inTotal pos) + (192 * w + 450) ≤
      200 * w + 1000 + cf.G.d * (350 * w + 3200) + 500 * (C.p pos).numIn := by
    rw [hnIn_eq, hnBits_eq]
    exact packXIn_cost_le w cf.G.d (S.outTotal pos) (S.inTotal pos)
  have hcp_ce : cp ≤ ce := le_trans (Nat.le_add_right _ _) hfit
  have hgp300 : 300 ≤ graphP := le_trans hcp300 (le_trans hcp_ce (le_trans hce_le hgp_lo))
  have hwp300 : 300 ≤ widthsP := le_trans hgp300 (le_trans (Nat.le_add_right _ _) hgw)
  have hwp_hp0 : widthsP + numA ≤ hp0 := le_trans hwo (le_trans (Nat.le_add_right _ _) hoh)
  have hce_hp0 : ce ≤ hp0 :=
    le_trans hce_le (le_trans hgp_lo (le_trans (Nat.le_add_right _ _)
      (le_trans hgw (le_trans (Nat.le_add_right _ _) hwp_hp0))))
  -- 5. hTermPackOut
  obtain ⟨wm5, rem5, hev5, hrem5, hwm5, h5_cur, h5_bits, hfr5⟩ :=
    evalMemStmt_hTermPackOut (R := R) (A := A) (u := u) (Dc := Dc) hd
      (widthsP := widthsP) (cp := cp) (ce := ce) (hp0 := hp0) ix ig
      (om := om) (rem := rem4) hwm4 hcp300 hce_hp0 hwp300 hwp_hp0 hnp_half hfit hbits hW
      (fun e => (h4_keep _ (by omega) (by omega)).trans (hOff e))
      (fun a h1 h2 => (h4_keep a (by omega) (by omega)).trans (hlow a h1 h2))
      ((h4_keep _ (by decide) (by decide)).trans hD)
      ((h4_keep _ (by decide) (by decide)).trans hwp)
      ((h4_keep _ (by decide) (by decide)).trans hcp)
      ((h4_keep _ (by decide) (by decide)).trans htb)
      ((h4_keep _ (by decide) (by decide)).trans hx0)
      ((h4_keep _ (by decide) (by decide)).trans (hI.trans hidx_eq))
      hv4 (by change x0 + S.outTotal pos < 2 ^ w; omega)
      (by change 200 + cf.G.d * (66 * w + 1000) + 500 * S.outTotal pos ≤ rem4; omega)
  have h5_s : ∀ s, 32 ≤ s → ¬ TermPackSlotClob s → s < 300 → wm5 s = wm4 s :=
    fun s h1 h2 h3 => hfr5 s h1 h2 (by omega)
  -- 6. hTermPackIn
  obtain ⟨wm6, rem6, hev6, hrem6, hwm6, h6_bits, hfr6⟩ :=
    evalMemStmt_hTermPackIn (R := R) (A := A) (u := u) (Dc := Dc) hd
      (graphP := graphP) (widthsP := widthsP) (cp := cp) (ce := ce) (hp0 := hp0) ix ig
      (om := om) (rem := rem5) hwm5 hcp300 hce_hp0 hgp300 hgw hwp_hp0 hnp_half
      hfit hbits
      (fun h => let hg := hS.2.2.2.2.2.2.2.2.1 ix h; ⟨hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2⟩)
      hW
      (fun e => (hfr5 _ (by omega) (by dsimp [TermPackSlotClob]; omega) (by omega)).trans
        ((h4_keep _ (by omega) (by omega)).trans (hOff e)))
      (fun a h1 h2 => (hfr5 a (by omega) (by dsimp [TermPackSlotClob]; omega) (by omega)).trans
        ((h4_keep a (by omega) (by omega)).trans (hlow a h1 h2)))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvCurD]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans hD))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvCurGraph]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans hgp))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvCurWidths]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans hwp))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvChoicePtr]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans hcp))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvTermBase]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans htb))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvTermSPtr]; omega) (by decide)).trans
        ((h4_keep _ (by decide) (by decide)).trans hx0))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvTmpA]; omega) (by decide)).trans
        ((hfr4 _ (by decide) (by decide)).trans ((hfr3 _ (by decide) (by decide)).trans h2_tA)))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvTmpB]; omega) (by decide)).trans
        ((hfr4 _ (by decide) (by decide)).trans ((hfr3 _ (by decide) (by decide)).trans hv2)))
      ((h5_s _ (by decide) (by dsimp [TermPackSlotClob, dvTmpC]; omega) (by decide)).trans
        ((hfr4 _ (by decide) (by decide)).trans hv3))
      h5_cur (by change x0 + S.nBits pos < 2 ^ w; omega)
      (by
        change rem4 - (200 + cf.G.d * (66 * w + 1000) + 500 * S.outTotal pos) ≤ rem5 at hrem5
        change 200 + cf.G.d * (264 * w + 2100) + 500 * S.inTotal pos ≤ rem5
        omega)
  have hev : evalMemStmt w R A u Dc hTermPackXIn wm om rem = some (wm6, om, rem6) :=
    hMemStmt_mSeqList_cons hw1 _ _ wm om wm1 om _ _ rem rem1 rem6 hwm hev1
      (hMemStmt_mSeqList_cons hw1 _ _ wm1 om wm2 om _ _ rem1 rem2 rem6 hwm1 hev2
        (hMemStmt_mSeqList_cons hw1 _ _ wm2 om wm3 om _ _ rem2 rem3 rem6 hwm2 hev3
          (hMemStmt_mSeqList_cons hw1 _ _ wm3 om wm4 om _ _ rem3 rem4 rem6 hwm3 hev4
            (hMemStmt_mSeqList_cons hw1 _ _ wm4 om wm5 om _ _ rem4 rem5 rem6 hwm4 hev5
              (by simpa [mSeqList] using hev6)))))
  refine ⟨wm6, rem6, hev, ?_, hwm6, fun m hm => ?_, fun a ha hnc hr => ?_⟩
  · change rem4 - (200 + cf.G.d * (66 * w + 1000) + 500 * S.outTotal pos) ≤ rem5 at hrem5
    change rem5 - (200 + cf.G.d * (264 * w + 2100) + 500 * S.inTotal pos) ≤ rem6 at hrem6
    omega
  · by_cases hmo : m < S.outTotal pos
    · rw [hfr6 (x0 + m) (by omega) (by dsimp [TermPackSlotClob]; omega)
        (by change ¬ (x0 + S.outTotal pos ≤ x0 + m ∧ _); omega)]
      exact h5_bits m hmo
    · have hmi : m - S.outTotal pos < S.inTotal pos := by omega
      have hmeq : S.outTotal pos + (m - S.outTotal pos) = m := by omega
      have hb6 := h6_bits (m - S.outTotal pos) hmi
      have haddr : x0 + (S.outTotal pos + (m - S.outTotal pos)) = x0 + m := by omega
      change wm6 (x0 + (S.outTotal pos + (m - S.outTotal pos))) =
        if S.enc pos (fun e => assign e.1, fun e => assign e.1)
          ⟨S.outTotal pos + (m - S.outTotal pos), Nat.add_lt_add_left hmi _⟩
          then 1 else 0 at hb6
      rw [haddr] at hb6
      have hf : (⟨S.outTotal pos + (m - S.outTotal pos), Nat.add_lt_add_left hmi _⟩ :
          Fin (S.nBits pos)) = Fin.cast (C.numIn pos) ⟨m, hm⟩ := Fin.ext hmeq
      rw [hb6, hf]
  · dsimp only [TermPackClob] at hnc
    have hns : ¬ TermPackSlotClob a := by dsimp only [TermPackSlotClob]; omega
    exact (hfr6 a ha hns (by
      change ¬ (x0 + S.outTotal pos ≤ a ∧ a < x0 + S.nBits pos); omega)).trans
      ((hfr5 a ha hns (by
        change ¬ (x0 ≤ a ∧ a < x0 + S.outTotal pos); omega)).trans
        (h4_keep a ha (by omega)))

/-! ### 7. Step 4b: memory adapters, `hTermLoadJobRegs`, `hTermEmitOne`, and `hTermEmitLoop` -/

private lemma emitRegs_jobScratch_bounds :
    ∀ x ∈ emitRegs.jobScratch, (115 ≤ x ∧ x ≤ 117) ∨ (127 ≤ x ∧ x < 150) := by
  decide

private lemma flatLibMemOK_for_prog {w : ℕ} {lib : List TermCircuit} {lib0 jb0 : ℕ}
    {wm : ℕ → ℕ} (p : SymbolicTermProg) (hlib_eq : p.lib = lib)
    (hF : FlatLibMemOK lib lib0 wm) (hwm : ∀ a, wm a < 2 ^ w)
    (hlib300 : 300 ≤ lib0) (hlib_jb : lib0 + (flatLibWords lib lib0).length ≤ jb0)
    (hjb_w : jb0 < 2 ^ w) :
    ∃ gs0 : Fin p.lib.length → ℕ,
      lib0 + 2 * p.lib.length < 2 ^ w ∧
      (∀ i : Fin p.lib.length, gs0 i + 6 * symLibNG p i < 2 ^ w) ∧
      (∀ (i : Fin p.lib.length) (j : Fin (symLibNG p i)),
        (symLibGates p i j).1 < 2 ^ w ∧ (symLibGates p i j).2.1 < 2 ^ w) ∧
      (∀ i : Fin p.lib.length,
        wm (lib0 + 2 * i.val) = symLibNG p i ∧ wm (lib0 + 2 * i.val + 1) = gs0 i) ∧
      (∀ (i : Fin p.lib.length) (j : Fin (symLibNG p i)),
        wm (gs0 i + 6 * j.val) = (symLibGates p i j).1 ∧
        wm (gs0 i + 6 * j.val + 1) = (symLibGates p i j).2.1 ∧
        wm (gs0 i + 6 * j.val + 2) = (if (symLibGates p i j).2.2.1 then 1 else 0) ∧
        wm (gs0 i + 6 * j.val + 3) = (if (symLibGates p i j).2.2.2.1 then 1 else 0) ∧
        wm (gs0 i + 6 * j.val + 4) = (if (symLibGates p i j).2.2.2.2.1 then 1 else 0) ∧
        wm (gs0 i + 6 * j.val + 5) = (if (symLibGates p i j).2.2.2.2.2 then 1 else 0)) ∧
      (∀ m < 2 * p.lib.length, lib0 + m ∉ emitRegs.allSlots ∧ lib0 + m < jb0) ∧
      (∀ (i : Fin p.lib.length) (m : ℕ), m < 6 * symLibNG p i →
        gs0 i + m ∉ emitRegs.allSlots ∧ gs0 i + m < jb0) ∧
      (∑ i : Fin p.lib.length, symLibNG p i) = ∑ i : Fin lib.length, lib[i.val].gates.length := by
  cases p with
  | mk ni nh pl pt po =>
    dsimp only at hlib_eq ⊢
    subst hlib_eq
    have hlen := flatLibWords_length pl lib0
    have hgs_bnd : ∀ i : Fin pl.length,
        lib0 ≤ flatLibGS0 pl lib0 i ∧
        flatLibGS0 pl lib0 i + 6 * pl[i.val].gates.length ≤
          lib0 + (flatLibWords pl lib0).length := by
      intro i
      refine ⟨by dsimp only [flatLibGS0]; omega, ?_⟩
      have hsplit := list_flatMap_split_prefix pl.length
        (fun r => flatLibCktGateWords ⟨0, 0, pl, [], []⟩ r) i
      have hlen1 := congrArg List.length hsplit
      change (flatLibAllGateWords pl).length = _ at hlen1
      rw [flatLibAllGateWords_length] at hlen1
      simp only [List.length_append, List.length_flatMap, flatLibCktGateWords_length,
        symLibNG, Fin.getElem_fin] at hlen1
      dsimp only [flatLibGS0]
      rw [hlen]
      omega
    have hgs_mem : ∀ (i : Fin pl.length) (j : Fin (symLibNG ⟨ni, nh, pl, pt, po⟩ i)),
        let gs0 := flatLibGS0 pl lib0 i
        let g := symLibGates ⟨ni, nh, pl, pt, po⟩ i j
        wm (gs0 + 6 * j.val) = g.1 ∧ wm (gs0 + 6 * j.val + 1) = g.2.1 ∧
        wm (gs0 + 6 * j.val + 2) = (if g.2.2.1 then 1 else 0) ∧
        wm (gs0 + 6 * j.val + 3) = (if g.2.2.2.1 then 1 else 0) ∧
        wm (gs0 + 6 * j.val + 4) = (if g.2.2.2.2.1 then 1 else 0) ∧
        wm (gs0 + 6 * j.val + 5) = (if g.2.2.2.2.2 then 1 else 0) := by
      intro i j
      obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, heq0, heq1, heq2, heq3, heq4, heq5⟩ :=
        flatLibWords_gate ⟨ni, nh, pl, pt, po⟩ lib0 i j
      set base := flatLibGS0 pl lib0 i - lib0 + 6 * j.val
      have hbase : lib0 + base = flatLibGS0 pl lib0 i + 6 * j.val := by
        have := (hgs_bnd i).1; dsimp only [base]; omega
      have h0 := hF.words_eq ⟨base + 0, hb0⟩
      have h1 := hF.words_eq ⟨base + 1, hb1⟩
      have h2 := hF.words_eq ⟨base + 2, hb2⟩
      have h3 := hF.words_eq ⟨base + 3, hb3⟩
      have h4 := hF.words_eq ⟨base + 4, hb4⟩
      have h5 := hF.words_eq ⟨base + 5, hb5⟩
      simp only [Nat.add_zero] at h0
      rw [hbase] at h0
      rw [← Nat.add_assoc, hbase] at h1 h2 h3 h4 h5
      exact ⟨h0.trans heq0, h1.trans heq1, h2.trans heq2, h3.trans heq3,
        h4.trans heq4, h5.trans heq5⟩
    refine ⟨flatLibGS0 pl lib0, by omega,
      fun i => by have := (hgs_bnd i).2; dsimp only [symLibNG, Fin.getElem_fin]; omega,
      fun i j => by
        have hm := hgs_mem i j
        exact ⟨hm.1 ▸ hwm _, hm.2.1 ▸ hwm _⟩,
      fun i => by
        obtain ⟨heq1, heq2⟩ := flatLibWords_header pl lib0 i
        have h1 := hF.words_eq ⟨2 * i.val, by omega⟩
        have h2 := hF.words_eq ⟨2 * i.val + 1, by omega⟩
        rw [← Nat.add_assoc] at h2
        exact ⟨h1.trans heq1, h2.trans heq2⟩,
      hgs_mem,
      fun m hm => ⟨fun h => by have := emitRegs_bounds _ h; omega, by omega⟩,
      fun i m hm => by
        have hb := hgs_bnd i
        dsimp only [symLibNG, Fin.getElem_fin] at hm
        exact ⟨fun h => by have := emitRegs_bounds _ h; omega, by omega⟩,
      rfl⟩

private lemma symOpsMem_toEmit {w : ℕ} {wm : ℕ → ℕ} {ops0 lo hi jb0 : ℕ}
    (p : SymbolicTermProg) (arg0 : Fin p.ops.length → ℕ)
    (hO : SymOpsMem wm ops0 lo hi p.ops)
    (harg0 : ∀ i : Fin p.ops.length, arg0 i = wm (ops0 + 7 * i.val + 6))
    (hwm : ∀ a, wm a < 2 ^ w)
    (hlo300 : 300 ≤ lo) (hops_lo : lo ≤ ops0) (hops_hi : ops0 + 7 * p.ops.length ≤ hi)
    (hhi_jb : hi ≤ jb0) (hjb_w : jb0 < 2 ^ w) :
    let ops := symOpsOf p arg0
    let args := symOpArgsOf p arg0
    ops0 + 7 * p.ops.length < 2 ^ w ∧
    (∀ i : Fin p.ops.length, (ops i).2.2.2.2.2.2 + 2 * (ops i).2.2.2.2.2.1 < 2 ^ w) ∧
    (∀ i : Fin p.ops.length,
      (ops i).2.1 < 2 ^ w ∧ (ops i).2.2.2.1 < 2 ^ w ∧
      (if (ops i).1 = 0 then (ops i).2.2.1 < 2
        else (ops i).2.2.1 < 2 ^ w ∧ (ops i).2.2.2.2.1 < 2 ^ w) ∧
      ∀ j : Fin (ops i).2.2.2.2.2.1, (args i j).1 < 2 ^ w ∧ (args i j).2 < 2 ^ w) ∧
    (∀ i : Fin p.ops.length,
      wm (ops0 + 7 * i.val) = (ops i).1 ∧
      wm (ops0 + 7 * i.val + 1) = (ops i).2.1 ∧
      wm (ops0 + 7 * i.val + 2) = (ops i).2.2.1 ∧
      wm (ops0 + 7 * i.val + 3) = (ops i).2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 4) = (ops i).2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 5) = (ops i).2.2.2.2.2.1 ∧
      wm (ops0 + 7 * i.val + 6) = (ops i).2.2.2.2.2.2) ∧
    (∀ (i : Fin p.ops.length) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2) ∧
    (∀ m < 7 * p.ops.length, ops0 + m ∉ emitRegs.allSlots ∧ ops0 + m < jb0) ∧
    (∀ (i : Fin p.ops.length) (m : ℕ), m < 2 * (ops i).2.2.2.2.2.1 →
      (ops i).2.2.2.2.2.2 + m ∉ emitRegs.allSlots ∧ (ops i).2.2.2.2.2.2 + m < jb0) ∧
    (∑ i : Fin p.ops.length, (ops i).2.2.2.2.2.1) = termEmitProgArgs p := by
  intro ops args
  have hargs_mem : ∀ (i : Fin p.ops.length) (j : Fin (ops i).2.2.2.2.2.1),
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val) = (args i j).1 ∧
      wm ((ops i).2.2.2.2.2.2 + 2 * j.val + 1) = (args i j).2 := by
    intro i ⟨jv, hjv⟩
    have hi' := hO i
    cases hop : p.ops[i.val] with
    | s1Repeat _ _ _ _ _ => simp [SymOpMem, hop] at hi'
    | repeatBlock cnt isX tag as =>
      simp only [SymOpMem, hop] at hi'
      have hj_lt : jv < as.length := by
        simpa [ops, symOpsOf, Fin.getElem_fin, hop] using hjv
      have ha := hi'.2.2.2.2.2.2.2.2.2 ⟨jv, hj_lt⟩
      have harg_eq : args i ⟨jv, hjv⟩ = as[jv]'hj_lt := by
        simp only [args, symOpArgsOf, Fin.getElem_fin, hop, symOpArgsList]
      have hptr_eq : (ops i).2.2.2.2.2.2 = wm (ops0 + 7 * i.val + 6) := by
        simp only [ops, symOpsOf, Fin.getElem_fin, hop, harg0 i]
      rw [harg_eq, hptr_eq]
      exact ha
  refine ⟨by omega, ?_, ?_, ?_, hargs_mem,
    fun m hm => ⟨fun h => by have := emitRegs_bounds _ h; omega, by omega⟩, ?_, ?_⟩
  · intro i
    have hi' := hO i
    cases hop : p.ops[i.val] with
    | s1Repeat _ _ _ _ _ => simp [SymOpMem, hop] at hi'
    | repeatBlock cnt isX tag as =>
      simp only [SymOpMem, hop] at hi'
      simp only [ops, symOpsOf, Fin.getElem_fin, hop, harg0 i]
      omega
  · intro i
    have hi' := hO i
    cases hop : p.ops[i.val] with
    | s1Repeat _ _ _ _ _ => simp [SymOpMem, hop] at hi'
    | repeatBlock cnt isX tag as =>
      simp only [SymOpMem, hop] at hi'
      rcases hi' with ⟨rfl, _, w1, _, w3, _, _, _, _, _⟩
      refine ⟨?_, ?_, ?_, fun j => ?_⟩
      · simp only [ops, symOpsOf, Fin.getElem_fin, hop]; exact w1 ▸ hwm _
      · simp only [ops, symOpsOf, Fin.getElem_fin, hop]; exact w3 ▸ hwm _
      · simp [ops, symOpsOf, Fin.getElem_fin, hop]
      · have hm := hargs_mem i j
        exact ⟨hm.1 ▸ hwm _, hm.2 ▸ hwm _⟩
  · intro i
    have hi' := hO i
    cases hop : p.ops[i.val] with
    | s1Repeat _ _ _ _ _ => simp [SymOpMem, hop] at hi'
    | repeatBlock cnt isX tag as =>
      simp only [SymOpMem, hop] at hi'
      rcases hi' with ⟨rfl, w0, w1, w2, w3, w4, w5, _, _, _⟩
      simp only [ops, symOpsOf, Fin.getElem_fin, hop, Bool.false_eq_true, ↓reduceIte]
      exact ⟨w0, w1, w2, w3, w4, w5, (harg0 i).symm⟩
  · intro i m hm
    have hi' := hO i
    cases hop : p.ops[i.val] with
    | s1Repeat _ _ _ _ _ => simp [SymOpMem, hop] at hi'
    | repeatBlock cnt isX tag as =>
      simp only [SymOpMem, hop] at hi'
      simp only [ops, symOpsOf, Fin.getElem_fin, hop, harg0 i] at hm ⊢
      exact ⟨fun h => by have := emitRegs_bounds _ h; omega, by omega⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases hop : p.ops[i.val] <;> simp [ops, symOpsOf, symOpArgsList, Fin.getElem_fin, hop]

private def TermLoadClob (a : ℕ) : Prop :=
  a = 88 ∨ a = 114 ∨ a = 118 ∨ a = 119 ∨ a = 120 ∨ a = 125 ∨ a = 126

private lemma not_loadClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermLoadClob a := by
  dsimp only [TermLoadClob]; omega

private lemma evalMemStmt_hTermLoadJobRegs {w R A u : ℕ} {Dc : ℕ → ℕ}
    {wm om : ℕ → ℕ} {rem opsP posIdx x0 numIn numHid ops0 nOps : ℕ}
    (hwm : ∀ a, wm a < 2 ^ w)
    (hop : wm dvCurOpsPtr = opsP) (hI : wm dvI = posIdx) (hx0 : wm dvTermSPtr = x0)
    (hop300 : 300 ≤ opsP) (hrow_w : opsP + 4 * posIdx + 4 ≤ 2 ^ w)
    (hx_w : x0 + numIn < 2 ^ w)
    (hr0 : wm (opsP + 4 * posIdx) = numIn)
    (hr1 : wm (opsP + 4 * posIdx + 1) = numHid)
    (hr2 : wm (opsP + 4 * posIdx + 2) = ops0)
    (hr3 : wm (opsP + 4 * posIdx + 3) = nOps)
    (hrem : 70 * w + 900 ≤ rem) :
    ∃ wm' rem',
      evalMemStmt w R A u Dc hTermLoadJobRegs wm om rem = some (wm', om, rem') ∧
      rem - (70 * w + 900) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      wm' emitRegs.snumIn = numIn ∧ wm' emitRegs.sNumHid = numHid ∧
      wm' emitRegs.sopsStart = ops0 ∧ wm' emitRegs.sopsCount = nOps ∧
      wm' emitRegs.sxInStart = x0 ∧ wm' emitRegs.cjbStart = x0 + numIn ∧
      (∀ a, 32 ≤ a → ¬ TermLoadClob a → wm' a = wm a) := by
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw1 : 1 ≤ w := by have := nine_le_of_276_le_two_pow h276; omega
  have hhalf : 2 * 2 ^ (w - 1) = 2 ^ w := two_pow_pred_half hw1
  set row := opsP + 4 * posIdx
  have hrow_ev : evalHExpr w R A Dc wm (eAdd (eV dvCurOpsPtr) (eMul (eV dvI) (eC 4))) =
      some row := by
    have hm : evalHExpr w R A Dc wm (eMul (eV dvI) (eC 4)) = some (posIdx * 4) :=
      evalHExpr_mul (evalHExpr_var_eq hI) (evalHExpr_const (by omega))
        (by rw [Nat.mul_comm]; omega) (by omega)
    rw [Nat.mul_comm posIdx 4] at hm
    exact evalHExpr_add (evalHExpr_var_eq hop) hm (by omega)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, hv1, hfr1⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := dvTmp1)
      (e := eAdd (eV dvCurOpsPtr) (eMul (eV dvI) (eC 4)))
      (om := om) (rem := rem) (by decide)
      (varsIn_of_bool h276 rfl) hwm ⟨trivial, ⟨trivial, trivial⟩⟩ hrow_ev
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem1
  have h1_r0 : wm1 row = numIn := (hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans hr0
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hv2, hfr2⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.snumIn)
      (e := eLoad (eV dvTmp1)) (om := om) (rem := rem1) (by decide)
      (varsIn_of_bool h276 rfl) hwm1 ⟨trivial, row, evalHExpr_var_eq hv1, by omega⟩
      (evalHExpr_load_eq (evalHExpr_var_eq hv1) h1_r0)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem2
  have h2_t1 : wm2 dvTmp1 = row := (hfr2 _ (by decide) (by decide)).trans hv1
  have ha1 : evalHExpr w R A Dc wm2 (eAdd (eV dvTmp1) (eC 1)) = some (row + 1) :=
    evalHExpr_add (evalHExpr_var_eq h2_t1) (evalHExpr_const (by omega)) (by omega)
  have h2_r1 : wm2 (row + 1) = numHid :=
    (hfr2 _ (by omega) (by dsimp [emitRegs]; omega)).trans
      ((hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans hr1)
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3, hv3, hfr3⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.sNumHid)
      (e := eLoad (eAdd (eV dvTmp1) (eC 1))) (om := om) (rem := rem2) (by decide)
      (varsIn_of_bool h276 rfl) hwm2 ⟨⟨trivial, trivial⟩, row + 1, ha1, by omega⟩
      (evalHExpr_load_eq ha1 h2_r1) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem3
  have h3_t1 : wm3 dvTmp1 = row := (hfr3 _ (by decide) (by decide)).trans h2_t1
  have ha2 : evalHExpr w R A Dc wm3 (eAdd (eV dvTmp1) (eC 2)) = some (row + 2) :=
    evalHExpr_add (evalHExpr_var_eq h3_t1) (evalHExpr_const (by omega)) (by omega)
  have h3_r2 : wm3 (row + 2) = ops0 :=
    (hfr3 _ (by omega) (by dsimp [emitRegs]; omega)).trans
      ((hfr2 _ (by omega) (by dsimp [emitRegs]; omega)).trans
        ((hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans hr2))
  obtain ⟨wm4, rem4, hev4, hrem4, hwm4, hv4, hfr4⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.sopsStart)
      (e := eLoad (eAdd (eV dvTmp1) (eC 2))) (om := om) (rem := rem3) (by decide)
      (varsIn_of_bool h276 rfl) hwm3 ⟨⟨trivial, trivial⟩, row + 2, ha2, by omega⟩
      (evalHExpr_load_eq ha2 h3_r2) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem4
  have h4_t1 : wm4 dvTmp1 = row := (hfr4 _ (by decide) (by decide)).trans h3_t1
  have ha3 : evalHExpr w R A Dc wm4 (eAdd (eV dvTmp1) (eC 3)) = some (row + 3) :=
    evalHExpr_add (evalHExpr_var_eq h4_t1) (evalHExpr_const (by omega)) (by omega)
  have h4_r3 : wm4 (row + 3) = nOps :=
    (hfr4 _ (by omega) (by dsimp [emitRegs]; omega)).trans
      ((hfr3 _ (by omega) (by dsimp [emitRegs]; omega)).trans
        ((hfr2 _ (by omega) (by dsimp [emitRegs]; omega)).trans
          ((hfr1 _ (by omega) (by dsimp [dvTmp1]; omega)).trans hr3)))
  obtain ⟨wm5, rem5, hev5, hrem5, hwm5, hv5, hfr5⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.sopsCount)
      (e := eLoad (eAdd (eV dvTmp1) (eC 3))) (om := om) (rem := rem4) (by decide)
      (varsIn_of_bool h276 rfl) hwm4 ⟨⟨trivial, trivial⟩, row + 3, ha3, by omega⟩
      (evalHExpr_load_eq ha3 h4_r3) (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem5
  have h5_x0 : wm5 dvTermSPtr = x0 :=
    (hfr5 _ (by decide) (by decide)).trans ((hfr4 _ (by decide) (by decide)).trans
      ((hfr3 _ (by decide) (by decide)).trans ((hfr2 _ (by decide) (by decide)).trans
        ((hfr1 _ (by decide) (by decide)).trans hx0))))
  obtain ⟨wm6, rem6, hev6, hrem6, hwm6, hv6, hfr6⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.sxInStart)
      (e := eV dvTermSPtr) (om := om) (rem := rem5) (by decide)
      (varsIn_of_bool h276 rfl) hwm5 trivial (evalHExpr_var_eq h5_x0)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem6
  have h6_x0 : wm6 dvTermSPtr = x0 := (hfr6 _ (by decide) (by decide)).trans h5_x0
  have h6_ni : wm6 emitRegs.snumIn = numIn :=
    (hfr6 _ (by decide) (by decide)).trans ((hfr5 _ (by decide) (by decide)).trans
      ((hfr4 _ (by decide) (by decide)).trans ((hfr3 _ (by decide) (by decide)).trans hv2)))
  obtain ⟨wm7, rem7, hev7, hrem7, hwm7, hv7, hfr7⟩ :=
    hDoAssign (R := R) (A := A) (u := u) (Dc := Dc) hw1 (dst := emitRegs.cjbStart)
      (e := eAdd (eV dvTermSPtr) (eV emitRegs.snumIn)) (om := om) (rem := rem6) (by decide)
      (varsIn_of_bool h276 rfl) hwm6 ⟨trivial, trivial⟩
      (evalHExpr_add (evalHExpr_var_eq h6_x0) (evalHExpr_var_eq h6_ni) hx_w)
      (by dsimp only [hExprCost]; omega)
  dsimp only [hExprCost] at hrem7
  have hev : evalMemStmt w R A u Dc hTermLoadJobRegs wm om rem = some (wm7, om, rem7) :=
    hMemStmt_mSeqList_cons hw1 _ _ wm om wm1 om _ _ rem rem1 rem7 hwm hev1
      (hMemStmt_mSeqList_cons hw1 _ _ wm1 om wm2 om _ _ rem1 rem2 rem7 hwm1 hev2
        (hMemStmt_mSeqList_cons hw1 _ _ wm2 om wm3 om _ _ rem2 rem3 rem7 hwm2 hev3
          (hMemStmt_mSeqList_cons hw1 _ _ wm3 om wm4 om _ _ rem3 rem4 rem7 hwm3 hev4
            (hMemStmt_mSeqList_cons hw1 _ _ wm4 om wm5 om _ _ rem4 rem5 rem7 hwm4 hev5
              (hMemStmt_mSeqList_cons hw1 _ _ wm5 om wm6 om _ _ rem5 rem6 rem7 hwm5 hev6
                (by simpa [mSeqList] using hev7))))))
  refine ⟨wm7, rem7, hev, by omega, hwm7,
    (hfr7 _ (by decide) (by decide)).trans h6_ni,
    (hfr7 _ (by decide) (by decide)).trans ((hfr6 _ (by decide) (by decide)).trans
      ((hfr5 _ (by decide) (by decide)).trans ((hfr4 _ (by decide) (by decide)).trans hv3))),
    (hfr7 _ (by decide) (by decide)).trans ((hfr6 _ (by decide) (by decide)).trans
      ((hfr5 _ (by decide) (by decide)).trans hv4)),
    (hfr7 _ (by decide) (by decide)).trans ((hfr6 _ (by decide) (by decide)).trans hv5),
    (hfr7 _ (by decide) (by decide)).trans hv6,
    hv7, fun a ha hnc => ?_⟩
  dsimp only [TermLoadClob] at hnc
  exact (hfr7 a ha (by dsimp [emitRegs]; omega)).trans
    ((hfr6 a ha (by dsimp [emitRegs]; omega)).trans
      ((hfr5 a ha (by dsimp [emitRegs]; omega)).trans
        ((hfr4 a ha (by dsimp [emitRegs]; omega)).trans
          ((hfr3 a ha (by dsimp [emitRegs]; omega)).trans
            ((hfr2 a ha (by dsimp [emitRegs]; omega)).trans
              (hfr1 a ha (by dsimp [dvTmp1]; omega)))))))

private def TermOneClob (a : ℕ) : Prop :=
  (80 ≤ a ∧ a ≤ 83) ∨ (88 ≤ a ∧ a ≤ 91) ∨ (114 ≤ a ∧ a ≤ 120) ∨
    (125 ≤ a ∧ a < 150) ∨ (237 ≤ a ∧ a ≤ 240)

private lemma not_oneClob_ge {a : ℕ} (h : 300 ≤ a) : ¬ TermOneClob a := by
  dsimp only [TermOneClob]; omega

private lemma not_emitSlots_of_ge300 {a : ℕ} (h : 300 ≤ a) : a ∉ emitRegs.allSlots :=
  fun hm => by have := emitRegs_bounds a hm; omega

private lemma const_reg_facts {a : ℕ}
    (h : (100 ≤ a ∧ a ≤ 113) ∨ (121 ≤ a ∧ a ≤ 124)) :
    32 ≤ a ∧ a ≠ 78 ∧ a ≠ 79 ∧ a < 300 ∧
      ¬ TermLoadClob a ∧ ¬ TermPackClob a ∧ ¬ TermOneClob a := by
  dsimp only [TermLoadClob, TermPackClob, TermOneClob]; omega

private lemma not_oneClob_split {a : ℕ} (h : ¬ TermOneClob a) :
    a ∉ emitRegs.jobScratch ∧ ¬ TermLoadClob a ∧ ¬ TermPackClob a := by
  dsimp only [TermOneClob, TermLoadClob, TermPackClob] at h ⊢
  exact ⟨fun hm => by have := emitRegs_jobScratch_bounds a hm; omega, by omega, by omega⟩

private lemma not_prefixClob_78_79 {a : ℕ} (h : ¬ TermPrefixClob a) : a ≠ 78 ∧ a ≠ 79 := by
  dsimp only [TermPrefixClob] at h; omega

private lemma not_termEmitClob_split {a : ℕ} (h : ¬ TermEmitClob a) :
    a ≠ 78 ∧ a ≠ 79 ∧ ¬ TermOneClob a ∧ ¬ TermPrefixClob a ∧ ¬ (100 ≤ a ∧ a < 150) := by
  dsimp only [TermEmitClob, TermOneClob, TermPrefixClob] at h ⊢; omega

private lemma termEmit_tot_cost_le (w numPos d rc l tblLen nLib sumG
    sNI sJB sOP sAR sumSc : ℕ)
    (hsc : sumSc + numPos * 174 ≤
      numPos * (4700 + 700 * w + d * (350 * w + 3200) + 260 * tblLen +
        (100 * w + 1500 * l + 1500) * (2 + nLib + sumG)) +
      500 * sNI + 580 * sJB +
      (100 * w + 1500 * l + 1500) * (sNI + sOP + sAR)) :
    termEmitPrefixCost w (numPos * d) + termEmitValidateCost rc + 400 +
      (126 + sumSc + numPos * 174) ≤
      termEmitCost w numPos d rc l tblLen nLib sumG sNI sJB sOP sAR := by
  dsimp only [termEmitCost, termEmitRejectCost]; omega

private lemma termEmitOne_cost_split (w d l tblLen nLib sumG ni jbLen nOps nArgs : ℕ) :
    (200 * w + 1000 + d * (350 * w + 3200) + 500 * ni) +
      (70 * w + 900) +
      (2400 + 400 * w + 580 * jbLen + 260 * tblLen +
        (100 * w + 1500 * l + 1500) * (2 + ni + nLib + sumG + nOps + nArgs)) ≤
      termEmitJobCost w d l tblLen nLib sumG ni jbLen nOps nArgs := by
  dsimp only [termEmitJobCost]; omega

private lemma evalMemStmt_hTermEmitOne {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    (hd : 0 < cf.G.d) {u16 kQ tblDc0 lib0 cp ce hpLo hp0 maxNIn maxJbLen : ℕ}
    (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w)
    (hRu16 : R * (u16 + 1) < 2 ^ w) (hR_pos : 0 < R)
    (hl_w : Nat.clog 2 (kQ + 2) < w) (hv_w : vSymTM < 2 ^ w)
    (hDc_fit : tblDc0 + (symTableBits kQ).length ≤ R * A)
    (hDc_w : tblDc0 + (symTableBits kQ).length < 2 ^ w)
    (hDc_bits : ∀ m : ℕ, m < (symTableBits kQ).length →
      Dc (tblDc0 + m) = if (symTableBits kQ).getD m false then 1 else 0)
    {wm0 wm om : ℕ → ℕ} {rem : ℕ} (st : ℕ × ℕ × (ℕ → ℕ → Bool))
    (posIdx : Fin (cf.nX * 2 ^ cf.G.L))
    (hS : SymGraphMem wm0 cf b C hpLo) (hhp0 : wm0 dvHeap = hp0)
    (hLib : FlatLibMemOK lib lib0 wm0)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hcp300 : 300 ≤ cp) (hce_lib : ce ≤ lib0)
    (hlib_lo : lib0 + (flatLibWords lib lib0).length ≤ hpLo)
    (hfit : cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ ce)
    (hbits : ∀ i, cp ≤ i → i < ce → wm0 i < 2)
    (hmax_in : (C.p (canonPosEquiv cf posIdx)).numIn ≤ maxNIn)
    (hmax_jb : symTotalLen (C.p (canonPosEquiv cf posIdx)) kQ ≤ maxJbLen)
    (hhp_w : hp0 + termEmitHeapSz (cf.nX * 2 ^ cf.G.L) cf.G.d maxNIn maxJbLen < 2 ^ w)
    (hjb_u : 1 + w + symTotalLen (C.p (canonPosEquiv cf posIdx)) kQ ≤ u16)
    (hst_p : st.1 < R) (hst_pos : st.2.1 ≤ u16)
    (arg0 : Fin (C.p (canonPosEquiv cf posIdx)).ops.length → ℕ)
    (harg0 : ∀ j, arg0 j = wm0 (wm0 (wm0 dvCurOpsPtr + 4 * posIdx.val + 2) + 7 * j.val + 6))
    (hfit_step : (packJobsStep w u16 st
      (bridgeSymJobBits C kQ (canonPosEquiv cf posIdx)
        (termAssignEquiv (canonArcEquiv cf hd) b (fun j => decide (wm0 (cp + j.val) = 1)))
        arg0)).1 < R)
    (hConst : EmitConstRegsOK w R u16 kQ lib.length tblDc0 lib0 wm)
    (hProc : wm emitRegs.sProc = st.1) (hPos : wm emitRegs.sPos = st.2.1)
    (hOA : wm emitRegs.sOutAddr = st.1 + R * st.2.1)
    (hom : ∀ p < R, ∀ j < u16, om (p + R * j) = if st.2.2 p j then 1 else 0)
    (hOff : ∀ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      wm (hp0 + e.val) = finPrefixOff (fun i => b (canonArcEquiv cf hd i)) e)
    (hlow : ∀ a, 300 ≤ a → a < hp0 → wm a = wm0 a)
    (hD : wm dvCurD = cf.G.d) (hL : wm dvCurL = cf.G.L)
    (hgp : wm dvCurGraph = wm0 dvCurGraph) (hwp : wm dvCurWidths = wm0 dvCurWidths)
    (hop : wm dvCurOpsPtr = wm0 dvCurOpsPtr)
    (hcp : wm dvChoicePtr = cp) (htb : wm dvTermBase = hp0)
    (hx0 : wm dvTermSPtr = hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d)
    (hI : wm dvI = posIdx.val)
    (hrem : termEmitJobCost w cf.G.d (Nat.clog 2 (kQ + 2)) (symTableBits kQ).length
      lib.length (termEmitLibGates lib)
      (C.p (canonPosEquiv cf posIdx)).numIn
      (symTotalLen (C.p (canonPosEquiv cf posIdx)) kQ)
      (C.p (canonPosEquiv cf posIdx)).ops.length
      (termEmitProgArgs (C.p (canonPosEquiv cf posIdx))) ≤ rem) :
    let pos := canonPosEquiv cf posIdx
    let p := C.p pos
    let x0 := hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d
    let assign := termAssignEquiv (canonArcEquiv cf hd) b
      (fun j => decide (wm0 (cp + j.val) = 1))
    let jb := bridgeSymJobBits C kQ pos assign arg0
    let st' := packJobsStep w u16 st jb
    ∃ wm' om' rem',
      evalMemStmt w R A u Dc hTermEmitOne wm om rem = some (wm', om', rem') ∧
      rem - termEmitJobCost w cf.G.d (Nat.clog 2 (kQ + 2)) (symTableBits kQ).length
        lib.length (termEmitLibGates lib)
        p.numIn (symTotalLen p kQ) p.ops.length (termEmitProgArgs p) ≤ rem' ∧
      wm' emitRegs.sProc = st'.1 ∧ wm' emitRegs.sPos = st'.2.1 ∧
      wm' emitRegs.sOutAddr = st'.1 + R * st'.2.1 ∧
      (∀ a, 32 ≤ a → ¬ TermOneClob a →
        ¬ (x0 ≤ a ∧ a < x0 + maxNIn + maxJbLen) → wm' a = wm a) ∧
      (∀ q < R, ∀ j < u16, om' (q + R * j) = if st'.2.2 q j then 1 else 0) := by
  intro pos p x0 assign jb st'
  let numPos := cf.nX * 2 ^ cf.G.L
  let numA := numPos * cf.G.d
  let opsP := wm0 dvCurOpsPtr
  let l := Nat.clog 2 (kQ + 2)
  let tmTbl := symTableBits kQ
  let sumG := termEmitLibGates lib
  let jbLen := symTotalLen p kQ
  change p.numIn ≤ maxNIn at hmax_in
  change jbLen ≤ maxJbLen at hmax_jb
  change hp0 + (numA + maxNIn + maxJbLen) < 2 ^ w at hhp_w
  change 1 + w + jbLen ≤ u16 at hjb_u
  change termEmitJobCost w cf.G.d l tmTbl.length lib.length sumG
    p.numIn jbLen p.ops.length (termEmitProgArgs p) ≤ rem at hrem
  have hgp_lo : hpLo ≤ wm0 dvCurGraph := hS.2.2.2.2.1
  have hgw : wm0 dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ wm0 dvCurWidths := hS.2.2.2.2.2.1
  have hwo : wm0 dvCurWidths + numA ≤ opsP := hS.2.2.2.2.2.2.1
  have hoh : opsP + 4 * numPos ≤ hp0 := hhp0 ▸ hS.2.2.2.2.2.2.2.1
  obtain ⟨hlib300, _, hop300, hhp300, hce_lo, _, hlib_hp0, hx0_w, h276⟩ :=
    termEmit_layout_bounds hcp300 (le_trans (Nat.le_add_right _ _) hfit) hce_lib hlib_lo
      hgp_lo hgw hwo hoh hhp_w
  have hhp_x0 : hp0 ≤ x0 := Nat.le_add_right hp0 numA
  have hx0_300 : 300 ≤ x0 := le_trans hhp300 hhp_x0
  have hhp0_w : hp0 < 2 ^ w := lt_of_le_of_lt hhp_x0 hx0_w
  obtain ⟨hx_w, hjb_end_w, hx_le_end, hjb_le_end⟩ :=
    termEmit_jb_bounds hmax_in hmax_jb hhp_w
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  have hw1 : 1 ≤ w := le_trans (by decide) hw9
  have hw4 : 4 ≤ w := le_trans (by decide) hw9
  have hcs := termEmitOne_cost_split w cf.G.d l tmTbl.length lib.length sumG
    p.numIn jbLen p.ops.length (termEmitProgArgs p)
  have hcs_rem := le_trans hcs hrem
  -- 1. Pack xIn into [x0, x0 + p.numIn)
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, h1_x, hfr1⟩ :=
    evalMemStmt_hTermPackXIn (R := R) (A := A) (u := u) (Dc := Dc) hd
      (om := om) (rem := rem) posIdx
      hS hhp0 hwm hcp300 hce_lo hfit hbits hOff hlow hD hL hgp hwp hcp htb hx0 hI
      hx_w (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hcs_rem)
  change rem - (200 * w + 1000 + cf.G.d * (350 * w + 3200) + 500 * p.numIn) ≤ rem1 at hrem1
  change ∀ a, 32 ≤ a → ¬ TermPackClob a → ¬ (x0 ≤ a ∧ a < x0 + p.numIn) → wm1 a = wm a at hfr1
  have hrem1_need := sub_rem_of_le3 hcs_rem hrem1
  -- 2. Load per-job emitRegs
  obtain ⟨hr0, hr1, hops_lo, hops_hi, hOpsMem0, hr3⟩ := symGraphMem_to_opsArrMem hS posIdx
  rw [hhp0] at hops_hi hOpsMem0
  let ops0 := wm0 (opsP + 4 * posIdx.val + 2)
  change opsP + 4 * numPos ≤ ops0 at hops_lo
  change ops0 + 7 * p.ops.length ≤ hp0 at hops_hi
  have h1_low : ∀ a, 300 ≤ a → a < hp0 → wm1 a = wm0 a := fun a h1 h2 =>
    (hfr1 a (ge32_of_ge300 h1) (not_packClob_ge h1)
      (not_range_lt (lt_of_lt_of_le h2 hhp_x0))).trans (hlow a h1 h2)
  have h1_s : ∀ s, 32 ≤ s → ¬ TermPackClob s → s < 300 → wm1 s = wm s := fun s h1 h2 h3 =>
    hfr1 s h1 h2 (not_range_lt (lt_of_lt_of_le h3 hx0_300))
  have hpi : posIdx.val < numPos := posIdx.isLt
  have hrow300 : 300 ≤ opsP + 4 * posIdx.val := le_trans hop300 (Nat.le_add_right _ _)
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, h2_ni, h2_nh, h2_os, h2_oc, h2_xs, h2_jb, hfr2⟩ :=
    evalMemStmt_hTermLoadJobRegs (R := R) (A := A) (u := u) (Dc := Dc)
      (opsP := opsP) (posIdx := posIdx.val) (x0 := x0)
      (numIn := p.numIn) (numHid := p.numHid) (ops0 := ops0) (nOps := p.ops.length)
      (om := om) (rem := rem1) hwm1
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hop)
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hI)
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hx0)
      hop300 (row4_le hoh hpi hhp0_w) hx_w
      ((h1_low (opsP + 4 * posIdx.val) hrow300
        (row_lt_hp0 hoh hpi (by decide : 0 < 4))).trans hr0)
      ((h1_low (opsP + 4 * posIdx.val + 1) (le_trans hrow300 (Nat.le_add_right _ _))
        (row_lt_hp0 hoh hpi (by decide : 1 < 4))).trans hr1)
      (h1_low (opsP + 4 * posIdx.val + 2) (le_trans hrow300 (Nat.le_add_right _ _))
        (row_lt_hp0 hoh hpi (by decide : 2 < 4)))
      ((h1_low (opsP + 4 * posIdx.val + 3) (le_trans hrow300 (Nat.le_add_right _ _))
        (row_lt_hp0 hoh hpi (by decide : 3 < 4))).trans hr3)
      (le_trans (Nat.le_add_right _ _) hrem1_need)
  have hrem2_need := sub_rem_of_le hrem1_need hrem2
  have h2_low : ∀ a, 300 ≤ a → a < hp0 → wm2 a = wm0 a := fun a h1 h2 =>
    (hfr2 a (ge32_of_ge300 h1) (not_loadClob_ge h1)).trans (h1_low a h1 h2)
  have h2_const : EmitConstRegsOK w R u16 kQ lib.length tblDc0 lib0 wm2 :=
    emitConstRegsOK_frame hConst fun a ha => by
      obtain ⟨ha32, _, _, ha300, hnl, hnp, _⟩ := const_reg_facts ha
      exact (hfr2 a ha32 hnl).trans (h1_s a ha32 hnp ha300)
  rcases h2_const with ⟨hc1, hc2, hc3, hc6, hc7, hcw, hcu, hcR, hcv, hcl, hchdr, hctdc, hctlen,
    hcts, hctc, hcls, hclc⟩
  have h2_proc : wm2 emitRegs.sProc = st.1 :=
    (hfr2 _ (by decide) (by dsimp [TermLoadClob]; decide)).trans
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hProc)
  have h2_pos : wm2 emitRegs.sPos = st.2.1 :=
    (hfr2 _ (by decide) (by dsimp [TermLoadClob]; decide)).trans
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hPos)
  have h2_oa : wm2 emitRegs.sOutAddr = st.1 + R * st.2.1 :=
    (hfr2 _ (by decide) (by dsimp [TermLoadClob]; decide)).trans
      ((h1_s _ (by decide) (by dsimp [TermPackClob]; decide) (by decide)).trans hOA)
  -- 3. Emit tight job at jb0 = x0 + p.numIn
  let jb0 := x0 + p.numIn
  have hx0_jb0 : x0 ≤ jb0 := Nat.le_add_right x0 p.numIn
  have hhp_jb0 : hp0 ≤ jb0 := le_trans hhp_x0 hx0_jb0
  have hjb0_300 : 300 ≤ jb0 := le_trans hx0_300 hx0_jb0
  let xIn : Fin p.numIn → Bool :=
    (laneCanonSlots cf.G b).enc pos (fun e => assign e.1, fun e => assign e.1) ∘
      Fin.cast (C.numIn pos)
  have hjb_len : jb.length = jbLen := bridgeSymJobBits_length C kQ pos assign arg0
  have hdata_len : 3 * l + tmTbl.length +
      (memSymData l p.numHid p.numIn xIn p.trie.length (symNodesOf p) p.lib.length
        (symLibNG p) (symLibGates p) p.ops.length (symOpsOf p arg0)
        (symOpArgsOf p arg0)).length = jbLen := by
    rw [← memSymProgBitsTight_length l vSymTM p.numHid tmTbl]
    exact hjb_len
  obtain ⟨hjb_lt_w, hhdr_lt, htlen_lt⟩ := termEmit_hdr_bounds hdata_len hjb_u h2u16
  have htrie0 : p.trie.length = 0 := by rw [show p.trie = [] from C.trie_eq pos]; rfl
  have hlib_len : p.lib.length = lib.length := congrArg List.length (C.lib_eq pos)
  have hLib2 : FlatLibMemOK lib lib0 wm2 :=
    ⟨fun i => (h2_low (lib0 + i.val) (le_trans hlib300 (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt lib0) hlib_hp0)).trans (hLib.words_eq i)⟩
  obtain ⟨gs0, hlib_w, hgs_w, hgs_in_w, hlib_mem, hgs_mem, hlib_d, hgs_d, hsumG_eq⟩ :=
    flatLibMemOK_for_prog (jb0 := jb0) p (C.lib_eq pos) hLib2 hwm2
      hlib300 (le_trans hlib_hp0 hhp_jb0) hx_w
  change (∑ i : Fin p.lib.length, symLibNG p i) = sumG at hsumG_eq
  have hop4_300 : 300 ≤ opsP + 4 * numPos := le_trans hop300 (Nat.le_add_right _ _)
  have hops0_300 : 300 ≤ ops0 := le_trans hop4_300 hops_lo
  have hOpsMem2 : SymOpsMem wm2 ops0 (opsP + 4 * numPos) hp0 p.ops :=
    symOpsMem_frame hOpsMem0
      (fun a h1 h2 => h2_low a (le_trans hops0_300 h1) (lt_of_lt_of_le h2 hops_hi))
      (fun a h1 h2 => h2_low a (le_trans hop4_300 h1) h2)
  obtain ⟨hops_w, hargs_w, hfields_w, hops_mem, hargs_mem, hops_d, hargs_d, hsumA_eq⟩ :=
    symOpsMem_toEmit (jb0 := jb0) p arg0 hOpsMem2
      (fun j => (harg0 j).trans
        (h2_low (ops0 + 7 * j.val + 6)
          (le_trans hops0_300 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (op6_lt_hp0 hops_hi j.isLt)).symm)
      hwm2 hop4_300 hops_lo hops_hi hhp_jb0 hx_w
  have hrem_emit : 2400 + 400 * w + 580 * (3 * l + tmTbl.length +
      (memSymData l p.numHid p.numIn xIn p.trie.length (symNodesOf p) p.lib.length
        (symLibNG p) (symLibGates p) p.ops.length (symOpsOf p arg0)
        (symOpArgsOf p arg0)).length) +
      260 * tmTbl.length + (100 * w + 1500 * l + 1500) * (2 + p.numIn + p.trie.length +
        p.lib.length + (∑ i : Fin p.lib.length, symLibNG p i) + p.ops.length +
        (∑ i : Fin p.ops.length, (symOpsOf p arg0 i).2.2.2.2.2.1)) ≤ rem2 := by
    rw [hdata_len, htrie0, Nat.add_zero, hsumG_eq, hlib_len, hsumA_eq]
    exact hrem2_need
  obtain ⟨wm3, om3, rem3, hev3, hrem3, h3_proc, h3_pos, h3_oa, hfr3, hom3⟩ :=
    evalMemStmt_mEmitSymProgJobTight (w := w) (R := R) (A := A) (u := u) (Dc := Dc)
      emitRegs emitRegs_nodup hw4 u16 hu16 h2u16 hRu16 hR_pos st wm2 om
      l vSymTM tblDc0 p.numHid p.numIn x0 p.trie.length 0 p.lib.length lib0
      (symLibNG p) gs0 (symLibGates p) p.ops.length ops0 (symOpsOf p arg0) (symOpArgsOf p arg0)
      xIn (symNodesOf p) tmTbl jb0 hl_w hv_w
      (lt_of_le_of_lt (le_of_eq h2_nh.symm) (hwm2 emitRegs.sNumHid))
      (lt_of_le_of_lt (le_of_eq hdata_len) hjb_lt_w) hst_p hst_pos
      (le_trans (le_of_eq (congrArg (fun t => 1 + w + t) hdata_len)) hjb_u) hfit_step
      hc1 hc2 hc3 hc6 hc7 hcw hcu hcR hcv hcl
      (hchdr.trans (Nat.mod_eq_of_lt hhdr_lt)) hctdc
      (hctlen.trans (Nat.mod_eq_of_lt htlen_lt)) h2_jb
      h2_proc h2_pos h2_oa h2_nh h2_xs h2_ni hcts (hctc.trans htrie0.symm)
      hcls (hclc.trans hlib_len.symm) h2_os h2_oc hom hDc_fit hDc_w
      (dc_bits_of_getD tmTbl tblDc0 Dc hDc_bits)
      hx_w (by rw [htrie0, Nat.mul_zero, Nat.add_zero]; exact Nat.two_pow_pos w)
      (fun i => absurd (i.isLt.trans_eq htrie0) (Nat.not_lt_zero _))
      hlib_w hgs_w hgs_in_w hops_w hargs_w hfields_w
      (fun m hm => (hfr2 (x0 + m) (ge32_of_ge300 (le_trans hx0_300 (Nat.le_add_right _ _)))
        (not_loadClob_ge (le_trans hx0_300 (Nat.le_add_right _ _)))).trans (h1_x m hm))
      (fun i => absurd (i.isLt.trans_eq htrie0) (Nat.not_lt_zero _))
      hlib_mem hgs_mem hops_mem hargs_mem
      (fun x hx => lt_of_lt_of_le (emitRegs_bounds x hx).2 (le_trans (by decide) hjb0_300))
      (fun m hm => ⟨not_emitSlots_of_ge300 (le_trans hx0_300 (Nat.le_add_right _ _)),
        not_range_lt (Nat.add_lt_add_left hm x0)⟩)
      (fun m hm => absurd (hm.trans_eq (by rw [htrie0, Nat.mul_zero])) (Nat.not_lt_zero _))
      (fun m hm => ⟨(hlib_d m hm).1, not_range_lt (hlib_d m hm).2⟩)
      (fun i m hm => ⟨(hgs_d i m hm).1, not_range_lt (hgs_d i m hm).2⟩)
      (fun m hm => ⟨(hops_d m hm).1, not_range_lt (hops_d m hm).2⟩)
      (fun i m hm => ⟨(hargs_d i m hm).1, not_range_lt (hargs_d i m hm).2⟩)
      (lt_of_le_of_lt (le_of_eq (congrArg (fun t => jb0 + t) hdata_len)) hjb_end_w)
      rem2 hrem_emit
  have hev := hMemStmt_seq_eq hw1 hwm hev1 (hMemStmt_seq_eq hw1 hwm1 hev2 hev3)
  refine ⟨wm3, om3, rem3, hev, ?_, h3_proc, h3_pos, h3_oa, fun a ha hnc hr => ?_, hom3⟩
  · change rem2 - (2400 + 400 * w + 580 * jb.length + 260 * tmTbl.length +
      (100 * w + 1500 * l + 1500) * (2 + p.numIn + p.trie.length + p.lib.length +
        (∑ i : Fin p.lib.length, symLibNG p i) + p.ops.length +
        (∑ i : Fin p.ops.length, (symOpsOf p arg0 i).2.2.2.2.2.1))) ≤ rem3 at hrem3
    rw [hjb_len, htrie0, Nat.add_zero, hsumG_eq, hlib_len, hsumA_eq] at hrem3
    exact sub_chain3 hcs hrem1 hrem2 hrem3
  · obtain ⟨hnj, hnl, hnp⟩ := not_oneClob_split hnc
    have hnr3 : ¬ (jb0 ≤ a ∧ a < jb0 + jb.length) :=
      not_range_sub hx0_jb0 (by rw [hjb_len]; exact hjb_le_end) hr
    exact (hfr3 a hnj hnr3).trans
      ((hfr2 a ha hnl).trans (hfr1 a ha hnp (not_range_sub le_rfl hx_le_end hr)))

private lemma sum_termEmitJobCost_le (w numPos d l tblLen nLib sumG : ℕ)
    (ni jb op ar : Fin numPos → ℕ) :
    (∑ i : Fin numPos, termEmitJobCost w d l tblLen nLib sumG (ni i) (jb i) (op i) (ar i)) +
      numPos * 174 ≤
    numPos * (4700 + 700 * w + d * (350 * w + 3200) + 260 * tblLen +
      (100 * w + 1500 * l + 1500) * (2 + nLib + sumG)) +
    500 * (∑ i, ni i) + 580 * (∑ i, jb i) +
    (100 * w + 1500 * l + 1500) * ((∑ i, ni i) + (∑ i, op i) + (∑ i, ar i)) := by
  set K := 100 * w + 1500 * l + 1500
  set B := 4500 + 700 * w + d * (350 * w + 3200) + 260 * tblLen + K * (2 + nLib + sumG)
  have hpt : ∀ i : Fin numPos,
      termEmitJobCost w d l tblLen nLib sumG (ni i) (jb i) (op i) (ar i) =
        B + 500 * ni i + 580 * jb i + K * (ni i + op i + ar i) := fun i => by
    dsimp only [termEmitJobCost, B, K]; ring
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum]
  dsimp only [B]
  nlinarith

/-! ### 8. Main public correctness and rejection theorems for `hTermEmit` -/

/-- Good-case correctness of `hTermEmit`: given a valid terminal `SymGraphMem`, `FlatLibMemOK`,
`cp + T ≤ ce`, trailing zeros on `[cp + T, ce)`, binary choice bits on `[cp, ce)`, zeroed output
memory, and `packJobs` fit, `hTermEmit` succeeds within `termEmitCost` and writes the exact
`packJobs`-packed `bridgeSymJobBits` stream to `outMem`. -/
theorem evalMemStmt_hTermEmit {w R A u : ℕ} {Dc : ℕ → ℕ}
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    (hd : 0 < cf.G.d) {u16 kQ tblDc0 lib0 cp ce hpLo hp0 maxNIn maxJbLen : ℕ}
    {wm om : ℕ → ℕ} {rem : ℕ}
    (hu16 : u16 = u / 16) (h2u16 : 2 * u16 < 2 ^ w)
    (hRu16 : R * (u16 + 1) < 2 ^ w) (hR_pos : 0 < R)
    (hl_w : Nat.clog 2 (kQ + 2) < w) (hv_w : vSymTM < 2 ^ w)
    (hDc_fit : tblDc0 + (symTableBits kQ).length ≤ R * A)
    (hDc_w : tblDc0 + (symTableBits kQ).length < 2 ^ w)
    (hDc_bits : ∀ m : ℕ, m < (symTableBits kQ).length →
      Dc (tblDc0 + m) = if (symTableBits kQ).getD m false then 1 else 0)
    (hwm : ∀ a, wm a < 2 ^ w)
    (hhp0 : wm dvHeap = hp0) (hcp : wm dvChoicePtr = cp) (hce : wm dvChoiceEnd = ce)
    (htdc : wm dvTblDc0 = tblDc0) (hlib_slot : wm dvLibOff = lib0)
    (hcp300 : 300 ≤ cp) (hce_lib : ce ≤ lib0)
    (hlib_lo : lib0 + (flatLibWords lib lib0).length ≤ hpLo)
    (hS : SymGraphMem wm cf b C hpLo) (hLib : FlatLibMemOK lib lib0 wm)
    (hchoice_bits : ∀ i, cp ≤ i → i < ce → wm i < 2)
    (hchoice_fit : cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      b (canonArcEquiv cf hd e)) ≤ ce)
    (hchoice_zero : ∀ i, cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      b (canonArcEquiv cf hd e)) ≤ i → i < ce → wm i = 0)
    (hom : ∀ p < R, ∀ j < u16, om (p + R * j) = 0)
    (hmax_in : ∀ pos : cf.G.Pos, (C.p pos).numIn ≤ maxNIn)
    (hmax_jb : ∀ pos : cf.G.Pos, symTotalLen (C.p pos) kQ ≤ maxJbLen)
    (hhp_w : hp0 + termEmitHeapSz (cf.nX * 2 ^ cf.G.L) cf.G.d maxNIn maxJbLen < 2 ^ w)
    (hjb_u : ∀ pos : cf.G.Pos, 1 + w + symTotalLen (C.p pos) kQ ≤ u16)
    (hpack_fit : (packJobs w u16 ((List.finRange (cf.nX * 2 ^ cf.G.L)).map fun i =>
      bridgeSymJobBits C kQ (canonPosEquiv cf i)
        (termAssignEquiv (canonArcEquiv cf hd) b (fun j => decide (wm (cp + j.val) = 1)))
        (fun _ => 0))).1 < R)
    (hrem : termEmitCost w (cf.nX * 2 ^ cf.G.L) cf.G.d (ce - cp)
      (Nat.clog 2 (kQ + 2)) (symTableBits kQ).length lib.length
      (termEmitLibGates lib)
      (∑ i : Fin (cf.nX * 2 ^ cf.G.L), (C.p (canonPosEquiv cf i)).numIn)
      (∑ i : Fin (cf.nX * 2 ^ cf.G.L), symTotalLen (C.p (canonPosEquiv cf i)) kQ)
      (∑ i : Fin (cf.nX * 2 ^ cf.G.L), (C.p (canonPosEquiv cf i)).ops.length)
      (∑ i : Fin (cf.nX * 2 ^ cf.G.L), termEmitProgArgs (C.p (canonPosEquiv cf i))) ≤ rem) :
    let numPos := cf.nX * 2 ^ cf.G.L
    let assign := termAssignEquiv (canonArcEquiv cf hd) b
      (fun j => decide (wm (cp + j.val) = 1))
    ∃ (wm' om' : ℕ → ℕ) (rem' : ℕ)
      (opsArg0 : ∀ pos : cf.G.Pos, Fin (C.p pos).ops.length → ℕ),
      let jobs := (List.finRange numPos).map fun i =>
        bridgeSymJobBits C kQ (canonPosEquiv cf i) assign (opsArg0 (canonPosEquiv cf i))
      evalMemStmt w R A u Dc (hTermEmit w R u16 kQ lib.length) wm om rem =
        some (wm', om', rem') ∧
      rem - termEmitCost w numPos cf.G.d (ce - cp)
        (Nat.clog 2 (kQ + 2)) (symTableBits kQ).length lib.length
        (termEmitLibGates lib)
        (∑ i : Fin numPos, (C.p (canonPosEquiv cf i)).numIn)
        (∑ i : Fin numPos, symTotalLen (C.p (canonPosEquiv cf i)) kQ)
        (∑ i : Fin numPos, (C.p (canonPosEquiv cf i)).ops.length)
        (∑ i : Fin numPos, termEmitProgArgs (C.p (canonPosEquiv cf i))) ≤ rem' ∧
      (∀ a, wm' a < 2 ^ w) ∧
      (∀ a, 32 ≤ a → ¬ TermEmitClob a →
        ¬ (hp0 ≤ a ∧ a < hp0 + termEmitHeapSz numPos cf.G.d maxNIn maxJbLen) →
        wm' a = wm a) ∧
      (∀ p < R, ∀ j < u16, om' (p + R * j) = if (packJobs w u16 jobs).2.2 p j then 1 else 0) := by
  intro numPos assign
  let numA := numPos * cf.G.d
  let x0 := hp0 + numA
  let T := ∑ e : Fin numA, b (canonArcEquiv cf hd e)
  let l := Nat.clog 2 (kQ + 2)
  let tblLen := (symTableBits kQ).length
  let sumG := termEmitLibGates lib
  have hhp_w' : hp0 + (numA + maxNIn + maxJbLen) < 2 ^ w := hhp_w
  have hfit' : cp + T ≤ ce := hchoice_fit
  have hgp_lo : hpLo ≤ wm dvCurGraph := hS.2.2.2.2.1
  have hgw : wm dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ wm dvCurWidths := hS.2.2.2.2.2.1
  have hwo : wm dvCurWidths + numA ≤ wm dvCurOpsPtr := hS.2.2.2.2.2.2.1
  have hoh : wm dvCurOpsPtr + 4 * numPos ≤ hp0 := hhp0 ▸ hS.2.2.2.2.2.2.2.1
  obtain ⟨_, hlo300, _, hhp300, _, hce_hp0, hlib_hp0, hx0_w, h276⟩ :=
    termEmit_layout_bounds hcp300 (le_trans (Nat.le_add_right _ _) hfit') hce_lib hlib_lo
      hgp_lo hgw hwo hoh hhp_w'
  have hhp_x0 : hp0 ≤ x0 := Nat.le_add_right hp0 numA
  have hx0_300 : 300 ≤ x0 := le_trans hhp300 hhp_x0
  have hhp0_w : hp0 < 2 ^ w := lt_of_le_of_lt hhp_x0 hx0_w
  have hT_w : T < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left T cp) (le_trans hfit' hce_hp0)) hhp0_w
  have hw1 : 1 ≤ w := le_trans (by decide) (nine_le_of_276_le_two_pow h276)
  have hnl_w : lib.length < 2 ^ w :=
    nlib_lt_of_flat (flatLibWords_length lib lib0 ▸ hlib_hp0) hhp0_w
  have hR_w : R < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right R (Nat.succ_pos u16)) hRu16
  let sc : Fin numPos → ℕ := fun i =>
    termEmitJobCost w cf.G.d l tblLen lib.length sumG
      (C.p (canonPosEquiv cf i)).numIn
      (symTotalLen (C.p (canonPosEquiv cf i)) kQ)
      (C.p (canonPosEquiv cf i)).ops.length
      (termEmitProgArgs (C.p (canonPosEquiv cf i)))
  have hsc_le := sum_termEmitJobCost_le w numPos cf.G.d l tblLen lib.length sumG
    (fun i => (C.p (canonPosEquiv cf i)).numIn)
    (fun i => symTotalLen (C.p (canonPosEquiv cf i)) kQ)
    (fun i => (C.p (canonPosEquiv cf i)).ops.length)
    (fun i => termEmitProgArgs (C.p (canonPosEquiv cf i)))
  have htot_cost := termEmit_tot_cost_le w numPos cf.G.d (ce - cp) l tblLen lib.length sumG
    (∑ i : Fin numPos, (C.p (canonPosEquiv cf i)).numIn)
    (∑ i : Fin numPos, symTotalLen (C.p (canonPosEquiv cf i)) kQ)
    (∑ i : Fin numPos, (C.p (canonPosEquiv cf i)).ops.length)
    (∑ i : Fin numPos, termEmitProgArgs (C.p (canonPosEquiv cf i)))
    (∑ i : Fin numPos, sc i) hsc_le
  have htot_rem : termEmitPrefixCost w numA + termEmitValidateCost (ce - cp) + 400 +
      (126 + (∑ i : Fin numPos, sc i) + numPos * 174) ≤ rem := le_trans htot_cost hrem
  -- Step 1: prefix sums
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, h1_tb, _, h1_T, h1_x0, h1_off, hfr1⟩ :=
    evalMemStmt_hTermEmitPrefix (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem) hd hwm hS hhp0 hlo300 hx0_w hT_w
      (le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)) htot_rem)
  have h1_s : ∀ s, 32 ≤ s → ¬ TermPrefixClob s → s < 300 → wm1 s = wm s := fun s h1 h2 h3 =>
    hfr1 s h1 h2 (not_range_lt (lt_of_lt_of_le h3 hhp300))
  have hrem1_need := sub_rem_of_le4 htot_rem hrem1
  -- Step 2: validate choice slice
  obtain ⟨wm2, rem2, hev2, hrem2, hwm2, hfr2⟩ :=
    evalMemStmt_hTermEmitValidate (R := R) (A := A) (u := u) (Dc := Dc)
      (om := om) (rem := rem1) hwm1
      ((h1_s _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)).trans hcp)
      ((h1_s _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)).trans hce)
      h1_T hcp300 hchoice_fit
      (fun i hi1 hi2 =>
        have hi300 : 300 ≤ i := le_trans hcp300 (le_trans (Nat.le_add_right _ _) hi1)
        (hfr1 i (ge32_of_ge300 hi300) (not_prefixClob_ge hi300)
          (not_range_lt (lt_of_lt_of_le hi2 hce_hp0))).trans (hchoice_zero i hi1 hi2))
      (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hrem1_need)
  have hrem2_need := sub_rem_of_le3 hrem1_need hrem2
  -- Step 3: initialize emitRegs
  obtain ⟨wm3, rem3, hev3, hrem3, hwm3, h3_const, h3_proc, h3_pos, h3_oa, hfr3⟩ :=
    evalMemStmt_hTermEmitInitRegs (R := R) (A := A) (u := u) (Dc := Dc)
      (u16 := u16) (kQ := kQ) (nLib := lib.length) (om := om) (rem := rem2)
      h276 hwm2 (lt_of_two_mul_lt h2u16) hR_w hv_w hl_w hnl_w
      ((hfr2 _ (by decide) (by decide) (by decide)).trans
        ((h1_s _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)).trans htdc))
      ((hfr2 _ (by decide) (by decide) (by decide)).trans
        ((h1_s _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)).trans hlib_slot))
      (le_trans (Nat.le_add_right _ _) hrem2_need)
  have hrem3_need := sub_rem_of_le hrem2_need hrem3
  have h3_keep : ∀ a, 32 ≤ a → ¬ TermPrefixClob a → ¬ (100 ≤ a ∧ a < 150) →
      ¬ (hp0 ≤ a ∧ a < x0) → wm3 a = wm a := fun a ha hnp hne hr =>
    let ⟨h78, h79⟩ := not_prefixClob_78_79 hnp
    (hfr3 a hne).trans ((hfr2 a ha h78 h79).trans (hfr1 a ha hnp hr))
  have h3_tb : wm3 dvTermBase = hp0 :=
    (hfr3 _ (by decide)).trans ((hfr2 _ (by decide) (by decide) (by decide)).trans h1_tb)
  have h3_x0 : wm3 dvTermSPtr = x0 :=
    (hfr3 _ (by decide)).trans ((hfr2 _ (by decide) (by decide) (by decide)).trans h1_x0)
  have h3_off : ∀ e : Fin numA,
      wm3 (hp0 + e.val) = finPrefixOff (fun i => b (canonArcEquiv cf hd i)) e := fun e =>
    have he300 : 300 ≤ hp0 + e.val := le_trans hhp300 (Nat.le_add_right _ _)
    (hfr3 _ (not_emit_of_ge300 he300)).trans
      ((hfr2 _ (ge32_of_ge300 he300) (ne78_of_ge300 he300) (ne79_of_ge300 he300)).trans (h1_off e))
  have h3_np : wm3 dvCurNumPos = numPos :=
    (h3_keep _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
      (not_range_lt (lt_of_lt_of_le (by decide) hhp300))).trans hS.2.2.2.1
  -- Step 4: emit loop
  let opsArg0 : ∀ pos : cf.G.Pos, Fin (C.p pos).ops.length → ℕ := fun pos j =>
    wm (wm (wm dvCurOpsPtr + 4 * ((canonPosEquiv cf).symm pos).val + 2) + 7 * j.val + 6)
  let jobFn : Fin numPos → List Bool := fun i =>
    bridgeSymJobBits C kQ (canonPosEquiv cf i) assign (opsArg0 (canonPosEquiv cf i))
  let jobs : List (List Bool) := (List.finRange numPos).map jobFn
  have hjobs_eq0 : jobs = (List.finRange numPos).map fun i =>
      bridgeSymJobBits C kQ (canonPosEquiv cf i) assign (fun _ => 0) :=
    List.map_congr_left fun i _ => bridgeSymJobBits_congr_opsArg0 C kQ _ assign _ _
  have hpack_jobs : (packJobs w u16 jobs).1 < R :=
    lt_of_le_of_lt (le_of_eq (congrArg (fun js => (packJobs w u16 js).1) hjobs_eq0)) hpack_fit
  have hjobs_len : jobs.length = numPos := by
    simp only [jobs, List.length_map, List.length_finRange]
  have hjobs_u : ∀ jb ∈ jobs, 1 + w + jb.length ≤ u16 := by
    intro jb hmem
    rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
    dsimp only [jobFn]
    rw [bridgeSymJobBits_length]
    exact hjb_u (canonPosEquiv cf i)
  let Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun k w' o' =>
    let st := packJobs w u16 (jobs.take k)
    w' dvI = k ∧ w' dvIBnd = numPos ∧
    w' emitRegs.sProc = st.1 ∧ w' emitRegs.sPos = st.2.1 ∧
    w' emitRegs.sOutAddr = st.1 + R * st.2.1 ∧
    (∀ a, 32 ≤ a → a ≠ 78 → a ≠ 79 → ¬ TermOneClob a →
      ¬ (x0 ≤ a ∧ a < x0 + maxNIn + maxJbLen) → w' a = wm3 a) ∧
    (∀ p < R, ∀ j < u16, o' (p + R * j) = if st.2.2 p j then 1 else 0)
  obtain ⟨wm4, om4, rem4, hev4, hrem4, hwm4, hI4⟩ :=
    evalMemStmt_hForRange_sum (R := R) (A := A) (u := u) (Dc := Dc) hw1
      dvI dvIBnd dvCurNumPos
      ⟨by decide, lt_of_lt_of_le (by decide) h276⟩
      ⟨by decide, lt_of_lt_of_le (by decide) h276⟩
      (by decide) (by decide) hTermEmitOne numPos sc wm3 om rem3 hwm3 h3_np Inv
      (fun k w1 w2 o' heq ⟨hi, hb, hp, hpo, hoa, hkp, ho⟩ =>
        ⟨(heq _ (by decide)).symm.trans hi, (heq _ (by decide)).symm.trans hb,
          (heq _ (by decide)).symm.trans hp, (heq _ (by decide)).symm.trans hpo,
          (heq _ (by decide)).symm.trans hoa,
          fun a ha h1 h2 hnc hr => (heq a ha).symm.trans (hkp a ha h1 h2 hnc hr), ho⟩)
      (fun w2 h2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2 _ (by decide), Function.update_of_ne (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_self]
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h3_proc]; rfl
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h3_pos]; rfl
        · rw [h2 _ (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), h3_oa]
          change (0 : ℕ) = 0 + R * 0; rw [Nat.mul_zero, Nat.add_zero]
        · intro a ha h1 h2' _ _
          rw [h2 a ha, Function.update_of_ne (show a ≠ dvIBnd from h2'),
            Function.update_of_ne (show a ≠ dvI from h1)]
        · intro p hp j hj
          change om (p + R * j) = if false then 1 else 0
          rw [if_neg Bool.false_ne_true]
          exact hom p hp j hj)
      (fun _ _ _ hI => ⟨hI.1, hI.2.1⟩)
      (fun k hk w' o' r' ⟨hi, hb, hp, hpo, hoa, hkp, ho⟩ hw' hr' => by
        let iFin : Fin numPos := ⟨k, hk⟩
        have hstep_eq : packJobs w u16 (jobs.take (k + 1)) =
            packJobsStep w u16 (packJobs w u16 (jobs.take k)) (jobFn iFin) :=
          packJobs_take_succ_map w u16 jobFn hk
        have hst_p : (packJobs w u16 (jobs.take k)).1 < R :=
          lt_of_le_of_lt (packJobs_take_proc_le w u16 jobs k) hpack_jobs
        have hst_pos : (packJobs w u16 (jobs.take k)).2.1 ≤ u16 :=
          packJobs_foldl_pos_le w u16 (jobs.take k) (0, 0, fun _ _ => false) (Nat.zero_le _)
            (fun jb hmem => hjobs_u jb (List.mem_of_mem_take hmem))
        have hfit_s : (packJobsStep w u16 (packJobs w u16 (jobs.take k)) (jobFn iFin)).1 < R := by
          rw [← hstep_eq]
          exact lt_of_le_of_lt (packJobs_take_proc_le w u16 jobs (k + 1)) hpack_jobs
        have hks : ∀ s, 32 ≤ s → s ≠ 78 → s ≠ 79 → ¬ TermOneClob s → s < 300 → w' s = wm3 s :=
          fun s h1 h2 h3 h4 h5 => hkp s h1 h2 h3 h4 (not_range_lt (lt_of_lt_of_le h5 hx0_300))
        have hks0 : ∀ s, 32 ≤ s → ¬ TermPrefixClob s → ¬ (100 ≤ s ∧ s < 150) →
            ¬ TermOneClob s → s < 300 → w' s = wm s := fun s h1 h2 h3 h4 h5 =>
          let ⟨h78, h79⟩ := not_prefixClob_78_79 h2
          (hks s h1 h78 h79 h4 h5).trans
            (h3_keep s h1 h2 h3 (not_range_lt (lt_of_lt_of_le h5 hhp300)))
        have hw_const : EmitConstRegsOK w R u16 kQ lib.length tblDc0 lib0 w' :=
          emitConstRegsOK_frame h3_const fun a ha => by
            obtain ⟨ha32, h78, h79, ha300, _, _, hno⟩ := const_reg_facts ha
            exact hks a ha32 h78 h79 hno ha300
        obtain ⟨wa, oa, ra, heva, hra, ha_p, ha_po, ha_oa, hfra, hoa'⟩ :=
          evalMemStmt_hTermEmitOne (R := R) (A := A) (u := u) (Dc := Dc) hd
            hu16 h2u16 hRu16 hR_pos hl_w hv_w hDc_fit hDc_w hDc_bits
            (packJobs w u16 (jobs.take k)) iFin hS hhp0 hLib hw' hcp300 hce_lib hlib_lo
            hchoice_fit hchoice_bits (hmax_in _) (hmax_jb _) hhp_w (hjb_u _)
            hst_p hst_pos (opsArg0 (canonPosEquiv cf iFin))
            (fun j => by dsimp only [opsArg0]; rw [(canonPosEquiv cf).symm_apply_apply])
            hfit_s hw_const hp hpo hoa ho
            (fun e =>
              have he300 : 300 ≤ hp0 + e.val := le_trans hhp300 (Nat.le_add_right _ _)
              (hkp _ (ge32_of_ge300 he300) (ne78_of_ge300 he300) (ne79_of_ge300 he300)
                (not_oneClob_ge he300)
                (not_range_lt (Nat.add_lt_add_left e.isLt hp0))).trans (h3_off e))
            (fun a h1 h2 =>
              (hkp a (ge32_of_ge300 h1) (ne78_of_ge300 h1) (ne79_of_ge300 h1)
                (not_oneClob_ge h1) (not_range_lt (lt_of_lt_of_le h2 hhp_x0))).trans
                (h3_keep a (ge32_of_ge300 h1) (not_prefixClob_ge h1)
                  (not_emit_of_ge300 h1) (not_range_lt h2)))
            ((hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide)).trans hS.2.1)
            ((hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide)).trans hS.2.2.1)
            (hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide))
            (hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide))
            (hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide))
            ((hks0 _ (by decide) (by dsimp [TermPrefixClob]; decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide)).trans hcp)
            ((hks _ (by decide) (by decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide)).trans h3_tb)
            ((hks _ (by decide) (by decide) (by decide)
              (by dsimp [TermOneClob]; decide) (by decide)).trans h3_x0)
            hi hr'
        have hwa_i : wa dvI = k :=
          (hfra _ (by decide) (by dsimp [TermOneClob]; decide)
            (not_range_lt (lt_of_lt_of_le (by decide) hx0_300))).trans hi
        refine ⟨wa, oa, ra, heva, hra, hwa_i, Function.update_self _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide)]
          exact (hfra _ (by decide) (by dsimp [TermOneClob]; decide)
            (not_range_lt (lt_of_lt_of_le (by decide) hx0_300))).trans hb
        · rw [Function.update_of_ne (by decide), hstep_eq]; exact ha_p
        · rw [Function.update_of_ne (by decide), hstep_eq]; exact ha_po
        · rw [Function.update_of_ne (by decide), hstep_eq]; exact ha_oa
        · intro a ha h1 h2 hnc hr
          rw [Function.update_of_ne (show a ≠ dvI from h1), hfra a ha hnc hr]
          exact hkp a ha h1 h2 hnc hr
        · intro p hp' j hj'; rw [hstep_eq]; exact hoa' p hp' j hj')
      hrem3_need
  have hev := hMemStmt_seq_eq hw1 hwm hev1
    (hMemStmt_seq_eq hw1 hwm1 hev2 (hMemStmt_seq_eq hw1 hwm2 hev3 hev4))
  have htake_all : jobs.take numPos = jobs := List.take_of_length_le (le_of_eq hjobs_len)
  refine ⟨wm4, om4, rem4, opsArg0, hev, sub_chain4 htot_cost hrem1 hrem2 hrem3 hrem4,
    hwm4, fun a ha hnc hr => ?_, ?_⟩
  · obtain ⟨h78, h79, hno, hnp, hne⟩ := not_termEmitClob_split hnc
    have hend : x0 + maxNIn + maxJbLen ≤
        hp0 + termEmitHeapSz numPos cf.G.d maxNIn maxJbLen :=
      le_of_eq (add_assoc3 hp0 numA maxNIn maxJbLen).symm
    have hx0_end : x0 ≤ hp0 + termEmitHeapSz numPos cf.G.d maxNIn maxJbLen :=
      le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hend
    exact (hI4.2.2.2.2.2.1 a ha h78 h79 hno (not_range_sub hhp_x0 hend hr)).trans
      (h3_keep a ha hnp hne (not_range_sub le_rfl hx0_end hr))
  · intro p hp j hj
    have ho := hI4.2.2.2.2.2.2 p hp j hj
    rwa [htake_all] at ho

/-- Bad-case rejection of `hTermEmit`: if the remaining choice slice `[cp, ce)` is shorter than
`T = ∑ e, b (cA e)` or contains a nonzero trailing word in `[cp + T, ce)`, then compiled
`hTermEmit` rejects (`evalRStmt ... = none`) within `termEmitRejectCost`. -/
theorem evalRStmt_hTermEmit_reject {w R A u : ℕ} {Dc : ℕ → ℕ}
    (wVal RVal u16Val kQ nLib : ℕ)
    {cf : CanonCfg} {b : cf.G.Arc → ℕ} {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib}
    (hd : 0 < cf.G.d) {cp ce hpLo hp0 : ℕ}
    (m : SeqMachine) (r rem : ℕ)
    (hwm : ∀ a, m.workMem a < 2 ^ w) (hp : m.padded = false) (hh : m.halted = none)
    (hz : m.regs rZeroReg = 0)
    (hhp0 : m.workMem dvHeap = hp0)
    (hcp : m.workMem dvChoicePtr = cp) (hce : m.workMem dvChoiceEnd = ce)
    (hcp300 : 300 ≤ cp) (hcp_le : cp ≤ ce) (hce_lo : ce ≤ hpLo)
    (hS : SymGraphMem m.workMem cf b C hpLo)
    (hhp_w : hp0 + cf.nX * 2 ^ cf.G.L * cf.G.d < 2 ^ w)
    (hT_w : (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) < 2 ^ w)
    (hbad : ¬ (cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ ce ∧
      ∀ i, cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ i →
        i < ce → m.workMem i = 0))
    (hrem : termEmitRejectCost w (cf.nX * 2 ^ cf.G.L * cf.G.d) (ce - cp) ≤ rem)
    (hpc : m.pc + 5 * (compileMemStmt w (hTermEmit wVal RVal u16Val kQ nLib)).instrCount <
      2 ^ w) :
    evalRStmt w R A u Dc (fun _ => false)
      (compileMemStmt w (hTermEmit wVal RVal u16Val kQ nLib)) m r rem = none := by
  have hgp_lo : hpLo ≤ m.workMem dvCurGraph := hS.2.2.2.2.1
  have hgw : m.workMem dvCurGraph + 6 * (cf.nX * cf.G.d) ≤ m.workMem dvCurWidths :=
    hS.2.2.2.2.2.1
  have hwo : m.workMem dvCurWidths + cf.nX * 2 ^ cf.G.L * cf.G.d ≤ m.workMem dvCurOpsPtr :=
    hS.2.2.2.2.2.2.1
  have hoh : m.workMem dvCurOpsPtr + 4 * (cf.nX * 2 ^ cf.G.L) ≤ hp0 :=
    hhp0 ▸ hS.2.2.2.2.2.2.2.1
  have h276 : 276 ≤ 2 ^ w := by omega
  have hw9 : 9 ≤ w := nine_le_of_276_le_two_pow h276
  dsimp only [termEmitRejectCost] at hrem
  obtain ⟨wm1, rem1, hev1, hrem1, hwm1, _, _, h1_T, _, _, hfr1⟩ :=
    evalMemStmt_hTermEmitPrefix (R := R) (A := A) (u := u) (Dc := Dc)
      (om := m.outMem) (rem := rem) hd hwm hS hhp0 (by omega) hhp_w hT_w (by omega)
  refine hReject_seq_right (by omega) hTermEmitPrefix _
    (hTermEmitPrefix_allSlotsLt w h276) m r rem hwm hp hh hz hpc hev1 ?_
  intro m1 r1 rem1' hp1 hh1 hz1 hpc1 hm1_eq _ hrem1' _
  have hm1_lt : ∀ a, m1.workMem a < 2 ^ w := hm1_eq ▸ hwm1
  have h1_cp : m1.workMem dvChoicePtr = cp := by
    rw [hm1_eq]
    exact (hfr1 _ (by decide) (by dsimp [TermPrefixClob, dvChoicePtr]; omega)
      (by dsimp [dvChoicePtr]; omega)).trans hcp
  have h1_ce : m1.workMem dvChoiceEnd = ce := by
    rw [hm1_eq]
    exact (hfr1 _ (by decide) (by dsimp [TermPrefixClob, dvChoiceEnd]; omega)
      (by dsimp [dvChoiceEnd]; omega)).trans hce
  have h1_T' : m1.workMem dvWUTot =
      ∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e) := by
    rw [hm1_eq]; exact h1_T
  have hbad1 : ¬ (cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d),
      b (canonArcEquiv cf hd e)) ≤ ce ∧
      ∀ i, cp + (∑ e : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d), b (canonArcEquiv cf hd e)) ≤ i →
        i < ce → m1.workMem i = 0) := by
    intro ⟨hfit, hzr⟩
    refine hbad ⟨hfit, fun i hi1 hi2 => ?_⟩
    have hi_eq : m1.workMem i = m.workMem i := by
      rw [hm1_eq]
      exact hfr1 i (by omega) (by dsimp [TermPrefixClob]; omega) (by omega)
    exact hi_eq.symm.trans (hzr i hi1 hi2)
  have hpcV : m1.pc + 5 * (compileMemStmt w hTermEmitValidate).instrCount < 2 ^ w := by
    rw [hpc1]
    dsimp only [hTermEmit, compileMemStmt, RStmt.instrCount] at hpc ⊢
    omega
  have hrej := evalRStmt_hTermEmitValidate_reject (R := R) (A := A) (u := u) (Dc := Dc)
    m1 r1 rem1' cp ce _ hm1_lt hp1 hh1 hz1 h1_cp h1_ce h1_T' hcp300 hcp_le hbad1
    (by omega) hpcV
  rw [compileMemStmt, evalRStmt_seq, hrej]

end TermEmit

end Superlinear.CompressionBridge
