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

public import Superlinear.CompressionBridge.CompressionDiagCanonEquiv
public import Superlinear.CompressionBridge.CompressionDiagCanonPure3

/-!
# Compression-to-Diag Parameter-Array Builders for `canonRaise`

Builds the in-memory parameter arrays for the two `FlatStep`s of `canonRaiseCompile`:
1. `hBuildRaiseRefineParams m n`: allocates and populates `fineHdrPtr`, the fine-list body,
   and `arcInPtr` for `hBuildRefine`.
2. `hBuildRaiseToLaneParams m n`: allocates and populates the raised `canonRaiseCfg` graph and
   widths tables (satisfying `RaiseGeomMem`, matching `SymGraphGeomMem`), `oldVPtr`, and
   `arcToLanePtr` for `hBuildToLane`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

section MemStmtDiag

/-! ### Geometry-only invariant matching `SymGraphGeomMem` -/

/-- Graph-and-widths memory invariant for a `CanonCfg`, with the exact nine conjuncts of
`SymGraphGeomMem` (so it is definitionally equal to `SymGraphGeomMem` without importing
`CompressionDiagExecFG`). -/
def RaiseGeomMem (wm : ℕ → ℕ) (cf : CanonCfg) (b : cf.G.Arc → ℕ)
    (hpLo hp0 : ℕ) : Prop :=
  let G := cf.G
  let d := G.d
  let L := G.L
  let nX := cf.nX
  let numPos := nX * 2 ^ L
  let graphP := wm dvCurGraph
  let widthsP := wm dvCurWidths
  wm dvCurNX = nX ∧
  wm dvCurD = d ∧
  wm dvCurL = L ∧
  wm dvCurNumPos = numPos ∧
  hpLo ≤ graphP ∧
  graphP + 6 * (nX * d) ≤ widthsP ∧
  widthsP + numPos * d ≤ hp0 ∧
  (∀ (ix : Fin nX) (h : Fin d),
    let x := cf.eX ix
    let entry := graphP + 6 * (ix.val * d + h.val)
    let inA := G.inBase x h
    wm entry = (cf.eX.symm (G.dst (x, h))).val ∧
    wm (entry + 1) = (G.inSlot (x, h)).val ∧
    wm (entry + 2) = (finVecEquiv L (G.displ (x, h))).val ∧
    wm (entry + 3) = (cf.eX.symm inA.1).val ∧
    wm (entry + 4) = inA.2.val ∧
    wm (entry + 5) = (finVecEquiv L (G.displ inA)).val) ∧
  (∀ (ix : Fin nX) (ig : Fin (2 ^ L)) (h : Fin d),
    let posIdx := ix.val * 2 ^ L + ig.val
    let g := (finVecEquiv L).symm ig
    wm (widthsP + posIdx * d + h.val) = b ((cf.eX ix, h), g))

/-- Extract `RaiseGeomMem` from `SymGraphMem`. -/
lemma raiseGeomMem_of_symGraphMem {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {F : LaneFactors cf.G b} {lib : List TermCircuit}
    {C : CanonSymFactors (laneCanonSlots cf.G b) (laneToFG F) lib} {hpLo : ℕ}
    (hS : SymGraphMem wm cf b C hpLo) :
    RaiseGeomMem wm cf b hpLo (wm dvHeap) := by
  obtain ⟨hnx, hd, hl, hnp, hgp, hgw, hwo, hoh, hG, hW, _⟩ := hS
  exact ⟨hnx, hd, hl, hnp, hgp, hgw, le_trans hwo (le_trans (Nat.le_add_right _ _) hoh), hG, hW⟩

/-- Widen the bounding heap interval of `RaiseGeomMem`. -/
lemma raiseGeomMem_mono {wm : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {lo1 hi1 lo2 hi2 : ℕ} (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (hS : RaiseGeomMem wm cf b lo1 hi1) :
    RaiseGeomMem wm cf b lo2 hi2 := by
  obtain ⟨hnx, hd, hl, hnp, hgp, hgw, hwh, hG, hW⟩ := hS
  exact ⟨hnx, hd, hl, hnp, le_trans hlo hgp, hgw, le_trans hwh hhi, hG, hW⟩

private lemma rp_mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Preserve `RaiseGeomMem` across updates that keep the six geometry scalars and `[hpLo, hp0)`. -/
lemma raiseGeomMem_frame {wm wm' : ℕ → ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (hS : RaiseGeomMem wm cf b hpLo hp0)
    (hSc : wm' dvCurNX = wm dvCurNX ∧ wm' dvCurD = wm dvCurD ∧ wm' dvCurL = wm dvCurL ∧
      wm' dvCurNumPos = wm dvCurNumPos ∧ wm' dvCurGraph = wm dvCurGraph ∧
      wm' dvCurWidths = wm dvCurWidths)
    (hMem : ∀ x, hpLo ≤ x → x < hp0 → wm' x = wm x) :
    RaiseGeomMem wm' cf b hpLo hp0 := by
  obtain ⟨hnx, hd, hl, hnp, hgp, hgw, hwh, hG, hW⟩ := hS
  obtain ⟨snx, sd, sl, snp, sg, sw⟩ := hSc
  dsimp only [RaiseGeomMem]
  rw [sg, sw]
  refine ⟨snx.trans hnx, sd.trans hd, sl.trans hl, snp.trans hnp, hgp, hgw, hwh, ?_, ?_⟩
  · intro ix h
    have hi : ix.val * cf.G.d + h.val < cf.nX * cf.G.d := rp_mul_add_lt ix.isLt h.isLt
    have he : ∀ k < 6, wm' (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + k) =
        wm (wm dvCurGraph + 6 * (ix.val * cf.G.d + h.val) + k) :=
      fun k hk => hMem _ (by omega) (by omega)
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG ix h
    exact ⟨(he 0 (by decide)).trans g0, (he 1 (by decide)).trans g1,
      (he 2 (by decide)).trans g2, (he 3 (by decide)).trans g3,
      (he 4 (by decide)).trans g4, (he 5 (by decide)).trans g5⟩
  · intro ix ig h
    have hp : ix.val * 2 ^ cf.G.L + ig.val < cf.nX * 2 ^ cf.G.L :=
      rp_mul_add_lt ix.isLt ig.isLt
    have ha : (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val <
        cf.nX * 2 ^ cf.G.L * cf.G.d := rp_mul_add_lt hp h.isLt
    exact (hMem _ (by omega) (by omega)).trans (hW ix ig h)

/-! ### Pure `canonRaise` indexing and slot formulas -/

private lemma rp_pow_split {m n : ℕ} (hmn : m ≤ n) : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by
  rw [← pow_add, Nat.add_sub_cancel' hmn]
private lemma rp_lt_of_two_pow_lt {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
private lemma rp_split_le (x r j : ℕ) (hr : 0 < r) :
    x / r + (if j < x % r then 1 else 0) ≤ x := by
  have hdm := Nat.div_add_mod x r; have hle := Nat.le_mul_of_pos_left (x / r) hr
  split_ifs <;> omega
private lemma rp_getElem_congr {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    {i : ℕ} (hi : i < l1.length) : l1[i]'hi = l2[i]'(h ▸ hi) := by subst h; rfl

private lemma rp_flatMap_const_length {α : Type*} :
    ∀ (N K : ℕ) (g : Fin N → List α), (∀ i, (g i).length = K) →
      ((List.finRange N).flatMap g).length = N * K
  | 0, _, _, _ => by simp
  | N + 1, K, g, hK => by
    rw [List.finRange_succ_last, List.flatMap_append, List.length_append,
      List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ih := rp_flatMap_const_length N K (fun i => g i.castSucc) (fun i => hK i.castSucc)
    change ((List.finRange N).flatMap fun i => g i.castSucc).length + (g (Fin.last N)).length = _
    rw [ih, hK (Fin.last N), Nat.add_mul, Nat.one_mul]

private lemma rp_flatMap_const_getElem {α : Type*} :
    ∀ (N K : ℕ) (g : Fin N → List α) (hK : ∀ i, (g i).length = K) (i : Fin N) (j : ℕ) (hj : j < K)
      (hlt : i.val * K + j < ((List.finRange N).flatMap g).length),
      ((List.finRange N).flatMap g)[i.val * K + j]'hlt = (g i)[j]'(by rw [hK i]; exact hj)
  | 0, _, _, _, i, _, _, _ => Fin.elim0 i
  | N + 1, K, g, hK, i, j, hj, hlt => by
    have hpref := rp_flatMap_const_length N K (fun t => g t.castSucc) (fun t => hK t.castSucc)
    have hsplit : (List.finRange (N + 1)).flatMap g =
        ((List.finRange N).flatMap fun t => g t.castSucc) ++ g (Fin.last N) := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [rp_getElem_congr hsplit hlt]
    by_cases hi : i.val < N
    · have hleft : i.val * K + j < ((List.finRange N).flatMap fun t => g t.castSucc).length :=
        hpref.symm ▸ rp_mul_add_lt hi hj
      rw [List.getElem_append_left hleft]
      have ih := rp_flatMap_const_getElem N K (fun t => g t.castSucc)
        (fun t => hK t.castSucc) ⟨i.val, hi⟩ j hj hleft
      simpa [show (⟨i.val, hi⟩ : Fin N).castSucc = i from Fin.ext rfl] using ih
    · have hiN : i.val = N := by omega
      have hge : ((List.finRange N).flatMap fun t => g t.castSucc).length ≤ i.val * K + j := by
        rw [hpref, hiN]; omega
      rw [List.getElem_append_right hge]
      have hsub : i.val * K + j - ((List.finRange N).flatMap fun t => g t.castSucc).length = j := by
        rw [hpref, hiN]; omega
      have hil : i = Fin.last N := Fin.ext hiN; subst hil; simp only [hsub]

private lemma rp_filterSubList_append {A V : Type*} [DecidableEq V] (l1 l2 : List A)
    (f : A → V) (v : V) :
    filterSubList (l1 ++ l2) f v = filterSubList l1 f v ++ filterSubList l2 f v := by
  simp only [filterSubList, List.filterMap_append]
private lemma rp_filterSubList_cons_pos {A V : Type*} [DecidableEq V] (a : A) (l : List A)
    (f : A → V) (v : V) (h : f a = v) :
    filterSubList (a :: l) f v = ⟨a, h⟩ :: filterSubList l f v := by
  simp only [filterSubList, List.filterMap_cons, dif_pos h]
private lemma rp_filterSubList_cons_neg {A V : Type*} [DecidableEq V] (a : A) (l : List A)
    (f : A → V) (v : V) (h : f a ≠ v) :
    filterSubList (a :: l) f v = filterSubList l f v := by
  simp only [filterSubList, List.filterMap_cons, dif_neg h]
private lemma rp_filterSubList_eq_nil {A V : Type*} [DecidableEq V] (l : List A) (f : A → V)
    (v : V) (h : ∀ a ∈ l, f a ≠ v) : filterSubList l f v = [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [rp_filterSubList_cons_neg a xs f v (h a (by simp))]
    exact ih fun b hb => h b (by simp [hb])
private lemma rp_filterSubList_take_succ_len {A V : Type*} [DecidableEq V]
    (l : List A) (f : A → V) (v : V) {t : ℕ} (ht : t < l.length) :
    (filterSubList (l.take (t + 1)) f v).length =
      (filterSubList (l.take t) f v).length + if f (l[t]'ht) = v then 1 else 0 := by
  have htk : l.take (t + 1) = l.take t ++ [l[t]'ht] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl
  rw [htk, rp_filterSubList_append, List.length_append]
  by_cases heq : f (l[t]'ht) = v
  · rw [rp_filterSubList_cons_pos _ _ _ _ heq, if_pos heq]; simp [filterSubList]
  · rw [rp_filterSubList_cons_neg _ _ _ _ heq, if_neg heq]; simp [filterSubList]

private lemma rp_listNumOfFilter_eq_of_getElem {A V : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq V] (allA : List A) (hnd : allA.Nodup) (hcomp : ∀ a, a ∈ allA)
    (f : A → V) {d : ℕ} (hcard : ∀ v, Fintype.card {a : A // f a = v} = d)
    (v : V) (k : ℕ) (hk : k < (filterSubList allA f v).length)
    (a : {a : A // f a = v}) (ha : (filterSubList allA f v)[k]'hk = a) :
    (listNumOfFilter allA hnd hcomp f hcard v a).val = k := by
  subst ha
  exact congrArg Fin.val ((listMemEquiv (filterSubList allA f v) (filterSubList_nodup allA hnd f v)
    (filterSubList_mem allA hcomp f v)).symm_apply_apply ⟨k, hk⟩)
private lemma rp_listNumOfFilter_take_len {A V : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq V] (allA : List A) (hnd : allA.Nodup) (hcomp : ∀ a, a ∈ allA)
    (f : A → V) {d : ℕ} (hcard : ∀ v, Fintype.card {a : A // f a = v} = d)
    {t : ℕ} (ht : t < allA.length) (v : V) (hv : f (allA[t]'ht) = v) :
    (listNumOfFilter allA hnd hcomp f hcard v ⟨allA[t]'ht, hv⟩).val =
      (filterSubList (allA.take t) f v).length := by
  have hsp : allA = allA.take t ++ allA[t]'ht :: allA.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have hfs : filterSubList allA f v = filterSubList (allA.take t) f v ++
      ⟨allA[t]'ht, hv⟩ :: filterSubList (allA.drop (t + 1)) f v := by
    conv_lhs => rw [hsp]
    rw [rp_filterSubList_append, rp_filterSubList_cons_pos _ _ _ _ hv]
  set s := (filterSubList (allA.take t) f v).length
  have hs : s < (filterSubList allA f v).length := by
    rw [hfs, List.length_append, List.length_cons]; omega
  refine rp_listNumOfFilter_eq_of_getElem allA hnd hcomp f hcard v s hs _ ?_
  rw [rp_getElem_congr hfs hs, List.getElem_append_right le_rfl]; simp

private lemma rp_canonRaiseArcList_length (cf : CanonCfg) (r : ℕ) :
    (canonRaiseArcList cf r).length = cf.nX * (cf.G.d * r) :=
  rp_flatMap_const_length cf.nX (cf.G.d * r) _ fun _ =>
    rp_flatMap_const_length cf.G.d r _ fun _ => by simp
private lemma rp_canonRaiseArcList_getElem (cf : CanonCfg) (r : ℕ)
    (ix : Fin cf.nX) (h : Fin cf.G.d) (j : Fin r)
    (hlt : ix.val * (cf.G.d * r) + (h.val * r + j.val) < (canonRaiseArcList cf r).length) :
    (canonRaiseArcList cf r)[ix.val * (cf.G.d * r) + (h.val * r + j.val)]'hlt =
      ((cf.eX ix, h), j) := by
  have hhj : h.val * r + j.val < cf.G.d * r := rp_mul_add_lt h.isLt j.isLt
  have h1 := rp_flatMap_const_getElem cf.nX (cf.G.d * r)
    (fun ix' => (List.finRange cf.G.d).flatMap fun h' =>
      (List.finRange r).map fun j' => ((cf.eX ix', h'), j'))
    (fun _ => rp_flatMap_const_length cf.G.d r _ fun _ => by simp) ix (h.val * r + j.val) hhj hlt
  rw [show (canonRaiseArcList cf r)[ix.val * (cf.G.d * r) + (h.val * r + j.val)]'hlt = _ from h1]
  have h2 := rp_flatMap_const_getElem cf.G.d r
    (fun h' => (List.finRange r).map fun j' => ((cf.eX ix, h'), j')) (fun _ => by simp) h j.val
    j.isLt (by rw [rp_flatMap_const_length cf.G.d r _ (fun _ => by simp)]; exact hhj)
  rw [h2]; simp

private lemma rp_filterSubList_raise_src (cf : CanonCfg) (r : ℕ) (ix : Fin cf.nX) :
    filterSubList (canonRaiseArcList cf r) (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix) =
      (List.finRange cf.G.d).flatMap fun h =>
        (List.finRange r).map fun j => ⟨((cf.eX ix, h), j), rfl⟩ := by
  let blk : Fin cf.nX → List (RaiseArc cf.G r) := fun ix' =>
    (List.finRange cf.G.d).flatMap fun h => (List.finRange r).map fun j => ((cf.eX ix', h), j)
  have hblk_ne : ∀ ix' : Fin cf.nX, ix' ≠ ix →
      filterSubList (blk ix') (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix) = [] := fun ix' hne =>
    rp_filterSubList_eq_nil _ _ _ fun a ha => by
      simp only [blk, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ha
      obtain ⟨_, _, rfl⟩ := ha; exact fun heq => hne (cf.eX.injective heq)
  have hblk_eq : filterSubList (blk ix) (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix) =
      (List.finRange cf.G.d).flatMap fun h =>
        (List.finRange r).map fun j => ⟨((cf.eX ix, h), j), rfl⟩ := by
    simp only [filterSubList, blk, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
    exact List.flatMap_congr fun _ _ => by simp
  have haux : ∀ l : List (Fin cf.nX), l.Nodup →
      filterSubList (l.flatMap blk) (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix) =
        if ix ∈ l then filterSubList (blk ix) (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix)
        else [] := by
    intro l hnd; induction l with
    | nil => simp [filterSubList]
    | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, rp_filterSubList_append, ih hys]
      by_cases hyx : y = ix
      · subst hyx; rw [if_neg hy, if_pos (by simp), List.append_nil]
      · rw [hblk_ne y hyx, List.nil_append]; simp only [List.mem_cons, Ne.symm hyx, false_or]
  change filterSubList ((List.finRange cf.nX).flatMap blk) _ _ = _
  rw [haux _ (List.nodup_finRange _), if_pos (List.mem_finRange ix), hblk_eq]

private lemma rp_canonRaiseOutNum_val (cf : CanonCfg) (m n : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (x : cf.G.X) (h : Fin cf.G.d) (j : Fin (2 ^ (n - m))) :
    (canonRaiseOutNum cf m n hmn hd x ⟨((x, h), j), rfl⟩).val = h.val * 2 ^ (n - m) + j.val := by
  obtain ⟨ix, rfl⟩ := cf.eX.surjective x; let r := 2 ^ (n - m)
  have hdr : cf.G.d * r = 2 ^ n := by rw [hd, rp_pow_split hmn]
  have hfs := rp_filterSubList_raise_src cf r ix
  have hlen : (filterSubList (canonRaiseArcList cf r)
      (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix)).length = cf.G.d * r := by
    rw [hfs]; exact rp_flatMap_const_length cf.G.d r _ fun _ => by simp
  have hk : h.val * r + j.val < (filterSubList (canonRaiseArcList cf r)
      (fun a : RaiseArc cf.G r => a.1.1) (cf.eX ix)).length :=
    hlen.symm ▸ rp_mul_add_lt h.isLt j.isLt
  refine rp_listNumOfFilter_eq_of_getElem (canonRaiseArcList cf r) (canonRaiseArcList_nodup cf r)
    (canonRaiseArcList_mem cf r) (fun a : RaiseArc cf.G r => a.1.1)
    (fun v => (card_raise_src cf.G r v).trans hdr) (cf.eX ix) (h.val * r + j.val) hk
    ⟨((cf.eX ix, h), j), rfl⟩ ?_
  rw [rp_getElem_congr hfs hk]
  have hg := rp_flatMap_const_getElem cf.G.d r
    (fun h' => (List.finRange r).map fun j' =>
      (⟨((cf.eX ix, h'), j'), rfl⟩ : {a : RaiseArc cf.G r // a.1.1 = cf.eX ix}))
    (fun _ => by simp) h j.val j.isLt (by
      rw [rp_flatMap_const_length cf.G.d r _ (fun _ => by simp)]; exact rp_mul_add_lt h.isLt j.isLt)
  rw [hg]; simp

private lemma rp_canonRaise_outSlot_lt {cf : CanonCfg} {m n : ℕ} (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (h : Fin cf.G.d) (j : Fin (2 ^ (n - m))) :
    h.val * 2 ^ (n - m) + j.val < 2 ^ n :=
  (rp_mul_add_lt h.isLt j.isLt).trans_eq (by rw [hd, rp_pow_split hmn])
private lemma rp_canonRaise_arcSlot_apply (cf : CanonCfg) (m n : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (x : cf.G.X) (h : Fin cf.G.d) (j : Fin (2 ^ (n - m))) :
    arcSlotEquiv (fun a : RaiseArc cf.G (2 ^ (n - m)) => a.1.1)
      (canonRaiseOutNum cf m n hmn hd) ((x, h), j) =
      (x, ⟨h.val * 2 ^ (n - m) + j.val, rp_canonRaise_outSlot_lt hmn hd h j⟩) :=
  Prod.ext rfl (Fin.ext (rp_canonRaiseOutNum_val cf m n hmn hd x h j))
private lemma rp_canonRaise_arcSlot_symm (cf : CanonCfg) (m n : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (x : cf.G.X) (h' : Fin (2 ^ n)) :
    let r := 2 ^ (n - m)
    let h : Fin cf.G.d := ⟨h'.val / r, by
      rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
    let j : Fin r := ⟨h'.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (arcSlotEquiv (fun a : RaiseArc cf.G r => a.1.1)
      (canonRaiseOutNum cf m n hmn hd)).symm (x, h') = ((x, h), j) := by
  intro r h j
  apply (arcSlotEquiv (fun a : RaiseArc cf.G r => a.1.1) (canonRaiseOutNum cf m n hmn hd)).injective
  rw [Equiv.apply_symm_apply, rp_canonRaise_arcSlot_apply]
  refine Prod.ext rfl (Fin.ext ?_)
  change h'.val = h'.val / r * r + h'.val % r; rw [Nat.mul_comm, Nat.div_add_mod]

private lemma rp_canonRaise_fineList_val (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ)
    (hd_pos : 0 < cf.G.d) (hd'_pos : 0 < (canonRaiseCfg cf m n L hmn hd hL).G.d)
    (c : Fin (cf.nX * 2 ^ cf.G.L * cf.G.d))
    (k : Fin (refineFineList (sh := laneShape cf.G b) (canonRaiseFine cf m n L hmn hd hL)
      (canonArcEquiv cf hd_pos)
      (canonArcEquiv (canonRaiseCfg cf m n L hmn hd hL) hd'_pos) c).length) :
    ((refineFineList (sh := laneShape cf.G b) (canonRaiseFine cf m n L hmn hd hL)
      (canonArcEquiv cf hd_pos)
      (canonArcEquiv (canonRaiseCfg cf m n L hmn hd hL) hd'_pos) c)[k.val]'k.isLt).val =
      c.val * 2 ^ (n - m) + k.val := by
  let cf' := canonRaiseCfg cf m n L hmn hd hL
  let cA := canonArcEquiv cf hd_pos; let cA' := canonArcEquiv cf' hd'_pos; let a := cA c
  let jf : Fin (2 ^ (n - m)) :=
    ⟨k.val, k.isLt.trans_eq (canonRaise_refineFineList_length cf m n L hmn hd hL b cA cA' c)⟩
  have hsym : (refineFineList (sh := laneShape cf.G b)
      (canonRaiseFine cf m n L hmn hd hL) cA cA' c)[k.val]'k.isLt =
      cA'.symm (canonRaiseArcEquiv cf m n L hmn hd hL
        ((a.1, jf), fun i => a.2 (Fin.cast hL.symm i))) := by
    simp only [refineFineList, List.getElem_map, canonRaiseFine, List.getElem_finRange, a, jf]; rfl
  have haeq : canonRaiseArcEquiv cf m n L hmn hd hL
      ((a.1, jf), fun i => a.2 (Fin.cast hL.symm i)) =
      ((a.1.1, ⟨a.1.2.val * 2 ^ (n - m) + k.val,
        rp_canonRaise_outSlot_lt hmn hd a.1.2 jf⟩), fun i => a.2 (Fin.cast hL.symm i)) :=
    Prod.ext (rp_canonRaise_arcSlot_apply cf m n hmn hd a.1.1 a.1.2 jf) rfl
  rw [hsym, haeq]
  have hc_val : c.val = ((cf.eX.symm a.1.1).val * 2 ^ cf.G.L +
      (finVecEquiv cf.G.L a.2).val) * cf.G.d + a.1.2.val := by
    have h0 := laneArcEquiv_symm_val cf hd_pos a
    rwa [show (laneArcEquiv cf hd_pos).symm a = c from cA.symm_apply_apply c] at h0
  change ((cf.eX.symm a.1.1).val * 2 ^ L +
      (finVecEquiv L (fun i => a.2 (Fin.cast hL.symm i))).val) * 2 ^ n +
      (a.1.2.val * 2 ^ (n - m) + k.val) = _
  have h2L : (cf.eX.symm a.1.1).val * 2 ^ L = (cf.eX.symm a.1.1).val * 2 ^ cf.G.L := by rw [hL]
  have h2n : 2 ^ n = cf.G.d * 2 ^ (n - m) := by rw [hd, rp_pow_split hmn]
  rw [finVecEquiv_cast_apply hL, h2L, h2n, hc_val]; ring

private lemma rp_mod_pow_mod {m n e : ℕ} (hmn : m ≤ n) :
    (e % 2 ^ n) % 2 ^ (n - m) = e % 2 ^ (n - m) :=
  Nat.mod_mod_of_dvd e ⟨2 ^ m, by rw [Nat.mul_comm, rp_pow_split hmn]⟩
private lemma rp_div_pow_eq {m n e : ℕ} (hmn : m ≤ n) :
    e / 2 ^ (n - m) = e / 2 ^ n * 2 ^ m + (e % 2 ^ n) / 2 ^ (n - m) := by
  set r := 2 ^ (n - m); have hsp : 2 ^ n = 2 ^ m * r := (rp_pow_split hmn).symm
  have he : e = r * (e / 2 ^ n * 2 ^ m) + e % 2 ^ n :=
    (Nat.div_add_mod e (2 ^ n)).symm.trans (by rw [hsp]; ring)
  conv_lhs => rw [he]
  rw [Nat.mul_add_div (Nat.two_pow_pos _)]
private lemma rp_base_div_eq {m n ix h' : ℕ} (hmn : m ≤ n) :
    (ix * 2 ^ n + h') / 2 ^ (n - m) = ix * 2 ^ m + h' / 2 ^ (n - m) := by
  have hsp : ix * 2 ^ n + h' = 2 ^ (n - m) * (ix * 2 ^ m) + h' := by rw [← rp_pow_split hmn]; ring
  rw [hsp, Nat.mul_add_div (Nat.two_pow_pos _)]

private lemma rp_canonRaise_arc_facts (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (b : cf.G.Arc → ℕ)
    (hd'_pos : 0 < (canonRaiseCfg cf m n L hmn hd hL).G.d)
    (e : Fin ((canonRaiseCfg cf m n L hmn hd hL).nX *
      2 ^ (canonRaiseCfg cf m n L hmn hd hL).G.L * (canonRaiseCfg cf m n L hmn hd hL).G.d)) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL; let r := 2 ^ (n - m); let posIdx := e.val / 2 ^ n
    let h' : Fin (2 ^ n) := ⟨e.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    let h : Fin cf.G.d := ⟨h'.val / r, by
      rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
    let j : Fin r := ⟨e.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let ix : Fin cf.nX := ⟨posIdx / 2 ^ L, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr e.isLt⟩
    let ig : Fin (2 ^ cf.G.L) := ⟨posIdx % 2 ^ L, hL.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos L)⟩
    let ig' : Fin (2 ^ L) := ⟨posIdx % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩
    let f := canonArcEquiv cf' hd'_pos e
    let sh' := (laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b)
    f = ((cf.eX ix, h'), (finVecEquiv L).symm ig') ∧
    ((canonPosEquiv cf).symm (sh'.src f)).val = posIdx ∧
    ((canonPosEquiv cf).symm (sh'.dst f)).val =
      (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val * 2 ^ L +
        (ig.val ^^^ (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val) ∧
    canonRaiseWidth cf m n L hmn hd hL b f =
      Compression.nearlyEqualSplit (b ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig)) r j ∧
    e.val / r = (ix.val * 2 ^ cf.G.L + ig.val) * cf.G.d + h.val ∧
    (ix.val * 2 ^ n + h'.val) / r = ix.val * cf.G.d + h.val := by
  intro cf' r posIdx h' h j ix ig ig' f sh'
  have hpos_eq : ix.val * 2 ^ L + ig'.val = posIdx := by
    dsimp only [ix, ig']; rw [Nat.mul_comm, Nat.div_add_mod]
  have he_eq : (ix.val * 2 ^ L + ig'.val) * 2 ^ n + h'.val = e.val := by
    rw [hpos_eq]; dsimp only [posIdx, h']; rw [Nat.mul_comm, Nat.div_add_mod]
  have hf : f = ((cf.eX ix, h'), (finVecEquiv L).symm ig') :=
    (congrArg (canonArcEquiv cf' hd'_pos) (Fin.ext he_eq.symm)).trans
      (canonArcEquiv_apply cf' hd'_pos ix ig' h')
  have hj_eq : (⟨h'.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin r) = j :=
    Fin.ext (rp_mod_pow_mod hmn)
  have hsym : (canonRaiseArcEquiv cf m n L hmn hd hL).symm f =
      (((cf.eX ix, h), j), (finVecEquiv L).symm ig') := by
    rw [hf]; refine Prod.ext ?_ rfl
    have hs := rp_canonRaise_arcSlot_symm cf m n hmn hd (cf.eX ix) h'
    dsimp only at hs; rwa [hj_eq] at hs
  have hg_cast : (fun i : Fin cf.G.L => (finVecEquiv L).symm ig' (Fin.cast hL i)) =
      (finVecEquiv cf.G.L).symm ig := funext fun i => finVecEquiv_symm_cast hL.symm ig' i
  have hold : canonRaiseOld cf m n L hmn hd hL f =
      ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) := by
    dsimp only [canonRaiseOld]; rw [hsym, hg_cast]
  have hmulL : ∀ z : ℕ, z * 2 ^ cf.G.L = z * 2 ^ L := fun z => by rw [hL]
  have hmulD : ∀ z : ℕ, z * cf.G.d = z * 2 ^ m := fun z => by rw [hd]
  refine ⟨hf, ?_, ?_, by dsimp only [canonRaiseWidth]; rw [hsym, hg_cast], ?_,
    by rw [rp_base_div_eq hmn, hmulD]⟩
  · change ((canonPosEquiv cf).symm (cf.G.arcSrc (canonRaiseOld cf m n L hmn hd hL f))).val = _
    rw [hold]; change ((canonPosEquiv cf).symm (cf.eX ix, (finVecEquiv cf.G.L).symm ig)).val = _
    rw [canonPosEquiv_symm, hmulL]; exact hpos_eq
  · change ((canonPosEquiv cf).symm (cf.G.arcDst (canonRaiseOld cf m n L hmn hd hL f))).val = _
    rw [hold]; change ((lanePosEquiv cf).symm
      (cf.G.dst (cf.eX ix, h), (finVecEquiv cf.G.L).symm ig + cf.G.displ (cf.eX ix, h))).val = _
    rw [lanePosEquiv_symm_val, finVecEquiv_add, Equiv.apply_symm_apply, hmulL]
  · rw [rp_div_pow_eq hmn, hmulL, hmulD]
    change posIdx * 2 ^ m + h.val = (ix.val * 2 ^ L + ig'.val) * 2 ^ m + h.val; rw [hpos_eq]

private lemma rp_canonRaiseGraph_entry (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n)
    (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L) (ix : Fin cf.nX) (h' : Fin (2 ^ n)) :
    let G' := canonRaiseGraph cf m n L hmn hd hL; let r := 2 ^ (n - m)
    let h : Fin cf.G.d := ⟨h'.val / r, by
      rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
    let t := ix.val * 2 ^ n + h'.val
    G'.dst (cf.eX ix, h') = cf.G.dst (cf.eX ix, h) ∧
    (finVecEquiv L (G'.displ (cf.eX ix, h'))).val =
      (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val ∧
    (G'.inSlot (cf.eX ix, h')).val = (filterSubList ((canonRaiseArcList cf r).take t)
      (fun a : RaiseArc cf.G r => cf.G.dst a.1) (cf.G.dst (cf.eX ix, h))).length ∧
    G'.inBase (cf.G.dst (cf.eX ix, h)) (G'.inSlot (cf.eX ix, h')) = (cf.eX ix, h') := by
  intro G' r h t; let j : Fin r := ⟨h'.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hsym : (arcSlotEquiv (fun a : RaiseArc cf.G r => a.1.1)
      (canonRaiseOutNum cf m n hmn hd)).symm (cf.eX ix, h') = ((cf.eX ix, h), j) :=
    rp_canonRaise_arcSlot_symm cf m n hmn hd (cf.eX ix) h'
  have hdst : G'.dst (cf.eX ix, h') = cf.G.dst (cf.eX ix, h) := by
    change cf.G.dst ((arcSlotEquiv _ (canonRaiseOutNum cf m n hmn hd)).symm (cf.eX ix, h')).1 = _
    rw [hsym]
  have hdisp : (finVecEquiv L (G'.displ (cf.eX ix, h'))).val =
      (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val := by
    have hd0 : G'.displ (cf.eX ix, h') =
        fun i => cf.G.displ (cf.eX ix, h) (Fin.cast hL.symm i) := by
      change (fun i => cf.G.displ ((arcSlotEquiv _ (canonRaiseOutNum cf m n hmn hd)).symm
        (cf.eX ix, h')).1 (Fin.cast hL.symm i)) = _; rw [hsym]
    rw [hd0, finVecEquiv_cast_apply hL]
  have hdr : cf.G.d * r = 2 ^ n := by rw [hd, rp_pow_split hmn]
  have ht_eq : t = ix.val * (cf.G.d * r) + (h.val * r + j.val) := by
    dsimp only [t, h, j]; rw [hdr, Nat.mul_comm (h'.val / r) r, Nat.div_add_mod]
  have ht_lt : t < (canonRaiseArcList cf r).length := by
    rw [rp_canonRaiseArcList_length, hdr]; exact rp_mul_add_lt ix.isLt h'.isLt
  have hget : (canonRaiseArcList cf r)[t]'ht_lt = ((cf.eX ix, h), j) := by
    simpa [← ht_eq] using rp_canonRaiseArcList_getElem cf r ix h j (by rwa [← ht_eq])
  have hin : (G'.inSlot (cf.eX ix, h')).val = (filterSubList ((canonRaiseArcList cf r).take t)
      (fun a : RaiseArc cf.G r => cf.G.dst a.1) (cf.G.dst (cf.eX ix, h))).length := by
    change (arcSlotEquiv (fun a : RaiseArc cf.G r => cf.G.dst a.1) (canonRaiseInNum cf m n hmn hd)
      ((arcSlotEquiv _ (canonRaiseOutNum cf m n hmn hd)).symm (cf.eX ix, h'))).2.val = _
    rw [hsym]
    change (canonRaiseInNum cf m n hmn hd (cf.G.dst (cf.eX ix, h))
      ⟨((cf.eX ix, h), j), rfl⟩).val = _
    have htv : cf.G.dst ((canonRaiseArcList cf r)[t]'ht_lt).1 = cf.G.dst (cf.eX ix, h) := by
      rw [hget]
    rw [show (⟨((cf.eX ix, h), j), rfl⟩ :
        {a : RaiseArc cf.G r // cf.G.dst a.1 = cf.G.dst (cf.eX ix, h)}) =
        ⟨(canonRaiseArcList cf r)[t]'ht_lt, htv⟩ from Subtype.ext hget.symm]
    exact rp_listNumOfFilter_take_len (canonRaiseArcList cf r) (canonRaiseArcList_nodup cf r)
      (canonRaiseArcList_mem cf r) (fun a : RaiseArc cf.G r => cf.G.dst a.1)
      (fun v => (card_raise_dst cf.G r v).trans hdr) ht_lt _ htv
  exact ⟨hdst, hdisp, hin, G'.inBij.injective
    (Prod.ext ((G'.dst_inBase _ _).trans hdst.symm) (G'.inSlot_inBase _ _))⟩

/-! ### Private `MemStmt` micro-lemmas -/

private structure RpEnv (w : ℕ) where
  (R A u : ℕ)
  (Dc om : ℕ → ℕ)
  (hw : 9 ≤ w)

private def rpVarsInB : HExpr → Bool
  | .const _ => true | .var s => decide (32 ≤ s ∧ s < 294)
  | .bin _ e1 e2 => rpVarsInB e1 && rpVarsInB e2 | .load e | .descr e => rpVarsInB e
private lemma rp_vi {w : ℕ} (h294 : 294 ≤ 2 ^ w) :
    ∀ {e : HExpr}, rpVarsInB e = true → e.VarsIn 32 (2 ^ w)
  | .const _, _ => trivial
  | .var _, h => ⟨(of_decide_eq_true h).1, lt_of_lt_of_le (of_decide_eq_true h).2 h294⟩
  | .bin _ _ _, h =>
    ⟨rp_vi h294 (Bool.and_eq_true _ _ |>.mp h).1, rp_vi h294 (Bool.and_eq_true _ _ |>.mp h).2⟩
  | .load e, h => rp_vi (e := e) h294 h | .descr e, h => rp_vi (e := e) h294 h
private lemma rp_512 {w : ℕ} (hw : 9 ≤ w) : 512 ≤ 2 ^ w :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)
private lemma rp_256_half {w : ℕ} (hw : 9 ≤ w) : 256 ≤ 2 ^ (w - 1) :=
  le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))

private def RpOK (s : MemStmt) (K : ℕ) : Prop :=
  (∀ w, 32 ≤ 2 ^ w → 294 ≤ 2 ^ w → s.AllSlotsLt (2 ^ w)) ∧
  (∀ Bnd, K < Bnd → s.maxConst < Bnd) ∧ s.NoStoreOut = true
private lemma rpOK_a {dst K : ℕ} {e : HExpr} (hd : dst < 294 := by decide)
    (hsp : e.depth ≤ 32 := by simp [HExpr.depth]) (hv : rpVarsInB e = true := by rfl)
    (hmc : e.maxConst ≤ K := by simp only [HExpr.maxConst]; omega) : RpOK (hAssign dst e) K :=
  ⟨fun w h32 h294 => hAssign_allSlotsLt w dst e (lt_of_lt_of_le hd h294) h32 hsp (rp_vi h294 hv),
   fun _ hB => by rw [hAssign_maxConst]; exact lt_of_le_of_lt hmc hB, hAssign_noStoreOut dst e⟩
private lemma rpOK_s {K : ℕ} {a v : HExpr} (h1 : a.depth ≤ 32 := by simp [HExpr.depth])
    (h2 : 1 + v.depth ≤ 32 := by simp [HExpr.depth])
    (hva : rpVarsInB a = true := by rfl) (hvv : rpVarsInB v = true := by rfl)
    (hma : a.maxConst ≤ K := by simp only [HExpr.maxConst]; omega)
    (hmv : v.maxConst ≤ K := by simp only [HExpr.maxConst]; omega) : RpOK (hStore a v) K :=
  ⟨fun w h32 h294 => hStore_allSlotsLt w a v h32 h1 h2 (rp_vi h294 hva) (rp_vi h294 hvv),
   fun _ hB => by
     rw [hStore_maxConst]; exact max_lt (lt_of_le_of_lt hma hB) (lt_of_le_of_lt hmv hB),
   hStore_noStoreOut a v⟩
private lemma rpOK_for {hiReg K : ℕ} {s : MemStmt} (hs : RpOK s K)
    (hhi : 32 ≤ hiReg ∧ hiReg < 294 := by decide) (h1 : 1 ≤ K := by omega) :
    RpOK (hForRange dvI dvIBnd (eC 0) (eV hiReg) s) K :=
  ⟨fun w h32 h294 => hForRange_allSlotsLt w dvI dvIBnd (eC 0) (eV hiReg) s h32
     ⟨by decide, lt_of_lt_of_le (by decide) h294⟩ (lt_of_lt_of_le (by decide) h294)
     (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial
     ⟨hhi.1, lt_of_lt_of_le hhi.2 h294⟩ (hs.1 w h32 h294),
   fun Bnd hB => by
     simp only [hForRange_maxConst, HExpr.maxConst, max_lt_iff]
     exact ⟨by omega, by omega, by omega, hs.2.1 Bnd hB⟩,
   hForRange_noStoreOut _ _ _ _ hs.2.2⟩
private def RpOKAll (K : ℕ) : List MemStmt → Prop
  | [] => True | [s] => RpOK s K | s :: t :: ss => RpOK s K ∧ RpOKAll K (t :: ss)
private lemma rpOK_all_mem {K : ℕ} : ∀ {ss : List MemStmt}, RpOKAll K ss → ∀ s ∈ ss, RpOK s K
  | [], _, _, h => by cases h
  | [_], h, _, hm => by rcases List.mem_singleton.mp hm with rfl; exact h
  | _ :: _ :: _, ⟨h1, h2⟩, _, hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h1) (rpOK_all_mem h2 _)
private lemma rpOK_all {K : ℕ} {ss : List MemStmt} (h : RpOKAll K ss) : RpOK (mSeqList ss) K :=
  have hm := rpOK_all_mem h
  ⟨fun w h32 h294 => hAllSlotsLt_mSeqList ss fun s hs => (hm s hs).1 w h32 h294,
   fun Bnd hB => mSeqList_maxConst_lt ss (by omega) fun s hs => (hm s hs).2.1 Bnd hB,
   MemStmt.noStoreOut_mSeqList ss fun s hs => (hm s hs).2.2⟩

private lemma rp_not_mem_300 {l : List ℕ} (hl : l.all (· < 300) = true) {x : ℕ} (hx : 300 ≤ x) :
    x ∉ l := fun h => by have := of_decide_eq_true (List.all_eq_true.mp hl x h); omega
private lemma rp_not_mem_sub {l1 l2 : List ℕ} (hsub : l1.all (l2.contains ·) = true) {x : ℕ}
    (hx : x ∉ l2) : x ∉ l1 := fun h =>
  hx (List.contains_iff_mem.mp (List.all_eq_true.mp hsub x h))
private lemma rp_ne_mem {l : List ℕ} {d x : ℕ} (hd : l.contains d = true) (hx : x ∉ l) : x ≠ d :=
  fun h => hx (h ▸ List.contains_iff_mem.mp hd)
private lemma rp_nmem {l : List ℕ} {x : ℕ} (h : l.contains x = false) : x ∉ l := fun hm => by
  rw [List.contains_iff_mem.mpr hm] at h; cases h
private lemma rp_ne_300 {s x : ℕ} (hs : s < 300) (hx : 300 ≤ x) : s ≠ x := by omega
private lemma rp_32 {x : ℕ} (hx : 300 ≤ x) : 32 ≤ x := le_trans (by decide) hx
private lemma rp_ge_add {a b : ℕ} (ha : 300 ≤ a) : 300 ≤ a + b := le_trans ha (Nat.le_add_right _ _)
private lemma rp_idx_lt {p k i n d : ℕ} (hi : i < n) (hd : d < k) : p + k * i + d < p + k * n := by
  have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
  rw [Nat.mul_add, Nat.mul_one] at h1; omega
private lemma rp_rng_mono {x a b c d : ℕ} (h1 : a ≤ c) (h2 : d ≤ b) (h : x < a ∨ b ≤ x) :
    x < c ∨ d ≤ x := h.imp (fun hx => lt_of_lt_of_le hx h1) (fun hx => le_trans h2 hx)

private def RpSc (w0 w1 : ℕ → ℕ) (l : List ℕ) : Prop :=
  ∀ s, 32 ≤ s → s < 300 → s ∉ l → w1 s = w0 s

private lemma RpSc.get {w0 w1 : ℕ → ℕ} {l : List ℕ} (h : RpSc w0 w1 l) {s v : ℕ} (hv : w0 s = v)
    (h1 : 32 ≤ s := by decide) (h2 : s < 300 := by decide)
    (hn : l.contains s = false := by rfl) : w1 s = v := (h s h1 h2 (rp_nmem hn)).trans hv
private lemma RpSc.trans {w0 w1 w2 : ℕ → ℕ} {l1 l2 : List ℕ}
    (h1 : RpSc w0 w1 l1) (h2 : RpSc w1 w2 l2) : RpSc w0 w2 (l2 ++ l1) := fun s a b hn =>
  (h2 s a b fun m => hn (List.mem_append_left _ m)).trans
    (h1 s a b fun m => hn (List.mem_append_right _ m))
private lemma RpSc.sub {w0 w1 : ℕ → ℕ} {l1 l2 : List ℕ} (h : RpSc w0 w1 l1)
    (hs : l1.all (l2.contains ·) = true := by rfl) : RpSc w0 w1 l2 :=
  fun s a b hn => h s a b (rp_not_mem_sub hs hn)
private lemma RpSc.of_st {w0 w1 : ℕ → ℕ} {a : ℕ} (ha : 300 ≤ a)
    (h : ∀ x, 32 ≤ x → x ≠ a → w1 x = w0 x) : RpSc w0 w1 [] :=
  fun s h1 h2 _ => h s h1 (rp_ne_300 h2 ha)
private lemma RpSc.of_rng {w0 w1 : ℕ → ℕ} {l : List ℕ} {lo hi : ℕ} (hlo : 300 ≤ lo)
    (h : ∀ x, 32 ≤ x → x ∉ l → (x < lo ∨ hi ≤ x) → w1 x = w0 x) : RpSc w0 w1 l :=
  fun s h1 h2 hn => h s h1 hn (Or.inl (lt_of_lt_of_le h2 hlo))
private lemma RpSc.of_rng2 {w0 w1 : ℕ → ℕ} {l : List ℕ} {lo1 hi1 lo2 hi2 : ℕ}
    (hl1 : 300 ≤ lo1) (hl2 : 300 ≤ lo2)
    (h : ∀ x, 32 ≤ x → x ∉ l → (x < lo1 ∨ hi1 ≤ x) → (x < lo2 ∨ hi2 ≤ x) → w1 x = w0 x) :
    RpSc w0 w1 l :=
  fun s h1 h2 hn => h s h1 hn (Or.inl (lt_of_lt_of_le h2 hl1)) (Or.inl (lt_of_lt_of_le h2 hl2))
private lemma RpSc.geom {w0 w1 : ℕ → ℕ} {l : List ℕ} {cf : CanonCfg} {b : cf.G.Arc → ℕ}
    {hpLo hp0 : ℕ} (h : RpSc w0 w1 l) (hS : RaiseGeomMem w0 cf b hpLo hp0)
    (hm : ∀ x, hpLo ≤ x → x < hp0 → w1 x = w0 x)
    (hd : ([dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths] : List ℕ).all
      (fun s => !l.contains s) = true := by rfl) : RaiseGeomMem w1 cf b hpLo hp0 := by
  have hk : ∀ s ∈ ([dvCurNX, dvCurD, dvCurL, dvCurNumPos, dvCurGraph, dvCurWidths] : List ℕ),
      32 ≤ s → s < 300 → w1 s = w0 s := fun s hs h1 h2 =>
    h s h1 h2 (rp_nmem (by simpa using List.all_eq_true.mp hd s hs))
  exact raiseGeomMem_frame hS
    ⟨hk _ (by simp) (by decide) (by decide), hk _ (by simp) (by decide) (by decide),
     hk _ (by simp) (by decide) (by decide), hk _ (by simp) (by decide) (by decide),
     hk _ (by simp) (by decide) (by decide), hk _ (by simp) (by decide) (by decide)⟩ hm

private def RpFr (w0 w1 : ℕ → ℕ) (l : List ℕ) : Prop := ∀ x, 32 ≤ x → x ∉ l → w1 x = w0 x

private lemma RpFr.get {w0 w1 : ℕ → ℕ} {l : List ℕ} (h : RpFr w0 w1 l) {s v : ℕ} (hv : w0 s = v)
    (hs : 32 ≤ s := by decide) (hn : l.contains s = false := by rfl) : w1 s = v :=
  (h s hs (rp_nmem hn)).trans hv
private lemma RpFr.mem {w0 w1 : ℕ → ℕ} {l : List ℕ} (h : RpFr w0 w1 l) {z : ℕ} (hz : 300 ≤ z)
    (hl : l.all (· < 300) = true := by rfl) : w1 z = w0 z :=
  h z (rp_32 hz) (rp_not_mem_300 hl hz)
private lemma RpFr.trans {w0 w1 w2 : ℕ → ℕ} {l1 l2 : List ℕ}
    (h1 : RpFr w0 w1 l1) (h2 : RpFr w1 w2 l2) : RpFr w0 w2 (l2 ++ l1) := fun x hx hn =>
  (h2 x hx fun m => hn (List.mem_append_left _ m)).trans
    (h1 x hx fun m => hn (List.mem_append_right _ m))
private lemma RpFr.sub {w0 w1 : ℕ → ℕ} {l1 l2 : List ℕ} (h : RpFr w0 w1 l1)
    (hs : l1.all (l2.contains ·) = true := by rfl) : RpFr w0 w1 l2 :=
  fun x hx hn => h x hx (rp_not_mem_sub hs hn)
private lemma RpFr.sc {w0 w1 : ℕ → ℕ} {l : List ℕ} (h : RpFr w0 w1 l) : RpSc w0 w1 l :=
  fun s h1 _ hn => h s h1 hn

private def RpSpec {w : ℕ} (E : RpEnv w) (s : MemStmt) (wm : ℕ → ℕ) (cost : ℕ)
    (Q : (ℕ → ℕ) → Prop) : Prop :=
  (∀ x, wm x < 2 ^ w) → ∀ rem, cost ≤ rem → ∃ wm' rem',
    evalMemStmt w E.R E.A E.u E.Dc s wm E.om rem = some (wm', E.om, rem') ∧
    rem - cost ≤ rem' ∧ (∀ x, wm' x < 2 ^ w) ∧ Q wm'

private lemma rp_bind {w : ℕ} {E : RpEnv w} {s1 s2 : MemStmt} {wm : ℕ → ℕ} {c1 c2 : ℕ}
    {Q1 Q2 : (ℕ → ℕ) → Prop} (h1 : RpSpec E s1 wm c1 Q1)
    (h2 : ∀ w1, Q1 w1 → RpSpec E s2 w1 c2 Q2) : RpSpec E (.seq s1 s2) wm (c1 + c2) Q2 :=
  fun hwm rem hrem => by
    obtain ⟨w1, r1, e1, hc1, hw1, hq1⟩ := h1 hwm rem (by omega)
    obtain ⟨w2, r2, e2, hc2, hw2, hq2⟩ := h2 w1 hq1 hw1 r1 (by omega)
    exact ⟨w2, r2, hMemStmt_seq_eq (le_trans (by decide) E.hw) hwm e1 e2, by omega, hw2, hq2⟩
private lemma rp_cost {w : ℕ} {E : RpEnv w} {s : MemStmt} {wm : ℕ → ℕ} {c1 c2 : ℕ}
    {Q : (ℕ → ℕ) → Prop} (hc : c1 ≤ c2) (h : RpSpec E s wm c1 Q) : RpSpec E s wm c2 Q :=
  fun hwm rem hrem => by
    obtain ⟨w1, r1, e1, hc1, hw1, hq1⟩ := h hwm rem (le_trans hc hrem)
    exact ⟨w1, r1, e1, by omega, hw1, hq1⟩
private lemma rp_post {w : ℕ} {E : RpEnv w} {s : MemStmt} {wm : ℕ → ℕ} {c : ℕ}
    {Q1 Q2 : (ℕ → ℕ) → Prop} (h : RpSpec E s wm c Q1) (hp : ∀ w1, Q1 w1 → Q2 w1) :
    RpSpec E s wm c Q2 := fun hwm rem hrem => by
  obtain ⟨w1, r1, e1, hc1, hw1, hq1⟩ := h hwm rem hrem; exact ⟨w1, r1, e1, hc1, hw1, hp w1 hq1⟩
private lemma rp_with_hwm {w : ℕ} {E : RpEnv w} {s : MemStmt} {wm : ℕ → ℕ} {c : ℕ}
    {Q : (ℕ → ℕ) → Prop} (h : (∀ x, wm x < 2 ^ w) → RpSpec E s wm c Q) : RpSpec E s wm c Q :=
  fun hwm => h hwm hwm
private abbrev RpUpdA {w : ℕ} (E : RpEnv w) (s : MemStmt) (wm : ℕ → ℕ) (cost dst val : ℕ) : Prop :=
  RpSpec E s wm cost fun w' => w' dst = val ∧ RpFr wm w' [dst]
private abbrev RpUpdS {w : ℕ} (E : RpEnv w) (s : MemStmt) (wm : ℕ → ℕ) (cost addr val : ℕ) : Prop :=
  RpSpec E s wm cost fun w' => w' addr = val ∧ ∀ x, 32 ≤ x → x ≠ addr → w' x = wm x
private lemma rp_ev_var {w R A : ℕ} {Dc wm : ℕ → ℕ} {s v : ℕ} (h : wm s = v) :
    evalHExpr w R A Dc wm (eV s) = some v := by rw [← h]; exact evalHExpr_var s

private lemma rp_a_raw {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst cost val : ℕ} {e : HExpr}
    (hd : e.depth ≤ 32) (hv : e.VarsIn 32 (2 ^ w)) (hl : e.LoadsGe 32 w E.R E.A E.Dc wm)
    (hev : (∀ x, wm x < 2 ^ w) → evalHExpr w E.R E.A E.Dc wm e = some val)
    (hc : hExprCost w e + 24 ≤ cost := by dsimp only [hExprCost]; omega) :
    RpUpdA E (hAssign dst e) wm cost dst val := fun hwm rem hrem => by
  obtain ⟨w', r', he, hr, hw', hval, hf⟩ :=
    hDoAssign (R := E.R) (A := E.A) (u := E.u) (Dc := E.Dc) (om := E.om) (dst := dst) (e := e)
      (rem := rem) (le_trans (by decide) E.hw) hd hv hwm hl (hev hwm) (le_trans hc hrem)
  exact ⟨w', r', he, by omega, hw', hval, fun x hx hn => hf x hx fun h => hn (by simp [h])⟩
private lemma rp_s_raw {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {cost addr val : ℕ} {aE vE : HExpr}
    (hd1 : aE.depth ≤ 32) (hd2 : 1 + vE.depth ≤ 32)
    (hv1 : aE.VarsIn 32 (2 ^ w)) (hv2 : vE.VarsIn 32 (2 ^ w))
    (hl1 : aE.LoadsGe 32 w E.R E.A E.Dc wm) (hl2 : vE.LoadsGe 32 w E.R E.A E.Dc wm)
    (he1 : evalHExpr w E.R E.A E.Dc wm aE = some addr)
    (he2 : evalHExpr w E.R E.A E.Dc wm vE = some val)
    (hc : hExprCost w aE + hExprCost w vE + 30 ≤ cost := by dsimp only [hExprCost]; omega) :
    RpUpdS E (hStore aE vE) wm cost addr val := fun hwm rem hrem => by
  obtain ⟨w', r', he, hr, hw', hval, hf⟩ :=
    hDoStore (R := E.R) (A := E.A) (u := E.u) (Dc := E.Dc) (om := E.om) (addrE := aE) (valE := vE)
      (rem := rem) (le_trans (by decide) E.hw) hd1 hd2 hv1 hv2 hwm hl1 hl2 he1 he2
      (le_trans hc hrem)
  exact ⟨w', r', he, by omega, hw', hval, hf⟩
private lemma rp_a_vv {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 val : ℕ} {op : MemBinOp}
    (hs1 : 32 ≤ s1 ∧ s1 < 294) (hs2 : 32 ≤ s2 ∧ s2 < 294)
    (hev : (∀ x, wm x < 2 ^ w) →
      evalHExpr w E.R E.A E.Dc wm (.bin op (eV s1) (eV s2)) = some val)
    (hc : hExprCost w (.bin op (eV s1) (eV s2)) + 24 ≤ 120 := by dsimp only [hExprCost]; omega) :
    RpUpdA E (hAssign dst (.bin op (eV s1) (eV s2))) wm 120 dst val :=
  have _ := rp_512 E.hw
  rp_a_raw (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨hs2.1, by omega⟩⟩ ⟨trivial, trivial⟩ hev hc
private lemma rp_a_vc {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s c val : ℕ} {op : MemBinOp}
    (hs : 32 ≤ s ∧ s < 294)
    (hev : (∀ x, wm x < 2 ^ w) → evalHExpr w E.R E.A E.Dc wm (.bin op (eV s) (eC c)) = some val)
    (hc : hExprCost w (.bin op (eV s) (eC c)) + 24 ≤ 120 := by dsimp only [hExprCost]; omega) :
    RpUpdA E (hAssign dst (.bin op (eV s) (eC c))) wm 120 dst val :=
  have _ := rp_512 E.hw
  rp_a_raw (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩ ⟨trivial, trivial⟩ hev hc
private lemma rp_a_var {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s v : ℕ} (hv : wm s = v)
    (hs : 32 ≤ s ∧ s < 294 := by decide) : RpUpdA E (hAssign dst (eV s)) wm 50 dst v :=
  have _ := rp_512 E.hw
  rp_a_raw (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ trivial (fun _ => rp_ev_var hv)
private lemma rp_a_add_c {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a : ℕ} (c : ℕ)
    (ha : wm s = a) (hlt : a + c < 2 ^ w) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eAdd (eV s) (eC c))) wm 120 dst (a + c) :=
  rp_a_vc hs fun _ => evalHExpr_add (rp_ev_var ha) (evalHExpr_const (by omega)) hlt
private lemma rp_a_sub_c {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a : ℕ} (c : ℕ)
    (ha : wm s = a) (hle : c ≤ a) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eSub (eV s) (eC c))) wm 120 dst (a - c) :=
  rp_a_vc hs fun hwm =>
    have haw : a < 2 ^ w := ha ▸ hwm s
    evalHExpr_sub (rp_ev_var ha) (evalHExpr_const (by omega)) haw (by omega) hle
private lemma rp_a_add_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a b : ℕ}
    (ha : wm s1 = a) (hb : wm s2 = b) (hlt : a + b < 2 ^ w)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eAdd (eV s1) (eV s2))) wm 120 dst (a + b) :=
  rp_a_vv hs1 hs2 fun _ => evalHExpr_add (rp_ev_var ha) (rp_ev_var hb) hlt
private lemma rp_a_and_mask {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a k : ℕ}
    (ha : wm s1 = a) (hb : wm s2 = 2 ^ k - 1)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eAnd (eV s1) (eV s2))) wm 120 dst (a % 2 ^ k) :=
  rp_a_vv hs1 hs2 fun _ => by
    rw [← Nat.and_two_pow_sub_one_eq_mod a k]; exact evalHExpr_band (rp_ev_var ha) (rp_ev_var hb)
private lemma rp_a_xor_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a b : ℕ}
    (ha : wm s1 = a) (hb : wm s2 = b)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eXor (eV s1) (eV s2))) wm 120 dst (a ^^^ b) :=
  rp_a_vv hs1 hs2 fun _ => evalHExpr_xor (rp_ev_var ha) (rp_ev_var hb)
private lemma rp_a_ult_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a b : ℕ}
    (ha : wm s1 = a) (hb : wm s2 = b)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eUlt (eV s1) (eV s2))) wm 120 dst (if a < b then 1 else 0) :=
  rp_a_vv hs1 hs2 fun _ => evalHExpr_ult (rp_ev_var ha) (rp_ev_var hb)
private lemma rp_a_shl_1c {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst : ℕ} (k : ℕ) (hk : k < w) :
    RpUpdA E (hAssign dst (eShl (eC 1) (eC k))) wm 120 dst (2 ^ k) := by
  have _ := rp_512 E.hw; have h2k : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have hev := hEvalHExpr_shl (R := E.R) (A := E.A) (Dc := E.Dc) (wm := wm)
    (evalHExpr_const (v := 1) (by omega))
    (evalHExpr_const (lt_trans Nat.lt_two_pow_self h2k)) hk (by rwa [Nat.one_mul])
  rw [Nat.one_mul] at hev
  exact rp_a_raw (by simp [HExpr.depth]) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ => hev)
private lemma rp_a_shl_1v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s k : ℕ} (hsk : wm s = k)
    (hk : k < w) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eShl (eC 1) (eV s))) wm 120 dst (2 ^ k) := by
  have _ := rp_512 E.hw; have h2k : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have hev := hEvalHExpr_shl (R := E.R) (A := E.A) (Dc := E.Dc) (wm := wm)
    (evalHExpr_const (v := 1) (by omega)) (rp_ev_var hsk) hk (by rwa [Nat.one_mul])
  rw [Nat.one_mul] at hev
  exact rp_a_raw (by simp [HExpr.depth]) ⟨trivial, ⟨hs.1, by omega⟩⟩ ⟨trivial, trivial⟩
    (fun _ => hev)
private lemma rp_a_shl_vc {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a : ℕ} (k : ℕ)
    (ha : wm s = a) (hk : k < w) (hlt : a * 2 ^ k < 2 ^ w) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eShl (eV s) (eC k))) wm 120 dst (a * 2 ^ k) :=
  rp_a_vc hs fun _ => hEvalHExpr_shl (rp_ev_var ha)
    (evalHExpr_const (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) hk))) hk hlt
private lemma rp_a_shl_vv {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a k : ℕ}
    (ha : wm s1 = a) (hsk : wm s2 = k) (hk : k < w) (hlt : a * 2 ^ k < 2 ^ w)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eShl (eV s1) (eV s2))) wm 120 dst (a * 2 ^ k) :=
  rp_a_vv hs1 hs2 fun _ => hEvalHExpr_shl (rp_ev_var ha) (rp_ev_var hsk) hk hlt
private lemma rp_a_shr_vc {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a : ℕ} (k : ℕ)
    (ha : wm s = a) (hk : k < w) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eShr (eV s) (eC k))) wm 120 dst (a / 2 ^ k) :=
  rp_a_vc hs fun hwm => by
    rw [← Nat.shiftRight_eq_div_pow]
    exact evalHExpr_shr (rp_ev_var ha)
      (evalHExpr_const (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) hk)))
      hk (ha ▸ hwm s)
private lemma rp_a_shr_vv {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a k : ℕ}
    (ha : wm s1 = a) (hsk : wm s2 = k) (hk : k < w)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eShr (eV s1) (eV s2))) wm 120 dst (a / 2 ^ k) :=
  rp_a_vv hs1 hs2 fun hwm => by
    rw [← Nat.shiftRight_eq_div_pow]
    exact evalHExpr_shr (rp_ev_var ha) (rp_ev_var hsk) hk (ha ▸ hwm s1)
private lemma rp_a_add_mul {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s1 s2 a i : ℕ} (c : ℕ)
    (ha : wm s1 = a) (hi : wm s2 = i) (hlt : a + c * i < 2 ^ w) (hc : c < 256 := by decide)
    (hs1 : 32 ≤ s1 ∧ s1 < 294 := by decide) (hs2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpUpdA E (hAssign dst (eAdd (eV s1) (eMul (eV s2) (eC c)))) wm
      (66 * w + 210) dst (a + c * i) := by
  have _ := rp_512 E.hw; have _ := rp_256_half E.hw
  have hm : evalHExpr w E.R E.A E.Dc wm (eMul (eV s2) (eC c)) = some (c * i) := by
    rw [Nat.mul_comm c i]
    exact evalHExpr_mul (rp_ev_var hi) (evalHExpr_const (by omega))
      (by rw [Nat.mul_comm]; omega) (by omega)
  exact rp_a_raw (by simp [HExpr.depth]) ⟨⟨hs1.1, by omega⟩, ⟨⟨hs2.1, by omega⟩, trivial⟩⟩
    ⟨trivial, ⟨trivial, trivial⟩⟩ (fun _ => evalHExpr_add (rp_ev_var ha) hm hlt)
private lemma rp_a_load_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a v : ℕ}
    (ha : wm s = a) (ha32 : 32 ≤ a) (hm : wm a = v) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eLoad (eV s))) wm 80 dst v :=
  have _ := rp_512 E.hw
  rp_a_raw (by simp [HExpr.depth]) ⟨hs.1, by omega⟩ ⟨trivial, a, rp_ev_var ha, ha32⟩
    (fun _ => (evalHExpr_load (rp_ev_var ha)).trans (congrArg some hm))
private lemma rp_a_load_add {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {dst s a v : ℕ} (c : ℕ)
    (ha : wm s = a) (ha32 : 32 ≤ a) (hlt : a + c < 2 ^ w) (hm : wm (a + c) = v)
    (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdA E (hAssign dst (eLoad (eAdd (eV s) (eC c)))) wm 140 dst v := by
  have _ := rp_512 E.hw
  have hea := evalHExpr_add (R := E.R) (A := E.A) (Dc := E.Dc) (rp_ev_var ha)
    (evalHExpr_const (by omega)) hlt
  exact rp_a_raw (by simp [HExpr.depth]) ⟨⟨hs.1, by omega⟩, trivial⟩
    ⟨⟨trivial, trivial⟩, a + c, hea, by omega⟩
    (fun _ => (evalHExpr_load hea).trans (congrArg some hm))
private lemma rp_s_v_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {p s a v : ℕ}
    (ha : wm p = a) (hv : wm s = v)
    (hp : 32 ≤ p ∧ p < 294 := by decide) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdS E (hStore (eV p) (eV s)) wm 80 a v :=
  have _ := rp_512 E.hw
  rp_s_raw (by simp [HExpr.depth]) (by simp [HExpr.depth]) ⟨hp.1, by omega⟩ ⟨hs.1, by omega⟩
    trivial trivial (rp_ev_var ha) (rp_ev_var hv)
private lemma rp_s_add_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {p s a v : ℕ} (c : ℕ)
    (ha : wm p = a) (hlt : a + c < 2 ^ w) (hv : wm s = v)
    (hp : 32 ≤ p ∧ p < 294 := by decide) (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdS E (hStore (eAdd (eV p) (eC c)) (eV s)) wm 140 (a + c) v :=
  have _ := rp_512 E.hw
  rp_s_raw (by simp [HExpr.depth]) (by simp [HExpr.depth]) ⟨⟨hp.1, by omega⟩, trivial⟩
    ⟨hs.1, by omega⟩ ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_var ha) (evalHExpr_const (by omega)) hlt) (rp_ev_var hv)
private lemma rp_s_addv_v {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {p i s a b v : ℕ}
    (ha : wm p = a) (hb : wm i = b) (hlt : a + b < 2 ^ w) (hv : wm s = v)
    (hp : 32 ≤ p ∧ p < 294 := by decide) (hi : 32 ≤ i ∧ i < 294 := by decide)
    (hs : 32 ≤ s ∧ s < 294 := by decide) :
    RpUpdS E (hStore (eAdd (eV p) (eV i)) (eV s)) wm 150 (a + b) v :=
  have _ := rp_512 E.hw
  rp_s_raw (by simp [HExpr.depth]) (by simp [HExpr.depth]) ⟨⟨hp.1, by omega⟩, ⟨hi.1, by omega⟩⟩
    ⟨hs.1, by omega⟩ ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_var ha) (rp_ev_var hb) hlt) (rp_ev_var hv)
private lemma rp_s_addv_c {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {p i a b : ℕ} (c : ℕ)
    (ha : wm p = a) (hb : wm i = b) (hlt : a + b < 2 ^ w) (hc : c < 2 ^ w)
    (hp : 32 ≤ p ∧ p < 294 := by decide) (hi : 32 ≤ i ∧ i < 294 := by decide) :
    RpUpdS E (hStore (eAdd (eV p) (eV i)) (eC c)) wm 150 (a + b) c :=
  have _ := rp_512 E.hw
  rp_s_raw (by simp [HExpr.depth]) (by simp [HExpr.depth]) ⟨⟨hp.1, by omega⟩, ⟨hi.1, by omega⟩⟩
    trivial ⟨trivial, trivial⟩ trivial
    (evalHExpr_add (rp_ev_var ha) (rp_ev_var hb) hlt) (evalHExpr_const hc)

private lemma rp_for0 {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {hiReg hi : ℕ}
    (sBody : MemStmt) (hnso : sBody.NoStoreOut = true) (stepCost : ℕ) (hhi : wm hiReg = hi)
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hP_fr : ∀ k w1 w2, (∀ a, 32 ≤ a → a ≠ dvI → a ≠ dvIBnd → w1 a = w2 a) → P k w1 → P k w2)
    (hP0 : P 0 wm)
    (hStep : ∀ k w0 om0, k < hi → P k w0 → w0 dvI = k →
      RpSpec { E with om := om0 } sBody w0 stepCost fun w1 =>
        w1 dvI = k ∧ w1 dvIBnd = w0 dvIBnd ∧ P (k + 1) w1)
    (hhiR : 32 ≤ hiReg ∧ hiReg < 294 := by decide) (hhiNe : hiReg ≠ dvI := by decide) :
    RpSpec E (hForRange dvI dvIBnd (eC 0) (eV hiReg) sBody) wm
      (160 + hi * (stepCost + 174)) (P hi) := fun hwm rem hrem => by
  have hw := E.hw; have _ := rp_512 hw; have hhi_w : hi < 2 ^ w := hhi ▸ hwm hiReg
  let Inv : ℕ → (ℕ → ℕ) → Prop := fun q w' =>
    q ≤ hi ∧ w' dvIBnd = hi ∧ w' dvI = hi - q ∧ P (hi - q) w'
  obtain ⟨wm', om', rem', hev, hrem', hI0⟩ :=
    evalMemStmt_hForRange_run (R := E.R) (A := E.A) (u := E.u) (Dc := E.Dc)
      (by omega) dvI dvIBnd ⟨by decide, by dsimp [dvI]; omega⟩
      ⟨by decide, by dsimp [dvIBnd]; omega⟩ (by decide) (eC 0) (eV hiReg) sBody stepCost
      (by simp [HExpr.depth]) (by simp [HExpr.depth]) trivial ⟨hhiR.1, by omega⟩
      wm E.om rem 0 hi hwm trivial (evalHExpr_const (by omega))
      (fun w1 hf1 => ⟨trivial, rp_ev_var ((hf1 hiReg hhiR.1 hhiNe).trans hhi)⟩)
      (Nat.zero_le hi) hhi_w Inv
      (fun _ w1 w2 hf ⟨hq, hb, hi', hP⟩ =>
        ⟨hq, (hf dvIBnd (by decide)).symm.trans hb, (hf dvI (by decide)).symm.trans hi',
          hP_fr _ w1 w2 (fun a ha _ _ => hf a ha) hP⟩)
      (fun w2 hf2 => by
        rw [Nat.sub_zero]; refine ⟨le_rfl, ?_, ?_, ?_⟩
        · rw [hf2 dvIBnd (by decide), Function.update_self]
        · rw [hf2 dvI (by decide), Function.update_of_ne (by decide), Function.update_self,
            Nat.sub_self]
        · rw [Nat.sub_self]; refine hP_fr 0 wm w2 (fun a ha h1 h2 => ?_) hP0
          rw [hf2 a ha, Function.update_of_ne h2, Function.update_of_ne h1])
      (fun _ _ ⟨hq, hb, hi', _⟩ => ⟨hb, hi', fun _ => by omega⟩)
      (fun q w0 om0 rem0 hqpos ⟨hq, hb, hi', hP⟩ hw0 hr0 => by
        obtain ⟨w1, rem1, he1, hr1, _, hwi, hwb, hP1⟩ :=
          hStep (hi - q) w0 om0 (by omega) hP hi' hw0 rem0 hr0
        refine ⟨w1, om0, rem1, he1, hr1, hwi.trans hi'.symm, hwb, by omega, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by decide), hwb, hb]
        · rw [Function.update_self, hi']; omega
        · rw [show hi - (q - 1) = hi - q + 1 by omega]
          exact hP_fr _ w1 _ (fun a _ h1 _ => (Function.update_of_ne h1 _ _).symm) hP1)
      (by dsimp only [hExprCost]; rw [Nat.sub_zero]; omega)
  have hom : om' = E.om := evalMemStmt_hForRange_om_eq (by omega) hnso hev; subst hom
  have hwm' := (evalMemStmt_props w E.R E.A E.u E.Dc (by omega) rem _ wm E.om wm' E.om rem'
    hev hwm).2
  exact ⟨wm', rem', hev, by dsimp only [hExprCost] at hrem'; rw [Nat.sub_zero] at hrem'; omega,
    hwm', by simpa [Inv] using hI0.2.2.2⟩

/-! ### Shared `MemStmt` sub-blocks for `canonRaise` -/

/-- Compute `dvAux0 := 2^(n-m)`, `dvAux1 := 2^(n-m)-1`, `dvTmp1 := 2^n`,
`dvAux2 := 2^n-1`, and `dvAux3 := 2^L-1` (reading `dvCurL = L`). -/
def hRaiseSetupMasks (m n : ℕ) : MemStmt :=
  mSeqList [hAssign dvAux0 (eShl (eC 1) (eC (n - m))), hAssign dvAux1 (eSub (eV dvAux0) (eC 1)),
    hAssign dvTmp1 (eShl (eC 1) (eC n)), hAssign dvAux2 (eSub (eV dvTmp1) (eC 1)),
    hAssign dvTmp2 (eShl (eC 1) (eV dvCurL)), hAssign dvAux3 (eSub (eV dvTmp2) (eC 1))]

/-- Decode `e = dvI` into `dvTmp1 := e / 2^n`, `dvTmp2 := e % 2^n`,
`dvTmp3 := (posIdx / 2^L) * 2^n + (e % 2^n)`, and `dvTmp7 := posIdx % 2^L`. -/
def hRaiseDecodeArc (n : ℕ) : MemStmt :=
  mSeqList [hAssign dvTmp1 (eShr (eV dvI) (eC n)), hAssign dvTmp2 (eAnd (eV dvI) (eV dvAux2)),
    hAssign dvTmp3 (eShr (eV dvTmp1) (eV dvCurL)), hAssign dvTmp7 (eAnd (eV dvTmp1) (eV dvAux3)),
    hAssign dvTmp3 (eShl (eV dvTmp3) (eC n)), hAssign dvTmp3 (eAdd (eV dvTmp3) (eV dvTmp2))]

/-- Given `dvTmp8 = gEntry` and `dvTmp7 = ig`, set
`dvTmp7 := wm[gEntry] * 2^L + (ig ^^^ wm[gEntry + 2])`. -/
def hRaiseDstPos : MemStmt :=
  mSeqList [hAssign dvTmp4 (eLoad (eV dvTmp8)),
    hAssign dvTmp5 (eLoad (eAdd (eV dvTmp8) (eC 2))),
    hAssign dvTmp4 (eShl (eV dvTmp4) (eV dvCurL)),
    hAssign dvTmp5 (eXor (eV dvTmp7) (eV dvTmp5)),
    hAssign dvTmp7 (eAdd (eV dvTmp4) (eV dvTmp5))]

/-- Given `dvI = e`, `dvAux1 = 2^(n-m) - 1`, and `dvCurWidths = widthsP`, set
`dvTmp6 := nearlyEqualSplit wm[widthsP + e / 2^(n-m)] (2^(n-m)) (e % 2^(n-m))`. -/
def hRaiseSplitWidth (m n : ℕ) : MemStmt :=
  mSeqList [hAssign dvTmp4 (eShr (eV dvI) (eC (n - m))),
    hAssign dvTmp4 (eAdd (eV dvCurWidths) (eV dvTmp4)), hAssign dvTmp4 (eLoad (eV dvTmp4)),
    hAssign dvTmp5 (eAnd (eV dvI) (eV dvAux1)), hAssign dvTmp6 (eAnd (eV dvTmp4) (eV dvAux1)),
    hAssign dvTmp5 (eUlt (eV dvTmp5) (eV dvTmp6)),
    hAssign dvTmp4 (eShr (eV dvTmp4) (eC (n - m))),
    hAssign dvTmp6 (eAdd (eV dvTmp4) (eV dvTmp5))]

/-- Store `s0, s1, s2` at `dvTmp8 + off + {0, 1, 2}`. -/
def hRaiseStore3 (off s0 s1 s2 : ℕ) : MemStmt :=
  mSeqList [hStore (eAdd (eV dvTmp8) (eC off)) (eV s0),
    hStore (eAdd (eV dvTmp8) (eC (off + 1))) (eV s1),
    hStore (eAdd (eV dvTmp8) (eC (off + 2))) (eV s2)]

private lemma hRaiseStore3_ok {off s0 s1 s2 K : ℕ} (hoff : off + 2 ≤ K := by omega)
    (h0 : 32 ≤ s0 ∧ s0 < 294 := by decide) (h1 : 32 ≤ s1 ∧ s1 < 294 := by decide)
    (h2 : 32 ≤ s2 ∧ s2 < 294 := by decide) : RpOK (hRaiseStore3 off s0 s1 s2) K :=
  rpOK_all ⟨rpOK_s (hvv := by simp [rpVarsInB, h0]), rpOK_s (hvv := by simp [rpVarsInB, h1]),
    rpOK_s (hvv := by simp [rpVarsInB, h2])⟩
private lemma hRaiseSetupMasks_ok (m n : ℕ) : RpOK (hRaiseSetupMasks m n) (max 7 n) :=
  rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a⟩
private lemma hRaiseDecodeArc_ok (n : ℕ) : RpOK (hRaiseDecodeArc n) (max 7 n) :=
  rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a⟩
private lemma hRaiseDstPos_ok {K : ℕ} (hK : 2 ≤ K := by omega) : RpOK hRaiseDstPos K :=
  rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a⟩
private lemma hRaiseSplitWidth_ok (m n : ℕ) : RpOK (hRaiseSplitWidth m n) (max 7 n) :=
  rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a⟩

private def rpMaskClobs : List ℕ := [dvAux0, dvAux1, dvAux2, dvAux3, dvTmp1, dvTmp2]
private def rpDecClobs : List ℕ := [dvTmp1, dvTmp2, dvTmp3, dvTmp7]
private def rpDstClobs : List ℕ := [dvTmp4, dvTmp5, dvTmp7]
private def rpSplitClobs : List ℕ := [dvTmp4, dvTmp5, dvTmp6]
private def rpTmpClobs : List ℕ :=
  [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8]
private def rpLoopClobs : List ℕ := dvI :: dvIBnd :: rpTmpClobs

private lemma eval_hRaiseStore3 {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (off : ℕ) {s0 s1 s2 a v0 v1 v2 : ℕ} (ha300 : 300 ≤ a) (haw : a + (off + 2) < 2 ^ w)
    (hT8 : wm dvTmp8 = a) (hv0 : wm s0 = v0) (hv1 : wm s1 = v1) (hv2 : wm s2 = v2)
    (h0 : 32 ≤ s0 ∧ s0 < 294 := by decide) (h1 : 32 ≤ s1 ∧ s1 < 294 := by decide)
    (h2 : 32 ≤ s2 ∧ s2 < 294 := by decide) :
    RpSpec E (hRaiseStore3 off s0 s1 s2) wm 420 fun w' =>
      w' (a + off) = v0 ∧ w' (a + (off + 1)) = v1 ∧ w' (a + (off + 2)) = v2 ∧
      ∀ x, 32 ≤ x → (x < a + off ∨ a + off + 3 ≤ x) → w' x = wm x := by
  refine rp_cost (show 140 + (140 + 140) ≤ 420 by decide) ?_
  refine rp_bind (rp_s_add_v off hT8 (by omega) hv0 (hs := h0)) fun w1 ⟨u1, f1⟩ => ?_
  have k1 := RpSc.of_st (rp_ge_add ha300) f1
  refine rp_bind (rp_s_add_v (off + 1) (k1.get hT8) (by omega)
    (k1.get hv1 h1.1 (by omega)) (hs := h1)) fun w2 ⟨u2, f2⟩ => ?_
  have k2 := k1.trans (RpSc.of_st (rp_ge_add ha300) f2)
  refine rp_post (rp_s_add_v (off + 2) (k2.get hT8) haw
    (k2.get hv2 h2.1 (by omega)) (hs := h2)) fun w3 ⟨u3, f3⟩ => ?_
  refine ⟨(f3 _ (by omega) (by omega)).trans ((f2 _ (by omega) (by omega)).trans u1),
    (f3 _ (by omega) (by omega)).trans u2, u3, fun x hx hr =>
      (f3 x hx (by omega)).trans ((f2 x hx (by omega)).trans (f1 x hx (by omega)))⟩

private lemma eval_hRaiseSetupMasks {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} (m n L : ℕ)
    (hn : n < w) (hL : L < w) (hCurL : wm dvCurL = L) :
    RpSpec E (hRaiseSetupMasks m n) wm 720 fun w' =>
      w' dvAux0 = 2 ^ (n - m) ∧ w' dvAux1 = 2 ^ (n - m) - 1 ∧
      w' dvTmp1 = 2 ^ n ∧ w' dvAux2 = 2 ^ n - 1 ∧ w' dvAux3 = 2 ^ L - 1 ∧
      RpFr wm w' rpMaskClobs := by
  refine rp_cost (show 120 + (120 + (120 + (120 + (120 + 120)))) ≤ 720 by decide) ?_
  refine rp_bind (rp_a_shl_1c (n - m) (lt_of_le_of_lt (Nat.sub_le n m) hn)) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_sub_c 1 v1 Nat.one_le_two_pow) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_bind (rp_a_shl_1c n hn) fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_sub_c 1 v3 Nat.one_le_two_pow) fun w4 ⟨v4, f4⟩ => ?_
  have g4 := ((f1.trans f2).trans f3).trans f4
  refine rp_bind (rp_a_shl_1v (g4.get hCurL) hL) fun w5 ⟨v5, f5⟩ => ?_
  refine rp_post (rp_a_sub_c 1 v5 Nat.one_le_two_pow) fun w6 ⟨v6, f6⟩ => ?_
  have g56 := f5.trans f6
  exact ⟨(((f2.trans f3).trans f4).trans g56).get v1, ((f3.trans f4).trans g56).get v2,
    (f4.trans g56).get v3, g56.get v4, v6, (g4.trans g56).sub⟩

private lemma eval_hRaiseDecodeArc {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} (n L e : ℕ)
    (hn : n < w) (hL : L < w) (hI : wm dvI = e) (hMN : wm dvAux2 = 2 ^ n - 1)
    (hML : wm dvAux3 = 2 ^ L - 1) (hCurL : wm dvCurL = L)
    (hbase : e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n < 2 ^ w) :
    RpSpec E (hRaiseDecodeArc n) wm 720 fun w' =>
      w' dvTmp1 = e / 2 ^ n ∧ w' dvTmp2 = e % 2 ^ n ∧
      w' dvTmp3 = e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n ∧
      w' dvTmp7 = e / 2 ^ n % 2 ^ L ∧ RpFr wm w' rpDecClobs := by
  refine rp_cost (show 120 + (120 + (120 + (120 + (120 + 120)))) ≤ 720 by decide) ?_
  refine rp_bind (rp_a_shr_vc n hI hn) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_and_mask (f1.get hI) (f1.get hMN)) fun w2 ⟨v2, f2⟩ => ?_
  have g2 := f1.trans f2
  refine rp_bind (rp_a_shr_vv (f2.get v1) (g2.get hCurL) hL) fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_and_mask ((f2.trans f3).get v1) ((g2.trans f3).get hML))
    fun w4 ⟨v4, f4⟩ => ?_
  refine rp_bind (rp_a_shl_vc n (f4.get v3) hn
    (lt_of_le_of_lt (Nat.le_add_right _ _) hbase)) fun w5 ⟨v5, f5⟩ => ?_
  have g35 := (f3.trans f4).trans f5
  refine rp_post (rp_a_add_v v5 (g35.get v2) hbase) fun w6 ⟨v6, f6⟩ => ?_
  exact ⟨((f2.trans g35).trans f6).get v1, (g35.trans f6).get v2, v6,
    (f5.trans f6).get v4, ((g2.trans g35).trans f6).sub⟩

private lemma eval_hRaiseDstPos {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} (L gE ig dstY disp : ℕ)
    (hL : L < w) (hgE300 : 300 ≤ gE) (hgEw : gE + 2 < 2 ^ w)
    (hT8 : wm dvTmp8 = gE) (hT7 : wm dvTmp7 = ig) (hCurL : wm dvCurL = L)
    (hm0 : wm gE = dstY) (hm2 : wm (gE + 2) = disp)
    (hdst_w : dstY * 2 ^ L + (ig ^^^ disp) < 2 ^ w) :
    RpSpec E hRaiseDstPos wm 580 fun w' =>
      w' dvTmp7 = dstY * 2 ^ L + (ig ^^^ disp) ∧ RpFr wm w' rpDstClobs := by
  refine rp_cost (show 80 + (140 + (120 + (120 + 120))) ≤ 580 by decide) ?_
  refine rp_bind (rp_a_load_v hT8 (rp_32 hgE300) hm0) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_load_add 2 (f1.get hT8) (rp_32 hgE300) hgEw
    ((f1.mem (rp_ge_add hgE300)).trans hm2)) fun w2 ⟨v2, f2⟩ => ?_
  have g2 := f1.trans f2
  refine rp_bind (rp_a_shl_vv (f2.get v1) (g2.get hCurL) hL
    (lt_of_le_of_lt (Nat.le_add_right _ _) hdst_w)) fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_xor_v ((g2.trans f3).get hT7) (f3.get v2)) fun w4 ⟨v4, f4⟩ => ?_
  refine rp_post (rp_a_add_v (f4.get v3) v4 hdst_w) fun w5 ⟨v5, f5⟩ =>
    ⟨v5, (((g2.trans f3).trans f4).trans f5).sub⟩

private lemma eval_hRaiseSplitWidth {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n e widthsP oldW : ℕ) (hnm : n - m < w) (hW300 : 300 ≤ widthsP)
    (hWw : widthsP + e / 2 ^ (n - m) < 2 ^ w) (hI : wm dvI = e)
    (hMR : wm dvAux1 = 2 ^ (n - m) - 1) (hCW : wm dvCurWidths = widthsP)
    (hmW : wm (widthsP + e / 2 ^ (n - m)) = oldW) :
    RpSpec E (hRaiseSplitWidth m n) wm 920 fun w' =>
      w' dvTmp6 = oldW / 2 ^ (n - m) +
        (if e % 2 ^ (n - m) < oldW % 2 ^ (n - m) then 1 else 0) ∧
      RpFr wm w' rpSplitClobs := rp_with_hwm fun hwm => by
  let r := 2 ^ (n - m)
  have hsp_w : oldW / r + (if e % r < oldW % r then 1 else 0) < 2 ^ w :=
    lt_of_le_of_lt (rp_split_le oldW r (e % r) (Nat.two_pow_pos _)) (hmW ▸ hwm _)
  have ha300 : 300 ≤ widthsP + e / r := rp_ge_add hW300
  refine rp_cost (show 120 + (120 + (80 + (120 + (120 + (120 + (120 + 120)))))) ≤ 920 by decide) ?_
  refine rp_bind (rp_a_shr_vc (n - m) hI hnm) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_add_v (f1.get hCW) v1 hWw) fun w2 ⟨v2, f2⟩ => ?_
  have g2 := f1.trans f2
  refine rp_bind (rp_a_load_v v2 (rp_32 ha300) ((g2.mem ha300).trans hmW)) fun w3 ⟨v3, f3⟩ => ?_
  have g3 := g2.trans f3
  refine rp_bind (rp_a_and_mask (g3.get hI) (g3.get hMR)) fun w4 ⟨v4, f4⟩ => ?_
  refine rp_bind (rp_a_and_mask (f4.get v3) ((g3.trans f4).get hMR)) fun w5 ⟨v5, f5⟩ => ?_
  refine rp_bind (rp_a_ult_v (f5.get v4) v5) fun w6 ⟨v6, f6⟩ => ?_
  have g46 := (f4.trans f5).trans f6
  refine rp_bind (rp_a_shr_vc (n - m) (g46.get v3) hnm) fun w7 ⟨v7, f7⟩ => ?_
  refine rp_post (rp_a_add_v v7 (f7.get v6) hsp_w) fun w8 ⟨v8, f8⟩ =>
    ⟨v8, (((g3.trans g46).trans f7).trans f8).sub⟩

/-! ### Part 1: `hBuildRaiseRefineParams` -/

/-- Heap words allocated by `hBuildRaiseRefineParams m n`:
`2 * numA` (`fineHdrPtr`) + `numA'` (fine-list body) + `3 * numA'` (`arcInPtr`). -/
def raiseRefineParamsHeapSz (numV m n : ℕ) : ℕ :=
  2 * (numV * 2 ^ m) + numV * 2 ^ n + 3 * (numV * 2 ^ n)

/-- Step-cost upper bound for `hBuildRaiseRefineParams m n` (linear in `numV * 2 ^ n * w`). -/
def raiseRefineParamsCost (numV n w : ℕ) : ℕ :=
  (numV * 2 ^ n + 1) * (200 * w + 4500)

/-- Scalar slots (in `[32, 294)`) potentially modified by `hBuildRaiseRefineParams`. -/
def raiseRefineParamsClobs : List ℕ :=
  [dvHeap, dvI, dvIBnd, dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
    dvTmpD, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvP0, dvP2, dvWorkA, dvWorkC]

/-- Setup block of `hBuildRaiseRefineParams`. -/
def hRaiseRefSetup (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseSetupMasks m n, hAssign dvP2 (eV dvCurNumPos),
    hAssign dvTmpD (eShl (eV dvP2) (eC n)), hAssign dvP0 (eShr (eV dvTmpD) (eC (n - m))),
    hAssign dvWorkA (eV dvHeap), hAssign dvAux4 (eAdd (eV dvWorkA) (eMul (eV dvP0) (eC 2))),
    hAssign dvWorkC (eAdd (eV dvAux4) (eV dvTmpD)),
    hAssign dvHeap (eAdd (eV dvWorkC) (eMul (eV dvTmpD) (eC 3)))]

/-- Header-loop body of `hBuildRaiseRefineParams` (`c = dvI`). -/
def hRaiseRefHdrBody (m n : ℕ) : MemStmt :=
  mSeqList [hAssign dvTmp1 (eAdd (eV dvWorkA) (eMul (eV dvI) (eC 2))),
    hAssign dvTmp2 (eShl (eV dvI) (eC (n - m))), hAssign dvTmp2 (eAdd (eV dvAux4) (eV dvTmp2)),
    hStore (eV dvTmp1) (eV dvTmp2), hStore (eAdd (eV dvTmp1) (eC 1)) (eV dvAux0)]

/-- Store tail of the arc-loop body of `hBuildRaiseRefineParams`. -/
def hRaiseRefArcStore : MemStmt :=
  mSeqList [hStore (eAdd (eV dvAux4) (eV dvI)) (eV dvI),
    hAssign dvTmp8 (eAdd (eV dvWorkC) (eMul (eV dvI) (eC 3))),
    hRaiseStore3 0 dvTmp1 dvTmp7 dvTmp6]

/-- Arc-loop body of `hBuildRaiseRefineParams` (`e = dvI`). -/
def hRaiseRefArcBody (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseDecodeArc n, hAssign dvTmp3 (eShr (eV dvTmp3) (eC (n - m))),
    hAssign dvTmp8 (eAdd (eV dvCurGraph) (eMul (eV dvTmp3) (eC 6))),
    hRaiseDstPos, hRaiseSplitWidth m n, hRaiseRefArcStore]

/-- Build `hBuildRefine` parameter arrays (`fineHdrPtr`, fine-list body, `arcInPtr`) for
`canonRaiseStep m n L hmn`, setting `dvP2 := numV`, `dvTmpD := numA'`, `dvWorkA := fineHdrPtr`,
`dvWorkC := arcInPtr`, and advancing `dvHeap`. -/
def hBuildRaiseRefineParams (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseRefSetup m n,
    hForRange dvI dvIBnd (eC 0) (eV dvP0) (hRaiseRefHdrBody m n),
    hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (hRaiseRefArcBody m n)]

private lemma hRaiseRefHdrBody_ok (m n : ℕ) : RpOK (hRaiseRefHdrBody m n) (max 7 n) :=
  rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_s, rpOK_s⟩
private lemma hRaiseRefArcBody_ok (m n : ℕ) : RpOK (hRaiseRefArcBody m n) (max 7 n) :=
  rpOK_all ⟨hRaiseDecodeArc_ok n, rpOK_a, rpOK_a, hRaiseDstPos_ok, hRaiseSplitWidth_ok m n,
    rpOK_all ⟨rpOK_s, rpOK_a, hRaiseStore3_ok⟩⟩
private lemma hBuildRaiseRefineParams_ok (m n : ℕ) :
    RpOK (hBuildRaiseRefineParams m n) (max 7 n) :=
  rpOK_all ⟨rpOK_all ⟨hRaiseSetupMasks_ok m n, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a,
    rpOK_a⟩, rpOK_for (hRaiseRefHdrBody_ok m n), rpOK_for (hRaiseRefArcBody_ok m n)⟩

lemma hBuildRaiseRefineParams_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m n : ℕ) : (hBuildRaiseRefineParams m n).AllSlotsLt (2 ^ w) :=
  (hBuildRaiseRefineParams_ok m n).1 w h32 h294

lemma hBuildRaiseRefineParams_maxConst {Bnd : ℕ} (m n : ℕ) (h8 : 8 ≤ Bnd) (hn : n < Bnd) :
    (hBuildRaiseRefineParams m n).maxConst < Bnd :=
  (hBuildRaiseRefineParams_ok m n).2.1 Bnd (max_lt (by omega) hn)

lemma hBuildRaiseRefineParams_noStoreOut (m n : ℕ) :
    (hBuildRaiseRefineParams m n).NoStoreOut = true := (hBuildRaiseRefineParams_ok m n).2.2

private lemma rp_ref_setup_c (w : ℕ) :
    720 + (50 + (120 + (120 + (50 + ((66 * w + 210) + (120 + (66 * w + 210))))))) ≤
      132 * w + 1600 := by omega
private lemma rp_ref_hdr_c (w : ℕ) :
    (66 * w + 210) + (120 + (120 + (80 + 140))) ≤ 66 * w + 670 := by omega
private lemma rp_ref_store_c (w : ℕ) : 150 + ((66 * w + 210) + 420) ≤ 66 * w + 780 := by omega
private lemma rp_ref_arc_c (w : ℕ) :
    720 + (120 + ((66 * w + 210) + (580 + (920 + (66 * w + 780))))) ≤ 132 * w + 3330 := by omega

private lemma rp_ref_layout {hp0 nA nA' M : ℕ} (h : hp0 + (2 * nA + nA' + 3 * nA') < M) :
    nA' < M ∧ hp0 + 2 * nA < M ∧ hp0 + 2 * nA + nA' < M ∧
    hp0 + 2 * nA + nA' + 3 * nA' < M ∧
    hp0 + 2 * nA + nA' + 3 * nA' = hp0 + (2 * nA + nA' + 3 * nA') := by omega

private lemma eval_hRaiseRefSetup {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n L numV hp0 : ℕ) (hmn : m ≤ n) (hn : n < w) (hL : L < w)
    (hCurL : wm dvCurL = L) (hNP : wm dvCurNumPos = numV) (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + raiseRefineParamsHeapSz numV m n < 2 ^ w) :
    RpSpec E (hRaiseRefSetup m n) wm (132 * w + 1600) fun w' =>
      w' dvAux0 = 2 ^ (n - m) ∧ w' dvAux1 = 2 ^ (n - m) - 1 ∧
      w' dvAux2 = 2 ^ n - 1 ∧ w' dvAux3 = 2 ^ L - 1 ∧
      w' dvP2 = numV ∧ w' dvTmpD = numV * 2 ^ n ∧ w' dvP0 = numV * 2 ^ m ∧
      w' dvWorkA = hp0 ∧ w' dvAux4 = hp0 + 2 * (numV * 2 ^ m) ∧
      w' dvWorkC = hp0 + 2 * (numV * 2 ^ m) + numV * 2 ^ n ∧
      w' dvHeap = hp0 + raiseRefineParamsHeapSz numV m n ∧
      RpFr wm w' raiseRefineParamsClobs := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := rp_ref_layout hEnd
  have hdivA : numV * 2 ^ n / 2 ^ (n - m) = numV * 2 ^ m := by
    rw [← rp_pow_split hmn, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  refine rp_cost (rp_ref_setup_c w) ?_
  refine rp_bind (eval_hRaiseSetupMasks m n L hn hL hCurL) fun w1 ⟨a0, a1, _, a2, a3, f1⟩ => ?_
  refine rp_bind (rp_a_var (f1.get hNP)) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_bind (rp_a_shl_vc n v2 hn hl1) fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_shr_vc (n - m) v3 (lt_of_le_of_lt (Nat.sub_le n m) hn)) fun w4 ⟨v4, f4⟩ => ?_
  have v4' := v4.trans hdivA
  refine rp_bind (rp_a_var ((((f1.trans f2).trans f3).trans f4).get hHp)) fun w5 ⟨v5, f5⟩ => ?_
  refine rp_bind (rp_a_add_mul 2 v5 (f5.get v4') hl2) fun w6 ⟨v6, f6⟩ => ?_
  have g46 := (f4.trans f5).trans f6
  refine rp_bind (rp_a_add_v v6 (g46.get v3) hl3) fun w7 ⟨v7, f7⟩ => ?_
  refine rp_post (rp_a_add_mul 3 v7 ((g46.trans f7).get v3) hl4) fun w8 ⟨v8, f8⟩ => ?_
  have g78 := f7.trans f8; have g68 := f6.trans g78; have g58 := f5.trans g68
  have g48 := f4.trans g58; have g38 := f3.trans g48; have g28 := f2.trans g38
  exact ⟨g28.get a0, g28.get a1, g28.get a2, g28.get a3, g38.get v2, g48.get v3, g58.get v4',
    g68.get v5, g78.get v6, f8.get v7, v8.trans hl5, (f1.trans g28).sub⟩

private lemma eval_hRaiseRefHdrBody {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n c hdrP bodyP : ℕ) (hnm : n - m < w) (hh300 : 300 ≤ hdrP) (hhw : hdrP + 2 * c + 1 < 2 ^ w)
    (hbw : bodyP + c * 2 ^ (n - m) < 2 ^ w) (hI : wm dvI = c) (hWA : wm dvWorkA = hdrP)
    (hA4 : wm dvAux4 = bodyP) (hA0 : wm dvAux0 = 2 ^ (n - m)) :
    RpSpec E (hRaiseRefHdrBody m n) wm (66 * w + 670) fun w' =>
      w' (hdrP + 2 * c) = bodyP + c * 2 ^ (n - m) ∧ w' (hdrP + 2 * c + 1) = 2 ^ (n - m) ∧
      ∀ x, 32 ≤ x → x ∉ ([dvTmp1, dvTmp2] : List ℕ) →
        x ≠ hdrP + 2 * c → x ≠ hdrP + 2 * c + 1 → w' x = wm x := by
  have hc300 : 300 ≤ hdrP + 2 * c := rp_ge_add hh300
  refine rp_cost (rp_ref_hdr_c w) ?_
  refine rp_bind (rp_a_add_mul 2 hWA hI (lt_of_le_of_lt (Nat.le_add_right _ 1) hhw))
    fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_shl_vc (n - m) (f1.get hI) hnm
    (lt_of_le_of_lt (Nat.le_add_left _ _) hbw)) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_bind (rp_a_add_v ((f1.trans f2).get hA4) v2 hbw) fun w3 ⟨v3, f3⟩ => ?_
  have g23 := f2.trans f3; have g13 := f1.trans g23
  refine rp_bind (rp_s_v_v (g23.get v1) v3) fun w4 ⟨v4, f4⟩ => ?_
  have k4 := RpSc.of_st hc300 f4
  refine rp_post (rp_s_add_v 1 (k4.get (g23.get v1)) hhw (k4.get (g13.get hA0)))
    fun w5 ⟨v5, f5⟩ => ⟨(f5 _ (rp_32 hc300) (by omega)).trans v4, v5, fun x hx hn h0 h1 =>
      (f5 x hx h1).trans ((f4 x hx h0).trans (g13.sub rfl x hx hn))⟩

private lemma eval_hRaiseRefArcStore {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (e bodyP arcInP srcV dstV widV : ℕ) (hb300 : 300 ≤ bodyP) (hba : bodyP + e < arcInP)
    (haw : arcInP + 3 * e + 2 < 2 ^ w) (hI : wm dvI = e) (hA4 : wm dvAux4 = bodyP)
    (hWC : wm dvWorkC = arcInP) (hT1 : wm dvTmp1 = srcV) (hT7 : wm dvTmp7 = dstV)
    (hT6 : wm dvTmp6 = widV) :
    RpSpec E hRaiseRefArcStore wm (66 * w + 780) fun w' =>
      w' (bodyP + e) = e ∧ w' (arcInP + 3 * e) = srcV ∧
      w' (arcInP + 3 * e + 1) = dstV ∧ w' (arcInP + 3 * e + 2) = widV ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp8 → x ≠ bodyP + e →
        (x < arcInP + 3 * e ∨ arcInP + 3 * e + 3 ≤ x) → w' x = wm x := by
  have hbe300 : 300 ≤ bodyP + e := rp_ge_add hb300
  have ha300 : 300 ≤ arcInP + 3 * e := rp_ge_add (le_of_lt (lt_of_le_of_lt hbe300 hba))
  have ha_w : arcInP + 3 * e < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) haw
  have hbe_w : bodyP + e < 2 ^ w := lt_trans (lt_of_lt_of_le hba (Nat.le_add_right _ _)) ha_w
  refine rp_cost (rp_ref_store_c w) ?_
  refine rp_bind (rp_s_addv_v hA4 hI hbe_w hI) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := RpSc.of_st hbe300 f1
  refine rp_bind (rp_a_add_mul 3 (k1.get hWC) (k1.get hI) ha_w) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := k1.trans f2.sc
  refine rp_post (eval_hRaiseStore3 0 ha300 (by simpa using haw) v2
    (k2.get hT1) (k2.get hT7) (k2.get hT6)) fun w3 ⟨u0, u1, u2, f3⟩ => ?_
  refine ⟨(f3 _ (rp_32 hbe300) (Or.inl (by omega))).trans ((f2.mem hbe300).trans v1),
    u0, u1, u2, fun x hx h8 hb ha =>
      (f3 x hx (by simpa using ha)).trans ((f2 x hx (by simp [h8])).trans (f1 x hx hb))⟩

private lemma rp_ref_arc_bounds {hpLo hp0 graphP widthsP bodyP arcInP e bI nB cI nA dP nV M : ℕ}
    (h300 : 300 ≤ hpLo) (hgp : hpLo ≤ graphP) (hgw : graphP + 6 * nB ≤ widthsP)
    (hwh : widthsP + nA ≤ hp0) (hb : hp0 ≤ bodyP) (hba : bodyP + e < arcInP)
    (haw : arcInP + 3 * e + 2 < M) (hbI : bI < nB) (hcI : cI < nA)
    (hnV : nV ≤ nA) (hdP : dP < nV) :
    e < M ∧ 300 ≤ graphP + 6 * bI ∧ graphP + 6 * bI + 2 < M ∧ 300 ≤ widthsP ∧
    widthsP + cI < M ∧ dP < M ∧ 300 ≤ bodyP := by omega

private lemma eval_hRaiseRefArcBody {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) (hd'_pos : 0 < (canonRaiseCfg cf m n L hmn hd hL).G.d)
    (hpLo hp0 bodyP arcInP : ℕ)
    (e : Fin ((canonRaiseCfg cf m n L hmn hd hL).nX *
      2 ^ (canonRaiseCfg cf m n L hmn hd hL).G.L * (canonRaiseCfg cf m n L hmn hd hL).G.d))
    (hn : n < w) (hLw : L < w) (h300 : 300 ≤ hpLo) (hS : RaiseGeomMem wm cf b hpLo hp0)
    (hb300 : hp0 ≤ bodyP) (hba : bodyP + e.val < arcInP) (haw : arcInP + 3 * e.val + 2 < 2 ^ w)
    (hI : wm dvI = e.val) (hMR : wm dvAux1 = 2 ^ (n - m) - 1) (hMN : wm dvAux2 = 2 ^ n - 1)
    (hML : wm dvAux3 = 2 ^ L - 1) (hA4 : wm dvAux4 = bodyP) (hWC : wm dvWorkC = arcInP) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let sh' := (laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b)
    RpSpec E (hRaiseRefArcBody m n) wm (132 * w + 3330) fun w' =>
      w' (bodyP + e.val) = e.val ∧
      w' (arcInP + 3 * e.val) = ((canonPosEquiv cf).symm
        (sh'.src (canonArcEquiv cf' hd'_pos e))).val ∧
      w' (arcInP + 3 * e.val + 1) = ((canonPosEquiv cf).symm
        (sh'.dst (canonArcEquiv cf' hd'_pos e))).val ∧
      w' (arcInP + 3 * e.val + 2) = sh'.b (canonArcEquiv cf' hd'_pos e) ∧
      ∀ x, 32 ≤ x → x ∉ rpTmpClobs → x ≠ bodyP + e.val →
        (x < arcInP + 3 * e.val ∨ arcInP + 3 * e.val + 3 ≤ x) → w' x = wm x := by
  obtain ⟨_, _, hCurL0, _, hgp, hgw, hwh, hG, hW⟩ := hS
  have hCurL : wm dvCurL = L := hCurL0.trans hL
  let r := 2 ^ (n - m); let posIdx := e.val / 2 ^ n
  let h' : Fin (2 ^ n) := ⟨e.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  let h : Fin cf.G.d := ⟨h'.val / r, by
    rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
  let ix : Fin cf.nX := ⟨posIdx / 2 ^ L, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr e.isLt⟩
  let ig : Fin (2 ^ cf.G.L) := ⟨posIdx % 2 ^ L, by
    rw [hL]; exact Nat.mod_lt _ (Nat.two_pow_pos L)⟩
  obtain ⟨_, hsrc_eq, hdst_eq, hwid_eq, hc_eq, hbase_eq⟩ :=
    rp_canonRaise_arc_facts cf m n L hmn hd hL b hd'_pos e
  have hix_le : ix.val * 2 ^ n + h'.val ≤ e.val := by
    have h2 := Nat.mul_le_mul_right (2 ^ n) (Nat.div_le_self posIdx (2 ^ L))
    have h3 : posIdx * 2 ^ n + h'.val = e.val := by
      dsimp only [posIdx, h']; rw [Nat.mul_comm, Nat.div_add_mod]
    exact (Nat.add_le_add_right h2 h'.val).trans_eq h3
  have hc_lt : e.val / r < cf.nX * 2 ^ cf.G.L * cf.G.d := by
    rw [hc_eq]; exact rp_mul_add_lt (rp_mul_add_lt ix.isLt ig.isLt) h.isLt
  have hnumV_le : cf.nX * 2 ^ L ≤ cf.nX * 2 ^ cf.G.L * cf.G.d := by
    rw [← hL, hd]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
  let dstY := (cf.eX.symm (cf.G.dst (cf.eX ix, h))).val
  let disp := (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val
  have hdst_lt : dstY * 2 ^ L + (ig.val ^^^ disp) < cf.nX * 2 ^ L :=
    rp_mul_add_lt (Fin.isLt _) (by rw [← hL]; exact Nat.xor_lt_two_pow ig.isLt (Fin.isLt _))
  obtain ⟨he_w, hgE300, hgE_w, hW300, hWc_w, hdst_w, hbody300⟩ :=
    rp_ref_arc_bounds h300 hgp hgw hwh hb300 hba haw (rp_mul_add_lt ix.isLt h.isLt)
      hc_lt hnumV_le hdst_lt
  obtain ⟨hg0, _, hg2, _, _, _⟩ := hG ix h
  have hw_old : wm (wm dvCurWidths + e.val / r) =
      b ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) := by
    rw [hc_eq, ← Nat.add_assoc]; exact hW ix ig h
  have hnm : n - m < w := lt_of_le_of_lt (Nat.sub_le n m) hn
  refine rp_cost (rp_ref_arc_c w) ?_
  refine rp_bind (eval_hRaiseDecodeArc n L e.val hn hLw hI hMN hML hCurL
    (lt_of_le_of_lt hix_le he_w)) fun w1 ⟨v1, _, v3, v7, f1⟩ => ?_
  refine rp_bind (rp_a_shr_vc (n - m) v3 hnm) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_bind (rp_a_add_mul 6 ((f1.trans f2).get (rfl : wm dvCurGraph = _)) (v2.trans hbase_eq)
    (lt_of_le_of_lt (Nat.le_add_right _ 2) hgE_w)) fun w3 ⟨v8, f3⟩ => ?_
  have g23 := f2.trans f3; have g13 := f1.trans g23
  refine rp_bind (eval_hRaiseDstPos L _ ig.val dstY disp hLw hgE300 hgE_w v8 (g23.get v7)
    (g13.get hCurL) ((g13.mem hgE300).trans hg0) ((g13.mem (rp_ge_add hgE300)).trans hg2) hdst_w)
    fun w4 ⟨vd, f4⟩ => ?_
  have g14 := g13.trans f4
  refine rp_bind (eval_hRaiseSplitWidth m n e.val (wm dvCurWidths) _ hnm hW300 hWc_w
    (g14.get hI) (g14.get hMR) (g14.get rfl)
    ((g14.mem (rp_ge_add hW300)).trans hw_old)) fun w5 ⟨vw, f5⟩ => ?_
  have g15 := g14.trans f5
  refine rp_post (eval_hRaiseRefArcStore e.val bodyP arcInP posIdx _ _ hbody300 hba haw
    (g15.get hI) (g15.get hA4) (g15.get hWC) (((g23.trans f4).trans f5).get v1) (f5.get vd) vw)
    fun w6 ⟨vb, a0, a1, a2, f6⟩ =>
      ⟨vb, a0.trans hsrc_eq.symm, a1.trans hdst_eq.symm, a2.trans hwid_eq.symm,
        fun x hx hn' hb ha => (f6 x hx (rp_ne_mem rfl hn') hb ha).trans (g15.sub rfl x hx hn')⟩

private lemma rp_ref_cost_le (nA nA' w : ℕ) (hle : nA ≤ nA') :
    (132 * w + 1600) + ((160 + nA * (66 * w + 670 + 174)) +
      (160 + nA' * (132 * w + 3330 + 174))) ≤ (nA' + 1) * (200 * w + 4500) := by
  have h1 := Nat.mul_le_mul_right (66 * w + 670 + 174) hle
  have h2 : nA' * (66 * w + 670 + 174) + nA' * (132 * w + 3330 + 174) ≤
      nA' * (200 * w + 4500) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Correctness of `hBuildRaiseRefineParams m n`: given `RaiseGeomMem wm cf b hpLo hp0` with
`wm dvHeap = hp0`, populates `fineHdrPtr`, the fine-list body, and `arcInPtr` satisfying
`evalMemStmt_hBuildRefine`'s `hFine` and `hArcIn` obligations for `canonRaiseStep m n L hmn`. -/
lemma evalMemStmt_hBuildRaiseRefineParams {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 : ℕ) (h300 : 300 ≤ hpLo) (h2n_w : 2 ^ n < 2 ^ w) (h2L_w : 2 ^ L < 2 ^ w)
    (hS : RaiseGeomMem wm cf b hpLo hp0) (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + raiseRefineParamsHeapSz (cf.nX * 2 ^ cf.G.L) m n < 2 ^ w)
    {rem : ℕ} (hrem : raiseRefineParamsCost (cf.nX * 2 ^ cf.G.L) n w ≤ rem) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let hd_pos : 0 < cf.G.d := hd ▸ Nat.two_pow_pos m
    let hd'_pos : 0 < cf'.G.d := Nat.two_pow_pos n
    let numV := cf.nX * 2 ^ cf.G.L
    let numA := numV * cf.G.d
    let numA' := cf'.nX * 2 ^ cf'.G.L * cf'.G.d
    let cV := canonPosEquiv cf
    let cA := canonArcEquiv cf hd_pos
    let cA' := canonArcEquiv cf' hd'_pos
    let sh' := (laneShape cf.G b).refineShape (canonRaiseOld cf m n L hmn hd hL)
      (canonRaiseWidth cf m n L hmn hd hL b)
    let fineList := refineFineList (sh := laneShape cf.G b)
      (canonRaiseFine cf m n L hmn hd hL) cA cA'
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRaiseRefineParams m n) wm om rem = some (wm', om, rem') ∧
      rem - raiseRefineParamsCost numV n w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvP2 = numV ∧ wm' dvTmpD = numA' ∧
      wm' dvHeap = hp0 + raiseRefineParamsHeapSz numV m n ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + 2 * numA ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkC ∧ wm' dvWorkC + 3 * numA' ≤ wm' dvHeap ∧
      (∀ c : Fin numA,
        let fP := wm' (wm' dvWorkA + 2 * c.val)
        wm' (wm' dvWorkA + 2 * c.val + 1) = (fineList c).length ∧
        (0 < (fineList c).length → 300 ≤ fP ∧ fP + (fineList c).length ≤ wm' dvHeap) ∧
        ∀ k : Fin (fineList c).length, wm' (fP + k.val) = ((fineList c)[k.val]'k.isLt).val) ∧
      (∀ e : Fin numA',
        wm' (wm' dvWorkC + 3 * e.val) = (cV.symm (sh'.src (cA' e))).val ∧
        wm' (wm' dvWorkC + 3 * e.val + 1) = (cV.symm (sh'.dst (cA' e))).val ∧
        wm' (wm' dvWorkC + 3 * e.val + 2) = sh'.b (cA' e)) ∧
      (∀ x, 32 ≤ x → x ∉ raiseRefineParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro cf' hd_pos hd'_pos numV numA numA' cV cA cA' sh' fineList
  let E : RpEnv w := ⟨R, A, u, Dc, om, hw⟩
  have hn := rp_lt_of_two_pow_lt h2n_w; have hLw := rp_lt_of_two_pow_lt h2L_w
  have hhp0_300 : 300 ≤ hp0 := le_trans h300 (le_trans hS.2.2.2.2.1
    (le_trans (le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.1)
      (le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.2.1)))
  set nA := numV * 2 ^ m; set nA' := numV * 2 ^ n
  have hnA_eq : numA = nA := by dsimp only [numA, nA]; rw [hd]
  have hnA'_eq : numA' = nA' := by
    change cf.nX * 2 ^ L * 2 ^ n = cf.nX * 2 ^ cf.G.L * 2 ^ n; rw [hL]
  have hnA_mul : nA * 2 ^ (n - m) = nA' := by
    dsimp only [nA, nA']; rw [Nat.mul_assoc, rp_pow_split hmn]
  have hnA_le : nA ≤ nA' := Nat.mul_le_mul_left numV (Nat.pow_le_pow_right (by decide) hmn)
  set bodyP := hp0 + 2 * nA; set arcInP := bodyP + nA'
  set hp' := hp0 + raiseRefineParamsHeapSz numV m n
  have hhp'_eq : hp' = arcInP + 3 * nA' := (rp_ref_layout hEnd).2.2.2.2.symm
  have hbody300 : 300 ≤ bodyP := rp_ge_add hhp0_300
  have harc300 : 300 ≤ arcInP := rp_ge_add hbody300
  refine (rp_cost (E := E) (rp_ref_cost_le nA nA' w hnA_le) ?_) hwm rem hrem
  refine rp_bind (eval_hRaiseRefSetup m n L numV hp0 hmn hn hLw (hS.2.2.1.trans hL)
    hS.2.2.2.1 hHp hEnd) fun w1 ⟨h1_a0, h1_a1, h1_a2, h1_a3, h1_p2, h1_td, h1_p0,
      h1_wa, h1_a4, h1_wc, h1_hp, f1⟩ => ?_
  let l1C : List ℕ := [dvI, dvIBnd, dvTmp1, dvTmp2]
  have hL1 : RpSpec E (hForRange dvI dvIBnd (eC 0) (eV dvP0) (hRaiseRefHdrBody m n)) w1
      (160 + nA * (66 * w + 670 + 174)) fun w' =>
        (∀ c < nA, w' (hp0 + 2 * c) = bodyP + c * 2 ^ (n - m) ∧
          w' (hp0 + 2 * c + 1) = 2 ^ (n - m)) ∧
        ∀ x, 32 ≤ x → x ∉ l1C → (x < hp0 ∨ hp0 + 2 * nA ≤ x) → w' x = w1 x :=
    rp_for0 _ (hRaiseRefHdrBody_ok m n).2.2 _ h1_p0
      (fun k w' => (∀ c < k, w' (hp0 + 2 * c) = bodyP + c * 2 ^ (n - m) ∧
          w' (hp0 + 2 * c + 1) = 2 ^ (n - m)) ∧
        ∀ x, 32 ≤ x → x ∉ l1C → (x < hp0 ∨ hp0 + 2 * k ≤ x) → w' x = w1 x)
      (fun _ wa wb hf ⟨hh, hfr⟩ => by
        have hm : ∀ z, 300 ≤ z → wb z = wa z := fun z hz =>
          (hf z (rp_32 hz) (rp_ne_300 (by decide) hz).symm (rp_ne_300 (by decide) hz).symm).symm
        exact ⟨fun c hc => ⟨(hm _ (rp_ge_add hhp0_300)).trans (hh c hc).1,
            (hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans (hh c hc).2⟩,
          fun x hx hn' hr => (hf x hx (rp_ne_mem rfl hn') (rp_ne_mem rfl hn')).symm.trans
            (hfr x hx hn' hr)⟩)
      ⟨fun _ hc => absurd hc (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
      (fun k w0 _ hk ⟨hh, hfr⟩ hIk => by
        have hkr : k * 2 ^ (n - m) < nA' :=
          hnA_mul ▸ Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)
        have sc := RpSc.of_rng hhp0_300 hfr
        have hhw : hp0 + 2 * k + 1 < 2 ^ w :=
          lt_trans (rp_idx_lt hk (by decide : 1 < 2)) (by omega)
        refine rp_post (eval_hRaiseRefHdrBody m n k hp0 bodyP
          (lt_of_le_of_lt (Nat.sub_le n m) hn) hhp0_300 hhw (by omega) hIk
          (sc.get h1_wa) (sc.get h1_a4) (sc.get h1_a0)) fun wn ⟨vh0, vh1, fn⟩ => ?_
        have hk300 : 300 ≤ hp0 + 2 * k := rp_ge_add hhp0_300
        refine ⟨(fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hk300)
            (rp_ne_300 (by decide) (rp_ge_add hk300))).trans hIk,
          fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hk300)
            (rp_ne_300 (by decide) (rp_ge_add hk300)), fun c hc => ?_,
          fun x hx hn' hr => (fn x hx (rp_not_mem_sub rfl hn') (by omega) (by omega)).trans
            (hfr x hx hn' (by omega))⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
        · have hc3 : 300 ≤ hp0 + 2 * c := rp_ge_add hhp0_300
          exact ⟨(fn _ (rp_32 hc3) (rp_not_mem_300 rfl hc3) (by omega) (by omega)).trans
              (hh c hlt).1,
            (fn _ (rp_32 (rp_ge_add hc3)) (rp_not_mem_300 rfl (rp_ge_add hc3))
              (by omega) (by omega)).trans (hh c hlt).2⟩
        · exact ⟨vh0, vh1⟩)
  refine rp_bind hL1 fun w2 ⟨hHdr, f2⟩ => ?_
  have s2 := RpSc.of_rng hhp0_300 f2
  have hS2 : RaiseGeomMem w2 cf b hpLo hp0 :=
    (f1.sc.trans s2).geom hS fun x hlo hhi =>
      have hx := le_trans h300 hlo
      (f2 x (rp_32 hx) (rp_not_mem_300 rfl hx) (Or.inl hhi)).trans (f1.mem hx)
  have hL2 : RpSpec E (hForRange dvI dvIBnd (eC 0) (eV dvTmpD) (hRaiseRefArcBody m n)) w2
      (160 + nA' * (132 * w + 3330 + 174)) fun w' =>
        (∀ e : Fin numA', e.val < nA' → w' (bodyP + e.val) = e.val ∧
          w' (arcInP + 3 * e.val) = (cV.symm (sh'.src (cA' e))).val ∧
          w' (arcInP + 3 * e.val + 1) = (cV.symm (sh'.dst (cA' e))).val ∧
          w' (arcInP + 3 * e.val + 2) = sh'.b (cA' e)) ∧
        ∀ x, 32 ≤ x → x ∉ rpLoopClobs →
          (x < bodyP ∨ bodyP + nA' ≤ x) → (x < arcInP ∨ arcInP + 3 * nA' ≤ x) → w' x = w2 x :=
    rp_for0 _ (hRaiseRefArcBody_ok m n).2.2 _ (s2.get h1_td)
      (fun k w' => (∀ e : Fin numA', e.val < k → w' (bodyP + e.val) = e.val ∧
          w' (arcInP + 3 * e.val) = (cV.symm (sh'.src (cA' e))).val ∧
          w' (arcInP + 3 * e.val + 1) = (cV.symm (sh'.dst (cA' e))).val ∧
          w' (arcInP + 3 * e.val + 2) = sh'.b (cA' e)) ∧
        ∀ x, 32 ≤ x → x ∉ rpLoopClobs →
          (x < bodyP ∨ bodyP + k ≤ x) → (x < arcInP ∨ arcInP + 3 * k ≤ x) → w' x = w2 x)
      (fun _ wa wb hf ⟨ha, hfr⟩ => by
        have hm : ∀ z, 300 ≤ z → wb z = wa z := fun z hz =>
          (hf z (rp_32 hz) (rp_ne_300 (by decide) hz).symm (rp_ne_300 (by decide) hz).symm).symm
        refine ⟨fun e he => ?_, fun x hx hn' rb ra =>
          (hf x hx (rp_ne_mem rfl hn') (rp_ne_mem rfl hn')).symm.trans (hfr x hx hn' rb ra)⟩
        obtain ⟨a0, a1, a2, a3⟩ := ha e he
        exact ⟨(hm _ (rp_ge_add hbody300)).trans a0, (hm _ (rp_ge_add harc300)).trans a1,
          (hm _ (rp_ge_add (rp_ge_add harc300))).trans a2,
          (hm _ (rp_ge_add (rp_ge_add harc300))).trans a3⟩)
      ⟨fun _ he => absurd he (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
      (fun k w0 _ hk ⟨ha, hfr⟩ hIk => by
        let ef : Fin numA' := ⟨k, hk.trans_eq hnA'_eq.symm⟩
        have sc0 := RpSc.of_rng2 hbody300 harc300 hfr; have sc1 := s2.trans sc0
        have hS0 : RaiseGeomMem w0 cf b hpLo hp0 := sc0.geom hS2 fun x hlo hhi =>
          have hx := le_trans h300 hlo
          have hxb : x < bodyP := lt_of_lt_of_le hhi (Nat.le_add_right _ _)
          hfr x (rp_32 hx) (rp_not_mem_300 rfl hx) (Or.inl hxb)
            (Or.inl (lt_of_lt_of_le hxb (Nat.le_add_right _ _)))
        have hba_k : bodyP + k < arcInP := Nat.add_lt_add_left hk bodyP
        have haw_k : arcInP + 3 * k + 2 < 2 ^ w :=
          lt_trans (rp_idx_lt hk (by decide : 2 < 3)) (hhp'_eq ▸ hEnd)
        refine rp_post (eval_hRaiseRefArcBody cf m n L hmn hd hL b hd'_pos hpLo hp0 bodyP arcInP
          ef hn hLw h300 hS0 (Nat.le_add_right _ _) hba_k haw_k hIk (sc1.get h1_a1)
          (sc1.get h1_a2) (sc1.get h1_a3) (sc1.get h1_a4) (sc1.get h1_wc))
          fun wn ⟨vb, a0, a1, a2, fn⟩ => ?_
        have hbk300 : 300 ≤ bodyP + k := rp_ge_add hbody300
        have hak300 : 300 ≤ arcInP + 3 * k := rp_ge_add harc300
        refine ⟨(fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hbk300)
            (Or.inl (lt_of_lt_of_le (by decide) hak300))).trans hIk,
          fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hbk300)
            (Or.inl (lt_of_lt_of_le (by decide) hak300)), fun e he => ?_,
          fun x hx hn' rb ra =>
            (fn x hx (rp_not_mem_sub rfl hn') (show x ≠ bodyP + k by omega)
              (show x < arcInP + 3 * k ∨ arcInP + 3 * k + 3 ≤ x by omega)).trans
              (hfr x hx hn' (by omega) (by omega))⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
        · obtain ⟨b0, b1, b2, b3⟩ := ha e hlt
          have hkp : ∀ z, 300 ≤ z → z ≠ bodyP + k → z < arcInP + 3 * k → wn z = w0 z :=
            fun z hz h1 h2 => fn z (rp_32 hz) (rp_not_mem_300 rfl hz) h1 (Or.inl h2)
          exact ⟨(hkp _ (rp_ge_add hbody300) (by omega) (by omega)).trans b0,
            (hkp _ (rp_ge_add harc300) (by omega) (by omega)).trans b1,
            (hkp _ (rp_ge_add (rp_ge_add harc300)) (by omega) (by omega)).trans b2,
            (hkp _ (rp_ge_add (rp_ge_add harc300)) (by omega) (by omega)).trans b3⟩
        · have hef : e = ef := Fin.ext heq; subst hef; exact ⟨vb, a0, a1, a2⟩)
  refine rp_post hL2 fun w3 ⟨hArc, f3⟩ => ?_
  have s3 := s2.trans (RpSc.of_rng2 hbody300 harc300 f3)
  have h3_wa : w3 dvWorkA = hp0 := s3.get h1_wa
  have h3_wc : w3 dvWorkC = arcInP := s3.get h1_wc
  have h3_hp : w3 dvHeap = hp' := s3.get h1_hp
  have hwa_end : hp0 + 2 * numA ≤ hp' := by
    rw [hnA_eq, hhp'_eq]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hwc_end : arcInP + 3 * numA' ≤ hp' := by rw [hnA'_eq, hhp'_eq]
  refine ⟨s3.get h1_p2, (s3.get h1_td).trans hnA'_eq.symm, h3_hp, h3_wa ▸ hhp0_300,
    h3_wa.symm ▸ h3_hp.symm ▸ hwa_end, h3_wc ▸ harc300, h3_wc.symm ▸ h3_hp.symm ▸ hwc_end,
    fun c => ?_, fun e => ?_, fun x hx hn' hrg => ?_⟩
  · have hc_lt : c.val < nA := c.isLt.trans_eq hnA_eq
    have hlen := canonRaise_refineFineList_length cf m n L hmn hd hL b cA cA' c
    have hkh : ∀ d < 2, w3 (hp0 + 2 * c.val + d) = w2 (hp0 + 2 * c.val + d) := fun d hd' => by
      have hz : 300 ≤ hp0 + 2 * c.val + d := rp_ge_add (rp_ge_add hhp0_300)
      have hzb : hp0 + 2 * c.val + d < bodyP := rp_idx_lt hc_lt hd'
      exact f3 _ (rp_32 hz) (rp_not_mem_300 rfl hz) (Or.inl hzb)
        (Or.inl (lt_of_lt_of_le hzb (Nat.le_add_right _ _)))
    have hcr_le : c.val * 2 ^ (n - m) + 2 ^ (n - m) ≤ nA' := by
      have h1 := Nat.mul_le_mul_right (2 ^ (n - m)) hc_lt
      rwa [Nat.succ_mul, hnA_mul] at h1
    have hkh0 : w3 (hp0 + 2 * c.val) = _ := (hkh 0 (by decide)).trans (hHdr c.val hc_lt).1
    dsimp only; rw [h3_wa, h3_hp, hkh0, (hkh 1 (by decide)).trans (hHdr c.val hc_lt).2]
    refine ⟨hlen.symm, fun _ => ⟨rp_ge_add hbody300, by
        rw [hlen, Nat.add_assoc, hhp'_eq]
        exact le_trans (Nat.add_le_add_left hcr_le bodyP) (Nat.le_add_right _ _)⟩, fun k => ?_⟩
    have hk_lt : k.val < 2 ^ (n - m) := k.isLt.trans_eq hlen
    have hck : c.val * 2 ^ (n - m) + k.val < nA' :=
      lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hcr_le
    let ef : Fin numA' := ⟨c.val * 2 ^ (n - m) + k.val, hck.trans_eq hnA'_eq.symm⟩
    rw [Nat.add_assoc]
    exact (hArc ef hck).1.trans
      (rp_canonRaise_fineList_val cf m n L hmn hd hL b hd_pos hd'_pos c k).symm
  · have ha := hArc e (e.isLt.trans_eq hnA'_eq); rw [h3_wc]; exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2⟩
  · rw [h3_hp] at hrg
    have h2' : x < hp0 ∨ bodyP ≤ x := rp_rng_mono le_rfl
      (by rw [hhp'_eq]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hrg
    have h3b : x < bodyP ∨ arcInP ≤ x :=
      rp_rng_mono (Nat.le_add_right _ _) (by rw [hhp'_eq]; exact Nat.le_add_right _ _) hrg
    have h3a : x < arcInP ∨ arcInP + 3 * nA' ≤ x :=
      rp_rng_mono (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hhp'_eq.ge hrg
    exact (f3 x hx (rp_not_mem_sub rfl hn') h3b h3a).trans
      ((f2 x hx (rp_not_mem_sub rfl hn') h2').trans (f1 x hx hn'))

/-! ### Part 2: `hBuildRaiseToLaneParams` -/

/-- Heap words allocated by `hBuildRaiseToLaneParams m n`:
`6 * (nX * 2^n)` (`graphP'`) + `numV * 2^n` (`widthsP'`, whose first `nX` words temporarily hold
incoming-slot counters while building `graphP'`) + `numV` (`oldVPtr`) +
`4 * (numV * 2^n)` (`arcToLanePtr`). -/
def raiseToLaneParamsHeapSz (nX numV n : ℕ) : ℕ :=
  6 * (nX * 2 ^ n) + numV * 2 ^ n + numV + 4 * (numV * 2 ^ n)

/-- Step-cost upper bound for `hBuildRaiseToLaneParams m n` (linear in `numV * 2 ^ n * w`). -/
def raiseToLaneParamsCost (numV n w : ℕ) : ℕ :=
  (numV * 2 ^ n + 1) * (350 * w + 7500)

/-- Scalar slots (in `[32, 294)`) potentially modified by `hBuildRaiseToLaneParams`. -/
def raiseToLaneParamsClobs : List ℕ :=
  [dvHeap, dvCurD, dvCurGraph, dvCurWidths, dvI, dvIBnd,
    dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5, dvTmp6, dvTmp7, dvTmp8,
    dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvP0, dvP1, dvP3, dvWorkA, dvWorkB]

/-- Setup block of `hBuildRaiseToLaneParams` (keeps old `dvCur*` intact until `hRaiseTLFinish`). -/
def hRaiseTLSetup (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseSetupMasks m n, hAssign dvAux0 (eV dvTmp1),
    hAssign dvP1 (eShl (eV dvCurNX) (eC n)), hAssign dvP3 (eShl (eV dvCurNumPos) (eC n)),
    hAssign dvAux4 (eV dvHeap), hAssign dvP0 (eAdd (eV dvAux4) (eMul (eV dvP1) (eC 6))),
    hAssign dvWorkA (eAdd (eV dvP0) (eV dvP3)),
    hAssign dvWorkB (eAdd (eV dvWorkA) (eV dvCurNumPos)),
    hAssign dvHeap (eAdd (eV dvWorkB) (eMul (eV dvP3) (eC 4)))]

/-- Decode `t = dvI` and load old `dstY, disp` into `dvTmp4, dvTmp5`. -/
def hRaiseTLGraphLoad (m n : ℕ) : MemStmt :=
  mSeqList [hAssign dvTmp1 (eShr (eV dvI) (eC n)), hAssign dvTmp2 (eAnd (eV dvI) (eV dvAux2)),
    hAssign dvTmp3 (eShr (eV dvI) (eC (n - m))),
    hAssign dvTmp3 (eAdd (eV dvCurGraph) (eMul (eV dvTmp3) (eC 6))),
    hAssign dvTmp4 (eLoad (eV dvTmp3)), hAssign dvTmp5 (eLoad (eAdd (eV dvTmp3) (eC 2)))]

/-- Read and increment `inCnt[dstY]` (at `dvP0 + dvTmp4`), saving old count in `dvTmp7`. -/
def hRaiseTLGraphBump : MemStmt :=
  mSeqList [hAssign dvTmp6 (eAdd (eV dvP0) (eV dvTmp4)), hAssign dvTmp7 (eLoad (eV dvTmp6)),
    hAssign dvTmp8 (eAdd (eV dvTmp7) (eC 1)), hStore (eV dvTmp6) (eV dvTmp8)]

/-- Write outgoing half of `graphP'[t]` and incoming half of `graphP'[dstY * 2^n + s]`. -/
def hRaiseTLGraphStore (n : ℕ) : MemStmt :=
  mSeqList [hAssign dvTmp8 (eAdd (eV dvAux4) (eMul (eV dvI) (eC 6))),
    hRaiseStore3 0 dvTmp4 dvTmp7 dvTmp5, hAssign dvTmp8 (eShl (eV dvTmp4) (eC n)),
    hAssign dvTmp8 (eAdd (eV dvTmp8) (eV dvTmp7)),
    hAssign dvTmp8 (eAdd (eV dvAux4) (eMul (eV dvTmp8) (eC 6))),
    hRaiseStore3 3 dvTmp1 dvTmp2 dvTmp5]

/-- Graph-loop body of `hBuildRaiseToLaneParams` (`t = dvI`). -/
def hRaiseTLGraphBody (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseTLGraphLoad m n, hRaiseTLGraphBump, hRaiseTLGraphStore n]

/-- Store tail of the arc-loop body of `hBuildRaiseToLaneParams`. -/
def hRaiseTLArcStore : MemStmt :=
  mSeqList [hStore (eAdd (eV dvP0) (eV dvI)) (eV dvTmp6),
    hAssign dvTmp8 (eAdd (eV dvWorkB) (eMul (eV dvI) (eC 4))),
    hRaiseStore3 0 dvTmp1 dvTmp2 dvTmp7, hStore (eAdd (eV dvTmp8) (eC 3)) (eV dvTmp3)]

/-- Arc-loop body of `hBuildRaiseToLaneParams` (`e = dvI`). -/
def hRaiseTLArcBody (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseDecodeArc n, hAssign dvTmp8 (eAdd (eV dvAux4) (eMul (eV dvTmp3) (eC 6))),
    hRaiseDstPos, hAssign dvTmp3 (eLoad (eAdd (eV dvTmp8) (eC 1))),
    hRaiseSplitWidth m n, hRaiseTLArcStore]

/-- Commit `dvCurD := 2^n`, `dvCurGraph := graphP'`, `dvCurWidths := widthsP'`. -/
def hRaiseTLFinish : MemStmt :=
  mSeqList [hAssign dvCurD (eV dvAux0), hAssign dvCurGraph (eV dvAux4),
    hAssign dvCurWidths (eV dvP0)]

/-- Build the raised `canonRaiseCfg` graph and widths tables plus `oldVPtr` and `arcToLanePtr`
for `hBuildToLane`, updating `dvCurD`, `dvCurGraph`, `dvCurWidths`, `dvWorkA`, `dvWorkB`, and
`dvHeap` while keeping `dvCurNX`, `dvCurL`, and `dvCurNumPos` unchanged. -/
def hBuildRaiseToLaneParams (m n : ℕ) : MemStmt :=
  mSeqList [hRaiseTLSetup m n,
    hForRange dvI dvIBnd (eC 0) (eV dvCurNX) (hStore (eAdd (eV dvP0) (eV dvI)) (eC 0)),
    hForRange dvI dvIBnd (eC 0) (eV dvP1) (hRaiseTLGraphBody m n),
    hForRange dvI dvIBnd (eC 0) (eV dvCurNumPos) (hStore (eAdd (eV dvWorkA) (eV dvI)) (eV dvI)),
    hForRange dvI dvIBnd (eC 0) (eV dvP3) (hRaiseTLArcBody m n), hRaiseTLFinish]

private lemma hRaiseTLGraphBody_ok (m n : ℕ) : RpOK (hRaiseTLGraphBody m n) (max 7 n) :=
  rpOK_all ⟨rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a⟩,
    rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a, rpOK_s⟩,
    rpOK_all ⟨rpOK_a, hRaiseStore3_ok, rpOK_a, rpOK_a, rpOK_a, hRaiseStore3_ok⟩⟩
private lemma hRaiseTLArcBody_ok (m n : ℕ) : RpOK (hRaiseTLArcBody m n) (max 7 n) :=
  rpOK_all ⟨hRaiseDecodeArc_ok n, rpOK_a, hRaiseDstPos_ok, rpOK_a, hRaiseSplitWidth_ok m n,
    rpOK_all ⟨rpOK_s, rpOK_a, hRaiseStore3_ok, rpOK_s⟩⟩
private lemma hBuildRaiseToLaneParams_ok (m n : ℕ) :
    RpOK (hBuildRaiseToLaneParams m n) (max 7 n) :=
  rpOK_all ⟨rpOK_all ⟨hRaiseSetupMasks_ok m n, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a, rpOK_a,
    rpOK_a, rpOK_a⟩, rpOK_for rpOK_s, rpOK_for (hRaiseTLGraphBody_ok m n), rpOK_for rpOK_s,
    rpOK_for (hRaiseTLArcBody_ok m n), rpOK_all ⟨rpOK_a, rpOK_a, rpOK_a⟩⟩

private def rpPersistB (s : ℕ) : Bool :=
  (32 ≤ s && s ≤ 48) || (50 ≤ s && s ≤ 76) || s == dvW || (200 ≤ s && s ≤ 211) ||
    s == 218 || s == 219 || s == 265 || (270 ≤ s && s ≤ 276) ||
    s == dvCurFg || s == dvCurOpsPtr || s == dvWorkD
private lemma rp_clobs_noPersistent :
    raiseRefineParamsClobs.all (fun s => 32 ≤ s && s < 294 && !rpPersistB s) = true ∧
    raiseToLaneParamsClobs.all (fun s => 32 ≤ s && s < 294 &&
      (!rpPersistB s || s == dvCurD || s == dvCurGraph || s == dvCurWidths)) = true := ⟨rfl, rfl⟩

lemma hBuildRaiseToLaneParams_allSlotsLt (w : ℕ) (h32 : 32 ≤ 2 ^ w) (h294 : 294 ≤ 2 ^ w)
    (m n : ℕ) : (hBuildRaiseToLaneParams m n).AllSlotsLt (2 ^ w) :=
  (hBuildRaiseToLaneParams_ok m n).1 w h32 h294

lemma hBuildRaiseToLaneParams_maxConst {Bnd : ℕ} (m n : ℕ) (h8 : 8 ≤ Bnd) (hn : n < Bnd) :
    (hBuildRaiseToLaneParams m n).maxConst < Bnd :=
  (hBuildRaiseToLaneParams_ok m n).2.1 Bnd (max_lt (by omega) hn)

lemma hBuildRaiseToLaneParams_noStoreOut (m n : ℕ) :
    (hBuildRaiseToLaneParams m n).NoStoreOut = true := (hBuildRaiseToLaneParams_ok m n).2.2

private def rpTLPreClobs : List ℕ :=
  [dvHeap, dvAux0, dvAux1, dvAux2, dvAux3, dvAux4, dvTmp1, dvTmp2,
    dvP0, dvP1, dvP3, dvWorkA, dvWorkB]

private lemma rp_for_store1 {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} {pReg hiReg base hi : ℕ}
    (vE : HExpr) (fn : ℕ → ℕ) (hp : wm pReg = base) (hhi : wm hiReg = hi) (hb300 : 300 ≤ base)
    (hstep : ∀ k w0 om0, k < hi → w0 pReg = base → w0 dvI = k →
      RpUpdS { E with om := om0 } (hStore (eAdd (eV pReg) (eV dvI)) vE) w0 150 (base + k) (fn k))
    (hpR : 32 ≤ pReg ∧ pReg < 294 := by decide)
    (hpN : ([dvI, dvIBnd] : List ℕ).contains pReg = false := by rfl)
    (hhiR : 32 ≤ hiReg ∧ hiReg < 294 := by decide) (hhiN : hiReg ≠ dvI := by decide) :
    RpSpec E (hForRange dvI dvIBnd (eC 0) (eV hiReg) (hStore (eAdd (eV pReg) (eV dvI)) vE))
      wm (160 + hi * (150 + 174)) fun w' =>
        (∀ k < hi, w' (base + k) = fn k) ∧
        ∀ x, 32 ≤ x → x ∉ ([dvI, dvIBnd] : List ℕ) → (x < base ∨ base + hi ≤ x) → w' x = wm x :=
  rp_for0 _ (hStore_noStoreOut _ _) 150 hhi
    (fun k w' => (∀ j < k, w' (base + j) = fn j) ∧
      ∀ x, 32 ≤ x → x ∉ ([dvI, dvIBnd] : List ℕ) → (x < base ∨ base + k ≤ x) → w' x = wm x)
    (fun _ _ _ hf ⟨hv, hfr⟩ =>
      ⟨fun j hj => (hf _ (rp_32 (rp_ge_add hb300)) (rp_ne_300 (by decide) (rp_ge_add hb300)).symm
          (rp_ne_300 (by decide) (rp_ge_add hb300)).symm).symm.trans (hv j hj),
       fun x hx hn hr => (hf x hx (rp_ne_mem rfl hn) (rp_ne_mem rfl hn)).symm.trans
         (hfr x hx hn hr)⟩)
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun k w0 om0 hk ⟨hv, hfr⟩ hIk => by
      have hp' := (RpSc.of_rng hb300 hfr).get hp hpR.1 (by omega) hpN
      refine rp_post (hstep k w0 om0 hk hp' hIk) fun wn ⟨vk, fk⟩ => ?_
      have hbk : 300 ≤ base + k := rp_ge_add hb300
      refine ⟨(fk _ (by decide) (rp_ne_300 (by decide) hbk)).trans hIk,
        fk _ (by decide) (rp_ne_300 (by decide) hbk), fun j hj => ?_,
        fun x hx hn hr => (fk x hx (by omega)).trans (hfr x hx hn (by omega))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (fk _ (rp_32 (rp_ge_add hb300)) (by omega)).trans (hv j hlt)
      · exact vk) hhiR hhiN

private lemma rp_tl_setup_c (w : ℕ) :
    720 + (50 + (120 + (120 + (50 + ((66 * w + 210) + (120 + (120 + (66 * w + 210)))))))) ≤
      132 * w + 1720 := by omega
private lemma rp_tl_gload_c (w : ℕ) :
    120 + (120 + (120 + ((66 * w + 210) + (80 + 140)))) ≤ 66 * w + 790 := by omega
private lemma rp_tl_gstore_c (w : ℕ) :
    (66 * w + 210) + (420 + (120 + (120 + ((66 * w + 210) + 420)))) ≤ 132 * w + 1500 := by omega
private lemma rp_tl_gbody_c (w : ℕ) :
    (66 * w + 790) + (400 + (132 * w + 1500)) ≤ 198 * w + 2690 := by omega
private lemma rp_tl_astore_c (w : ℕ) :
    150 + ((66 * w + 210) + (420 + 140)) ≤ 66 * w + 920 := by omega
private lemma rp_tl_abody_c (w : ℕ) :
    720 + ((66 * w + 210) + (580 + (140 + (920 + (66 * w + 920))))) ≤ 132 * w + 3490 := by omega

private lemma rp_tl_layout {hp0 nB' nA' nV M : ℕ}
    (h : hp0 + (6 * nB' + nA' + nV + 4 * nA') < M) :
    nB' < M ∧ nA' < M ∧ hp0 + 6 * nB' < M ∧ hp0 + 6 * nB' + nA' < M ∧
    hp0 + 6 * nB' + nA' + nV < M ∧ hp0 + 6 * nB' + nA' + nV + 4 * nA' < M ∧
    hp0 + 6 * nB' + nA' + nV + 4 * nA' = hp0 + (6 * nB' + nA' + nV + 4 * nA') := by omega

private lemma eval_hRaiseTLSetup {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n L nX numV hp0 : ℕ) (hn : n < w) (hL : L < w)
    (hNX : wm dvCurNX = nX) (hCurL : wm dvCurL = L) (hNP : wm dvCurNumPos = numV)
    (hHp : wm dvHeap = hp0) (hEnd : hp0 + raiseToLaneParamsHeapSz nX numV n < 2 ^ w) :
    RpSpec E (hRaiseTLSetup m n) wm (132 * w + 1720) fun w' =>
      w' dvAux0 = 2 ^ n ∧ w' dvAux1 = 2 ^ (n - m) - 1 ∧
      w' dvAux2 = 2 ^ n - 1 ∧ w' dvAux3 = 2 ^ L - 1 ∧
      w' dvP1 = nX * 2 ^ n ∧ w' dvP3 = numV * 2 ^ n ∧ w' dvAux4 = hp0 ∧
      w' dvP0 = hp0 + 6 * (nX * 2 ^ n) ∧
      w' dvWorkA = hp0 + 6 * (nX * 2 ^ n) + numV * 2 ^ n ∧
      w' dvWorkB = hp0 + 6 * (nX * 2 ^ n) + numV * 2 ^ n + numV ∧
      w' dvHeap = hp0 + raiseToLaneParamsHeapSz nX numV n ∧ RpFr wm w' rpTLPreClobs := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ := rp_tl_layout hEnd
  refine rp_cost (rp_tl_setup_c w) ?_
  refine rp_bind (eval_hRaiseSetupMasks m n L hn hL hCurL) fun w1 ⟨_, a1, t1, a2, a3, f1⟩ => ?_
  refine rp_bind (rp_a_var t1) fun w2 ⟨v2, f2⟩ => ?_
  have g2 := f1.trans f2
  refine rp_bind (rp_a_shl_vc n (g2.get hNX) hn hl1) fun w3 ⟨v3, f3⟩ => ?_
  have g3 := g2.trans f3
  refine rp_bind (rp_a_shl_vc n (g3.get hNP) hn hl2) fun w4 ⟨v4, f4⟩ => ?_
  refine rp_bind (rp_a_var ((g3.trans f4).get hHp)) fun w5 ⟨v5, f5⟩ => ?_
  refine rp_bind (rp_a_add_mul 6 v5 ((f4.trans f5).get v3) hl3) fun w6 ⟨v6, f6⟩ => ?_
  have g56 := f5.trans f6
  refine rp_bind (rp_a_add_v v6 (g56.get v4) hl4) fun w7 ⟨v7, f7⟩ => ?_
  refine rp_bind (rp_a_add_v v7 ((((g3.trans f4).trans g56).trans f7).get hNP) hl5)
    fun w8 ⟨v8, f8⟩ => ?_
  refine rp_post (rp_a_add_mul 4 v8 (((g56.trans f7).trans f8).get v4) hl6) fun w9 ⟨v9, f9⟩ => ?_
  have g89 := f8.trans f9; have g79 := f7.trans g89; have g69 := f6.trans g79
  have g59 := f5.trans g69; have g49 := f4.trans g59; have g39 := f3.trans g49
  have g29 := f2.trans g39
  exact ⟨g39.get v2, g29.get a1, g29.get a2, g29.get a3, g49.get v3, g59.get v4, g69.get v5,
    g79.get v6, g89.get v7, f9.get v8, v9.trans hl7, (f1.trans g29).sub⟩

private lemma eval_hRaiseTLGraphLoad {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n t graphP dstY disp : ℕ) (hn : n < w) (hg300 : 300 ≤ graphP)
    (hgw : graphP + 6 * (t / 2 ^ (n - m)) + 2 < 2 ^ w)
    (hI : wm dvI = t) (hMN : wm dvAux2 = 2 ^ n - 1) (hCG : wm dvCurGraph = graphP)
    (hm0 : wm (graphP + 6 * (t / 2 ^ (n - m))) = dstY)
    (hm2 : wm (graphP + 6 * (t / 2 ^ (n - m)) + 2) = disp) :
    RpSpec E (hRaiseTLGraphLoad m n) wm (66 * w + 790) fun w' =>
      w' dvTmp1 = t / 2 ^ n ∧ w' dvTmp2 = t % 2 ^ n ∧ w' dvTmp4 = dstY ∧ w' dvTmp5 = disp ∧
      RpFr wm w' [dvTmp1, dvTmp2, dvTmp3, dvTmp4, dvTmp5] := by
  have ho300 : 300 ≤ graphP + 6 * (t / 2 ^ (n - m)) := rp_ge_add hg300
  refine rp_cost (rp_tl_gload_c w) ?_
  refine rp_bind (rp_a_shr_vc n hI hn) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_and_mask (f1.get hI) (f1.get hMN)) fun w2 ⟨v2, f2⟩ => ?_
  have g2 := f1.trans f2
  refine rp_bind (rp_a_shr_vc (n - m) (g2.get hI) (lt_of_le_of_lt (Nat.sub_le n m) hn))
    fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_add_mul 6 ((g2.trans f3).get hCG) v3
    (lt_of_le_of_lt (Nat.le_add_right _ 2) hgw)) fun w4 ⟨v4, f4⟩ => ?_
  have g4 := (g2.trans f3).trans f4
  refine rp_bind (rp_a_load_v v4 (rp_32 ho300) ((g4.mem ho300).trans hm0)) fun w5 ⟨v5, f5⟩ => ?_
  refine rp_post (rp_a_load_add 2 (f5.get v4) (rp_32 ho300) hgw
    (((g4.trans f5).mem (rp_ge_add ho300)).trans hm2)) fun w6 ⟨v6, f6⟩ => ?_
  have g36 := ((f3.trans f4).trans f5).trans f6
  exact ⟨(f2.trans g36).get v1, g36.get v2, f6.get v5, v6, (g2.trans g36).sub⟩

private lemma eval_hRaiseTLGraphBump {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (cntP dstY s : ℕ) (hc300 : 300 ≤ cntP) (hcw : cntP + dstY < 2 ^ w) (hsw : s + 1 < 2 ^ w)
    (hP0 : wm dvP0 = cntP) (hT4 : wm dvTmp4 = dstY) (hms : wm (cntP + dstY) = s) :
    RpSpec E hRaiseTLGraphBump wm 400 fun w' =>
      w' dvTmp7 = s ∧ w' (cntP + dstY) = s + 1 ∧
      ∀ x, 32 ≤ x → x ∉ ([dvTmp6, dvTmp7, dvTmp8] : List ℕ) → x ≠ cntP + dstY → w' x = wm x := by
  have hcd : 300 ≤ cntP + dstY := rp_ge_add hc300
  refine rp_cost (show 120 + (80 + (120 + 80)) ≤ 400 by decide) ?_
  refine rp_bind (rp_a_add_v hP0 hT4 hcw) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_load_v v1 (rp_32 hcd) ((f1.mem hcd).trans hms)) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_bind (rp_a_add_c 1 v2 hsw) fun w3 ⟨v3, f3⟩ => ?_
  have g23 := f2.trans f3
  refine rp_post (rp_s_v_v (g23.get v1) v3) fun w4 ⟨v4, f4⟩ =>
    ⟨(RpSc.of_st hcd f4).get (f3.get v2), v4, fun x hx hn hxc =>
      (f4 x hx hxc).trans ((f1.trans g23).sub rfl x hx hn)⟩

private lemma rp_g_out_in (p a b d : ℕ) (hd : d < 3) :
    p + 6 * a + d < p + 6 * b + 3 ∨ p + 6 * b + 6 ≤ p + 6 * a + d := by omega
private lemma rp_g_in_out (p a b d : ℕ) (h1 : 3 ≤ d) (h2 : d < 6) :
    p + 6 * a + d < p + 6 * b ∨ p + 6 * b + 3 ≤ p + 6 * a + d := by omega
private lemma rp_g_same_ne (p a b off d : ℕ) (hne : a ≠ b) (hd : d < 3) :
    p + 6 * a + (off + d) < p + 6 * b + off ∨ p + 6 * b + off + 3 ≤ p + 6 * a + (off + d) := by
  omega
private lemma rp_mul_add_ne {y1 y2 s1 s2 B : ℕ} (h1 : s1 < B) (h2 : s2 < B)
    (hne : y1 ≠ y2 ∨ s1 ≠ s2) : y1 * B + s1 ≠ y2 * B + s2 := by
  intro heq; have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h1
  have hy : y1 = y2 := by
    have hd := congrArg (· / B) heq
    rwa [Nat.mul_comm y1, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, Nat.add_zero,
      Nat.mul_comm y2, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero] at hd
  subst hy; omega

private lemma eval_hRaiseTLGraphStore {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (n t gP' ix h' dstY s disp : ℕ) (hn : n < w) (hg300 : 300 ≤ gP')
    (htw : gP' + 6 * t + 2 < 2 ^ w) (hiw : gP' + 6 * (dstY * 2 ^ n + s) + 5 < 2 ^ w)
    (hI : wm dvI = t) (hA4 : wm dvAux4 = gP') (hT1 : wm dvTmp1 = ix) (hT2 : wm dvTmp2 = h')
    (hT4 : wm dvTmp4 = dstY) (hT5 : wm dvTmp5 = disp) (hT7 : wm dvTmp7 = s) :
    RpSpec E (hRaiseTLGraphStore n) wm (132 * w + 1500) fun w' =>
      w' (gP' + 6 * t) = dstY ∧ w' (gP' + 6 * t + 1) = s ∧ w' (gP' + 6 * t + 2) = disp ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 3) = ix ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 4) = h' ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 5) = disp ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp8 → (x < gP' + 6 * t ∨ gP' + 6 * t + 3 ≤ x) →
        (x < gP' + 6 * (dstY * 2 ^ n + s) + 3 ∨ gP' + 6 * (dstY * 2 ^ n + s) + 6 ≤ x) →
        w' x = wm x := by
  have hi_w : gP' + 6 * (dstY * 2 ^ n + s) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 5) hiw
  have hys_w : dstY * 2 ^ n + s < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)) (Nat.le_add_left _ gP')) hi_w
  have ht300 : 300 ≤ gP' + 6 * t := rp_ge_add hg300
  have hi300 : 300 ≤ gP' + 6 * (dstY * 2 ^ n + s) := rp_ge_add hg300
  refine rp_cost (rp_tl_gstore_c w) ?_
  refine rp_bind (rp_a_add_mul 6 hA4 hI (lt_of_le_of_lt (Nat.le_add_right _ 2) htw))
    fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (eval_hRaiseStore3 0 ht300 (by simpa using htw) v1
    (f1.get hT4) (f1.get hT7) (f1.get hT5)) fun w2 ⟨u0, u1, u2, f2⟩ => ?_
  have k2 : RpSc wm w2 [dvTmp8] := f1.sc.trans (RpSc.of_rng (l := []) ht300 fun x hx _ hr =>
    f2 x hx (by simpa using hr))
  refine rp_bind (rp_a_shl_vc n (k2.get hT4) hn
    (lt_of_le_of_lt (Nat.le_add_right _ s) hys_w)) fun w3 ⟨v3, f3⟩ => ?_
  refine rp_bind (rp_a_add_v v3 ((k2.trans f3.sc).get hT7) hys_w) fun w4 ⟨v4, f4⟩ => ?_
  refine rp_bind (rp_a_add_mul 6 (((k2.trans f3.sc).trans f4.sc).get hA4) v4 hi_w)
    fun w5 ⟨v5, f5⟩ => ?_
  have g35 := (f3.trans f4).trans f5; have k5 := k2.trans g35.sc
  refine rp_post (eval_hRaiseStore3 3 hi300 hiw v5 (k5.get hT1) (k5.get hT2) (k5.get hT5))
    fun w6 ⟨o3, o4, o5, f6⟩ => ?_
  have hout : ∀ d < 3, w6 (gP' + 6 * t + d) = w2 (gP' + 6 * t + d) := fun d hd =>
    have hz := rp_ge_add (b := d) ht300
    (f6 _ (rp_32 hz) (rp_g_out_in gP' t _ d hd)).trans (g35.mem hz)
  exact ⟨(hout 0 (by decide)).trans u0, (hout 1 (by decide)).trans u1,
    (hout 2 (by decide)).trans u2, o3, o4, o5, fun x hx h8 ro ri =>
      (f6 x hx ri).trans ((g35.sub (l2 := [dvTmp8]) rfl x hx (by simp [h8])).trans
        ((f2 x hx (by simpa using ro)).trans (f1 x hx (by simp [h8]))))⟩

private lemma eval_hRaiseTLGraphBody {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n t graphP gP' cntP dstY disp s : ℕ) (hn : n < w) (hg300 : 300 ≤ graphP)
    (hgw : graphP + 6 * (t / 2 ^ (n - m)) + 2 < 2 ^ w) (hg'300 : 300 ≤ gP')
    (htc : gP' + 6 * t + 6 ≤ cntP) (hic : gP' + 6 * (dstY * 2 ^ n + s) + 6 ≤ cntP)
    (hcw : cntP + dstY < 2 ^ w) (hsw : s + 1 < 2 ^ w)
    (hI : wm dvI = t) (hMN : wm dvAux2 = 2 ^ n - 1) (hCG : wm dvCurGraph = graphP)
    (hA4 : wm dvAux4 = gP') (hP0 : wm dvP0 = cntP)
    (hm0 : wm (graphP + 6 * (t / 2 ^ (n - m))) = dstY)
    (hm2 : wm (graphP + 6 * (t / 2 ^ (n - m)) + 2) = disp) (hms : wm (cntP + dstY) = s) :
    RpSpec E (hRaiseTLGraphBody m n) wm (198 * w + 2690) fun w' =>
      w' (cntP + dstY) = s + 1 ∧
      w' (gP' + 6 * t) = dstY ∧ w' (gP' + 6 * t + 1) = s ∧ w' (gP' + 6 * t + 2) = disp ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 3) = t / 2 ^ n ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 4) = t % 2 ^ n ∧
      w' (gP' + 6 * (dstY * 2 ^ n + s) + 5) = disp ∧
      ∀ x, 32 ≤ x → x ∉ rpTmpClobs → x ≠ cntP + dstY →
        (x < gP' + 6 * t ∨ gP' + 6 * t + 3 ≤ x) →
        (x < gP' + 6 * (dstY * 2 ^ n + s) + 3 ∨ gP' + 6 * (dstY * 2 ^ n + s) + 6 ≤ x) →
        w' x = wm x := by
  have hc300 : 300 ≤ cntP :=
    le_trans (rp_ge_add (b := 6) (rp_ge_add (b := 6 * t) hg'300)) htc
  have hcd300 : 300 ≤ cntP + dstY := rp_ge_add hc300
  have hcnt_w : cntP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ dstY) hcw
  have htw : gP' + 6 * t + 2 < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 6) _) htc) hcnt_w
  have hiw : gP' + 6 * (dstY * 2 ^ n + s) + 5 < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.add_le_add_left (by decide : 5 ≤ 6) _) hic) hcnt_w
  refine rp_cost (rp_tl_gbody_c w) ?_
  refine rp_bind (eval_hRaiseTLGraphLoad m n t graphP dstY disp hn hg300 hgw hI hMN hCG hm0 hm2)
    fun w1 ⟨vt1, vt2, vt4, vt5, f1⟩ => ?_
  refine rp_bind (eval_hRaiseTLGraphBump cntP dstY s hc300 hcw hsw (f1.get hP0) vt4
    ((f1.mem hcd300).trans hms)) fun w2 ⟨vt7, vcnt, f2⟩ => ?_
  have k2 : RpSc w1 w2 [dvTmp6, dvTmp7, dvTmp8] :=
    fun q h1 h2 hq => f2 q h1 hq (rp_ne_300 h2 hcd300)
  have k12 := f1.sc.trans k2
  refine rp_post (eval_hRaiseTLGraphStore n t gP' _ _ dstY s disp hn hg'300 htw hiw
    (k12.get hI) (k12.get hA4) (k2.get vt1) (k2.get vt2) (k2.get vt4) (k2.get vt5) vt7)
    fun w3 ⟨o0, o1, o2, i3, i4, i5, f3⟩ => ?_
  have hcnt3 : w3 (cntP + dstY) = s + 1 :=
    (f3 _ (rp_32 hcd300) (rp_ne_300 (by decide) hcd300).symm
      (Or.inr (le_trans (le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) htc)
        (Nat.le_add_right _ _)))
      (Or.inr (le_trans hic (Nat.le_add_right _ _)))).trans vcnt
  exact ⟨hcnt3, o0, o1, o2, i3, i4, i5, fun x hx hn' hxc ro ri =>
    (f3 x hx (rp_ne_mem rfl hn') ro ri).trans
      ((f2 x hx (rp_not_mem_sub rfl hn') hxc).trans (f1.sub rfl x hx hn'))⟩

private lemma eval_hRaiseTLGraphLoop {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) (hpLo hp0 : ℕ) (hn : n < w) (h2n_w : 2 ^ n < 2 ^ w) (h300 : 300 ≤ hpLo)
    (hS : RaiseGeomMem wm cf b hpLo hp0) (hEnd : hp0 + 6 * (cf.nX * 2 ^ n) + cf.nX < 2 ^ w)
    (hP1 : wm dvP1 = cf.nX * 2 ^ n) (hMN : wm dvAux2 = 2 ^ n - 1)
    (hA4 : wm dvAux4 = hp0) (hP0 : wm dvP0 = hp0 + 6 * (cf.nX * 2 ^ n))
    (hZero : ∀ y < cf.nX, wm (hp0 + 6 * (cf.nX * 2 ^ n) + y) = 0) :
    let G' := canonRaiseGraph cf m n L hmn hd hL
    RpSpec E (hForRange dvI dvIBnd (eC 0) (eV dvP1) (hRaiseTLGraphBody m n)) wm
      (160 + cf.nX * 2 ^ n * (198 * w + 2690 + 174)) fun w' =>
        (∀ (ix : Fin cf.nX) (h' : Fin (2 ^ n)),
          let e := hp0 + 6 * (ix.val * 2 ^ n + h'.val); let inA := G'.inBase (cf.eX ix) h'
          w' e = (cf.eX.symm (G'.dst (cf.eX ix, h'))).val ∧
          w' (e + 1) = (G'.inSlot (cf.eX ix, h')).val ∧
          w' (e + 2) = (finVecEquiv L (G'.displ (cf.eX ix, h'))).val ∧
          w' (e + 3) = (cf.eX.symm inA.1).val ∧ w' (e + 4) = inA.2.val ∧
          w' (e + 5) = (finVecEquiv L (G'.displ inA)).val) ∧
        ∀ x, 32 ≤ x → x ∉ rpLoopClobs →
          (x < hp0 ∨ hp0 + 6 * (cf.nX * 2 ^ n) + cf.nX ≤ x) → w' x = wm x := by
  intro G'; obtain ⟨_, _, _, _, hgp, hgw, hwh, hG, _⟩ := hS
  have hhp0_300 : 300 ≤ hp0 := le_trans h300 (le_trans hgp
    (le_trans (le_trans (Nat.le_add_right _ _) hgw) (le_trans (Nat.le_add_right _ _) hwh)))
  let r := 2 ^ (n - m); let cntP := hp0 + 6 * (cf.nX * 2 ^ n)
  have hcnt300 : 300 ≤ cntP := rp_ge_add hhp0_300
  let allA := canonRaiseArcList cf r
  let dstF : RaiseArc cf.G r → cf.G.X := fun a => cf.G.dst a.1
  let inCnt : ℕ → Fin cf.nX → ℕ := fun k y => (filterSubList (allA.take k) dstF (cf.eX y)).length
  have hdr : cf.G.d * r = 2 ^ n := by rw [hd, rp_pow_split hmn]
  have hall_len : allA.length = cf.nX * 2 ^ n := by rw [rp_canonRaiseArcList_length, hdr]
  let P : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    (∀ y : Fin cf.nX, w' (cntP + y.val) = inCnt k y) ∧
    (∀ (ix : Fin cf.nX) (h' : Fin (2 ^ n)), ix.val * 2 ^ n + h'.val < k →
      w' (hp0 + 6 * (ix.val * 2 ^ n + h'.val)) = (cf.eX.symm (G'.dst (cf.eX ix, h'))).val ∧
      w' (hp0 + 6 * (ix.val * 2 ^ n + h'.val) + 1) = (G'.inSlot (cf.eX ix, h')).val ∧
      w' (hp0 + 6 * (ix.val * 2 ^ n + h'.val) + 2) =
        (finVecEquiv L (G'.displ (cf.eX ix, h'))).val) ∧
    (∀ (y : Fin cf.nX) (s : Fin (2 ^ n)), s.val < inCnt k y →
      w' (hp0 + 6 * (y.val * 2 ^ n + s.val) + 3) = (cf.eX.symm (G'.inBase (cf.eX y) s).1).val ∧
      w' (hp0 + 6 * (y.val * 2 ^ n + s.val) + 4) = (G'.inBase (cf.eX y) s).2.val ∧
      w' (hp0 + 6 * (y.val * 2 ^ n + s.val) + 5) =
        (finVecEquiv L (G'.displ (G'.inBase (cf.eX y) s))).val) ∧
    ∀ x, 32 ≤ x → x ∉ rpLoopClobs → (x < hp0 ∨ cntP + cf.nX ≤ x) → w' x = wm x
  refine rp_post (rp_for0 _ (hRaiseTLGraphBody_ok m n).2.2 (198 * w + 2690) hP1 P ?_
    ⟨fun y => hZero y.val y.isLt, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩ ?_)
    fun wm' ⟨_, hOut, hIn, hFr⟩ => ⟨fun ix h' => ?_, hFr⟩
  · intro _ wa wb hf ⟨hc, ho, hi, hfr⟩
    have hm : ∀ z, 300 ≤ z → wb z = wa z := fun z hz =>
      (hf z (rp_32 hz) (rp_ne_300 (by decide) hz).symm (rp_ne_300 (by decide) hz).symm).symm
    refine ⟨fun y => (hm _ (rp_ge_add hcnt300)).trans (hc y), fun ix h' hlt => ?_,
      fun y s hlt => ?_, fun x hx hn' hr =>
        (hf x hx (rp_ne_mem rfl hn') (rp_ne_mem rfl hn')).symm.trans (hfr x hx hn' hr)⟩
    · obtain ⟨a, b', c⟩ := ho ix h' hlt
      exact ⟨(hm _ (rp_ge_add hhp0_300)).trans a,
        (hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans b',
        (hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans c⟩
    · obtain ⟨a, b', c⟩ := hi y s hlt
      exact ⟨(hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans a,
        (hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans b',
        (hm _ (rp_ge_add (rp_ge_add hhp0_300))).trans c⟩
  · intro k w0 _ hk ⟨hc, ho, hi, hf⟩ hIk
    let ix : Fin cf.nX := ⟨k / 2 ^ n, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr hk⟩
    let h' : Fin (2 ^ n) := ⟨k % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    have hk_eq : ix.val * 2 ^ n + h'.val = k := by
      dsimp only [ix, h']; rw [Nat.mul_comm, Nat.div_add_mod]
    let h : Fin cf.G.d := ⟨h'.val / r, by
      rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
    let j : Fin r := ⟨h'.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have hkr : k / r = ix.val * cf.G.d + h.val := by
      rw [← hk_eq, rp_base_div_eq hmn]; exact congrArg (· + h.val) (congrArg (ix.val * ·) hd.symm)
    have hkr_lt : k / r < cf.nX * cf.G.d := hkr ▸ rp_mul_add_lt ix.isLt h.isLt
    let y0 : Fin cf.nX := cf.eX.symm (cf.G.dst (cf.eX ix, h))
    have hy0 : cf.eX y0 = cf.G.dst (cf.eX ix, h) := cf.eX.apply_symm_apply _
    obtain ⟨hdst, hdisp, hinS, hinB⟩ := rp_canonRaiseGraph_entry cf m n L hmn hd hL ix h'
    let s0 : Fin (2 ^ n) := G'.inSlot (cf.eX ix, h')
    have hs0_eq : s0.val = inCnt k y0 := by
      change (G'.inSlot (cf.eX ix, h')).val = _
      rw [hinS, hk_eq]; dsimp only [inCnt, allA, dstF]; rw [hy0]
    have hys_lt : y0.val * 2 ^ n + s0.val < cf.nX * 2 ^ n := rp_mul_add_lt y0.isLt s0.isLt
    have sc := RpSc.of_rng hhp0_300 hf
    obtain ⟨hg0, _, hg2, _, _, _⟩ := hG ix h
    have hold_lo : 300 ≤ wm dvCurGraph + 6 * (k / r) := rp_ge_add (le_trans h300 hgp)
    have hold_hi : wm dvCurGraph + 6 * (k / r) + 2 < hp0 :=
      lt_of_lt_of_le (rp_idx_lt hkr_lt (by decide : 2 < 6))
        (le_trans hgw (le_trans (Nat.le_add_right _ _) hwh))
    have hm0 : w0 (wm dvCurGraph + 6 * (k / r)) = y0.val := by
      rw [hf _ (rp_32 hold_lo) (rp_not_mem_300 rfl hold_lo)
        (Or.inl (lt_of_le_of_lt (Nat.le_add_right _ 2) hold_hi)), hkr]; exact hg0
    have hm2 : w0 (wm dvCurGraph + 6 * (k / r) + 2) =
        (finVecEquiv cf.G.L (cf.G.displ (cf.eX ix, h))).val := by
      rw [hf _ (rp_32 (rp_ge_add hold_lo)) (rp_not_mem_300 rfl (rp_ge_add hold_lo))
        (Or.inl hold_hi), hkr]; exact hg2
    have htc : hp0 + 6 * k + 6 ≤ cntP := rp_idx_lt hk (by decide : 5 < 6)
    have hic : hp0 + 6 * (y0.val * 2 ^ n + s0.val) + 6 ≤ cntP :=
      rp_idx_lt hys_lt (by decide : 5 < 6)
    have hhp0_w : hp0 < 2 ^ w :=
      lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hEnd
    refine rp_post (eval_hRaiseTLGraphBody m n k (wm dvCurGraph) hp0 cntP y0.val _ s0.val hn
      (le_trans h300 hgp) (lt_trans hold_hi hhp0_w) hhp0_300 htc hic
      (lt_trans (Nat.add_lt_add_left y0.isLt cntP) hEnd) (lt_of_le_of_lt s0.isLt h2n_w)
      hIk (sc.get hMN) (sc.get rfl) (sc.get hA4) (sc.get hP0) hm0 hm2
      ((hc y0).trans hs0_eq.symm)) fun wn ⟨vcnt, o0, o1, o2, i3, i4, i5, fn⟩ => ?_
    have hk_all : k < allA.length := hk.trans_eq hall_len.symm
    have hget_k : allA[k]'hk_all = ((cf.eX ix, h), j) := by
      have hke : k = ix.val * (cf.G.d * r) + (h.val * r + j.val) := by
        rw [hdr]; dsimp only [h, j]; rw [Nat.mul_comm (h'.val / r) r, Nat.div_add_mod, hk_eq]
      simpa [allA, ← hke] using rp_canonRaiseArcList_getElem cf r ix h j (by rwa [← hke])
    have hcnt_step : ∀ y : Fin cf.nX,
        inCnt (k + 1) y = inCnt k y + if y = y0 then 1 else 0 := fun y => by
      dsimp only [inCnt]; rw [rp_filterSubList_take_succ_len allA dstF (cf.eX y) hk_all]
      have hiff : (dstF (allA[k]'hk_all) = cf.eX y) ↔ y = y0 := by
        dsimp only [dstF]; rw [hget_k, ← hy0]
        exact ⟨fun he => (cf.eX.injective he).symm, fun he => by rw [he]⟩
      simp only [hiff]
    have hcy300 : 300 ≤ cntP + y0.val := rp_ge_add hcnt300
    have hreg : RpSc w0 wn rpTmpClobs := fun q h1 h2 h3 =>
      fn q h1 h3 (rp_ne_300 h2 hcy300)
        (Or.inl (lt_of_lt_of_le h2 (rp_ge_add hhp0_300)))
        (Or.inl (lt_of_lt_of_le h2 (rp_ge_add (rp_ge_add hhp0_300))))
    have hmem : ∀ z, 300 ≤ z → z ≠ cntP + y0.val →
        (z < hp0 + 6 * k ∨ hp0 + 6 * k + 3 ≤ z) →
        (z < hp0 + 6 * (y0.val * 2 ^ n + s0.val) + 3 ∨
          hp0 + 6 * (y0.val * 2 ^ n + s0.val) + 6 ≤ z) → wn z = w0 z :=
      fun z hz => fn z (rp_32 hz) (rp_not_mem_300 rfl hz)
    refine ⟨hreg.get hIk, hreg.get rfl, fun y => ?_, fun ix' h'' hlt => ?_,
      fun y s hlt => ?_, fun x hx hn' hrg => ?_⟩
    · rw [hcnt_step y]; by_cases hy : y = y0
      · subst hy; rw [if_pos rfl, ← hs0_eq]; exact vcnt
      · rw [if_neg hy, Nat.add_zero]
        exact (hmem _ (rp_ge_add hcnt300)
          (fun he => hy (Fin.ext (Nat.add_left_cancel he)))
          (Or.inr (le_trans (le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) htc)
            (Nat.le_add_right _ _)))
          (Or.inr (le_trans hic (Nat.le_add_right _ _)))).trans (hc y)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | heq
      · obtain ⟨a, b', c⟩ := ho ix' h'' h1; set t' := ix'.val * 2 ^ n + h''.val
        have hkp : ∀ d < 3, wn (hp0 + 6 * t' + d) = w0 (hp0 + 6 * t' + d) := fun d hd' =>
          hmem _ (rp_ge_add (rp_ge_add hhp0_300))
            (Nat.ne_of_lt (lt_of_lt_of_le (rp_idx_lt (lt_trans h1 hk) (lt_trans hd' (by decide)))
              (Nat.le_add_right _ _)))
            (by simpa using rp_g_same_ne hp0 t' k 0 d (Nat.ne_of_lt h1) hd')
            (rp_g_out_in hp0 t' _ d hd')
        exact ⟨(hkp 0 (by decide)).trans a, (hkp 1 (by decide)).trans b',
          (hkp 2 (by decide)).trans c⟩
      · have hpair : ix' = ix ∧ h'' = h' := by
          by_contra hnp
          exact rp_mul_add_ne h''.isLt h'.isLt (by
            by_cases hx : ix' = ix
            · exact Or.inr fun hs => hnp ⟨hx, Fin.ext hs⟩
            · exact Or.inl fun hs => hx (Fin.ext hs)) (heq.trans hk_eq.symm)
        rcases hpair with ⟨rfl, rfl⟩; rw [hk_eq]
        exact ⟨o0.trans (congrArg (fun x => (cf.eX.symm x).val) hdst.symm), o1,
          o2.trans hdisp.symm⟩
    · rw [hcnt_step y] at hlt; by_cases hcur : y = y0 ∧ s = s0
      · rcases hcur with ⟨rfl, rfl⟩
        have hinB' : G'.inBase (cf.eX y0) s0 = (cf.eX ix, h') := by rw [hy0]; exact hinB
        rw [hinB', cf.eX.symm_apply_apply]; exact ⟨i3, i4, i5.trans hdisp.symm⟩
      · have hprev : s.val < inCnt k y := by
          by_cases hy : y = y0
          · subst hy; rw [if_pos rfl, ← hs0_eq] at hlt; rw [← hs0_eq]
            exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun he => hcur ⟨rfl, Fin.ext he⟩
          · rwa [if_neg hy, Nat.add_zero] at hlt
        obtain ⟨a, b', c⟩ := hi y s hprev; set t' := y.val * 2 ^ n + s.val
        have ht'_lt : t' < cf.nX * 2 ^ n := rp_mul_add_lt y.isLt s.isLt
        have hne : t' ≠ y0.val * 2 ^ n + s0.val := rp_mul_add_ne s.isLt s0.isLt (by
          by_cases hy : y = y0
          · exact Or.inr fun hs => hcur ⟨hy, Fin.ext hs⟩
          · exact Or.inl fun hs => hy (Fin.ext hs))
        have hkp : ∀ d < 3, wn (hp0 + 6 * t' + (3 + d)) = w0 (hp0 + 6 * t' + (3 + d)) :=
          fun d hd' => hmem _ (rp_ge_add (rp_ge_add hhp0_300))
            (Nat.ne_of_lt (lt_of_lt_of_le (rp_idx_lt ht'_lt (by omega)) (Nat.le_add_right _ _)))
            (rp_g_in_out hp0 t' k (3 + d) (Nat.le_add_right 3 d) (Nat.add_lt_add_left hd' 3))
            (rp_g_same_ne hp0 t' _ 3 d hne hd')
        exact ⟨(hkp 0 (by decide)).trans a, (hkp 1 (by decide)).trans b',
          (hkp 2 (by decide)).trans c⟩
    · have hxc : x ≠ cntP + y0.val := by
        rcases hrg with h1 | h2
        · exact Nat.ne_of_lt (lt_of_lt_of_le h1 (le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)))
        · exact (Nat.ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left y0.isLt cntP) h2)).symm
      exact (fn x hx (rp_not_mem_sub rfl hn') hxc
        (rp_rng_mono (Nat.le_add_right _ _) (le_trans
          (le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) htc) (Nat.le_add_right _ _)) hrg)
        (rp_rng_mono (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          (le_trans hic (Nat.le_add_right _ _)) hrg)).trans (hf x hx hn' hrg)
  · have hfull : inCnt (cf.nX * 2 ^ n) ix = 2 ^ n := by
      dsimp only [inCnt]; rw [← hall_len, List.take_length]
      exact filterSubList_length allA (canonRaiseArcList_nodup cf r) (canonRaiseArcList_mem cf r)
        dstF (fun v => (card_raise_dst cf.G r v).trans hdr) (cf.eX ix)
    obtain ⟨o0, o1, o2⟩ := hOut ix h' (rp_mul_add_lt ix.isLt h'.isLt)
    obtain ⟨i3, i4, i5⟩ := hIn ix h' (h'.isLt.trans_eq hfull.symm)
    exact ⟨o0, o1, o2, i3, i4, i5⟩

private lemma eval_hRaiseTLArcStore {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (e wP' atlP srcV slotV dstV inSV widV : ℕ) (hw300 : 300 ≤ wP') (hwa : wP' + e < atlP)
    (haw : atlP + 4 * e + 3 < 2 ^ w) (hI : wm dvI = e) (hP0 : wm dvP0 = wP')
    (hWB : wm dvWorkB = atlP) (hT1 : wm dvTmp1 = srcV) (hT2 : wm dvTmp2 = slotV)
    (hT7 : wm dvTmp7 = dstV) (hT3 : wm dvTmp3 = inSV) (hT6 : wm dvTmp6 = widV) :
    RpSpec E hRaiseTLArcStore wm (66 * w + 920) fun w' =>
      w' (wP' + e) = widV ∧ w' (atlP + 4 * e) = srcV ∧ w' (atlP + 4 * e + 1) = slotV ∧
      w' (atlP + 4 * e + 2) = dstV ∧ w' (atlP + 4 * e + 3) = inSV ∧
      ∀ x, 32 ≤ x → x ≠ dvTmp8 → x ≠ wP' + e →
        (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) → w' x = wm x := by
  have hwe300 : 300 ≤ wP' + e := rp_ge_add hw300
  have ha300 : 300 ≤ atlP + 4 * e := rp_ge_add (le_of_lt (lt_of_le_of_lt hwe300 hwa))
  have ha_w : atlP + 4 * e < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 3) haw
  have hwe_a : wP' + e < atlP + 4 * e := lt_of_lt_of_le hwa (Nat.le_add_right _ _)
  refine rp_cost (rp_tl_astore_c w) ?_
  refine rp_bind (rp_s_addv_v hP0 hI (lt_trans hwe_a ha_w) hT6) fun w1 ⟨v1, f1⟩ => ?_
  have k1 := RpSc.of_st hwe300 f1
  refine rp_bind (rp_a_add_mul 4 (k1.get hWB) (k1.get hI) ha_w) fun w2 ⟨v2, f2⟩ => ?_
  have k2 := k1.trans f2.sc
  refine rp_bind (eval_hRaiseStore3 0 ha300 (lt_trans (Nat.lt_succ_self _) haw) v2
    (k2.get hT1) (k2.get hT2) (k2.get hT7)) fun w3 ⟨u0, u1, u2, f3⟩ => ?_
  have k3 : RpSc w2 w3 [] := RpSc.of_rng ha300 fun x hx _ hr => f3 x hx (by simpa using hr)
  refine rp_post (rp_s_add_v 3 (k3.get v2) haw ((k2.trans k3).get hT3)) fun w4 ⟨u3, f4⟩ => ?_
  have hne3 : ∀ d < 3, atlP + 4 * e + d ≠ atlP + 4 * e + 3 := fun d hd =>
    Nat.ne_of_lt (Nat.add_lt_add_left hd _)
  refine ⟨(f4 _ (rp_32 hwe300) (Nat.ne_of_lt (lt_of_lt_of_le hwe_a (Nat.le_add_right _ 3)))).trans
      ((f3 _ (rp_32 hwe300) (Or.inl (by simpa using hwe_a))).trans ((f2.mem hwe300).trans v1)),
    (f4 _ (rp_32 ha300) (hne3 0 (by decide))).trans u0,
    (f4 _ (rp_32 (rp_ge_add ha300)) (hne3 1 (by decide))).trans u1,
    (f4 _ (rp_32 (rp_ge_add ha300)) (hne3 2 (by decide))).trans u2, u3,
    fun x hx h8 hw' ha => (f4 x hx (by rcases ha with h | h <;> omega)).trans
      ((f3 x hx (by rcases ha with h | h <;> omega)).trans
        ((f2 x hx (by simp [h8])).trans (f1 x hx hw')))⟩

private lemma eval_hRaiseTLArcBody {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (m n L e gP' oldWP wP' atlP dstY inS disp oldW : ℕ) (hn : n < w) (hLw : L < w)
    (hg300 : 300 ≤ gP') (hgw : gP' + 6 * (e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n) + 2 < 2 ^ w)
    (ho300 : 300 ≤ oldWP) (how : oldWP + e / 2 ^ (n - m) < 2 ^ w)
    (hw300 : 300 ≤ wP') (hwa : wP' + e < atlP) (haw : atlP + 4 * e + 3 < 2 ^ w)
    (hdst_w : dstY * 2 ^ L + (e / 2 ^ n % 2 ^ L ^^^ disp) < 2 ^ w)
    (hI : wm dvI = e) (hCurL : wm dvCurL = L) (hCW : wm dvCurWidths = oldWP)
    (hMR : wm dvAux1 = 2 ^ (n - m) - 1) (hMN : wm dvAux2 = 2 ^ n - 1)
    (hML : wm dvAux3 = 2 ^ L - 1) (hA4 : wm dvAux4 = gP')
    (hP0 : wm dvP0 = wP') (hWB : wm dvWorkB = atlP)
    (hm0 : wm (gP' + 6 * (e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n)) = dstY)
    (hm1 : wm (gP' + 6 * (e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n) + 1) = inS)
    (hm2 : wm (gP' + 6 * (e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n) + 2) = disp)
    (hmW : wm (oldWP + e / 2 ^ (n - m)) = oldW) :
    RpSpec E (hRaiseTLArcBody m n) wm (132 * w + 3490) fun w' =>
      w' (wP' + e) = oldW / 2 ^ (n - m) +
        (if e % 2 ^ (n - m) < oldW % 2 ^ (n - m) then 1 else 0) ∧
      w' (atlP + 4 * e) = e / 2 ^ n ∧ w' (atlP + 4 * e + 1) = e % 2 ^ n ∧
      w' (atlP + 4 * e + 2) = dstY * 2 ^ L + (e / 2 ^ n % 2 ^ L ^^^ disp) ∧
      w' (atlP + 4 * e + 3) = inS ∧
      ∀ x, 32 ≤ x → x ∉ rpTmpClobs → x ≠ wP' + e →
        (x < atlP + 4 * e ∨ atlP + 4 * e + 4 ≤ x) → w' x = wm x := by
  let bI := e / 2 ^ n / 2 ^ L * 2 ^ n + e % 2 ^ n; let gE := gP' + 6 * bI
  have hbI_w : bI < 2 ^ w := lt_of_le_of_lt
    (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
      (le_trans (Nat.le_add_left _ gP') (Nat.le_add_right _ 2))) hgw
  have hgE300 : 300 ≤ gE := rp_ge_add hg300
  refine rp_cost (rp_tl_abody_c w) ?_
  refine rp_bind (eval_hRaiseDecodeArc n L e hn hLw hI hMN hML hCurL hbI_w)
    fun w1 ⟨vt1, vt2, vt3, vt7, f1⟩ => ?_
  refine rp_bind (rp_a_add_mul 6 (f1.get hA4) vt3
    (lt_of_le_of_lt (Nat.le_add_right _ 2) hgw)) fun w2 ⟨v2, f2⟩ => ?_
  have g12 := f1.trans f2
  refine rp_bind (eval_hRaiseDstPos L gE _ dstY disp hLw hgE300 hgw v2 (f2.get vt7)
    (g12.get hCurL) ((g12.mem hgE300).trans hm0) ((g12.mem (rp_ge_add hgE300)).trans hm2) hdst_w)
    fun w3 ⟨v3, f3⟩ => ?_
  have g13 := g12.trans f3
  refine rp_bind (rp_a_load_add 1 (f3.get v2) (rp_32 hgE300)
    (lt_trans (Nat.lt_succ_self (gE + 1)) hgw) ((g13.mem (rp_ge_add hgE300)).trans hm1))
    fun w4 ⟨v4, f4⟩ => ?_
  have g14 := g13.trans f4
  refine rp_bind (eval_hRaiseSplitWidth m n e oldWP oldW (lt_of_le_of_lt (Nat.sub_le n m) hn)
    ho300 how (g14.get hI) (g14.get hMR) (g14.get hCW) ((g14.mem (rp_ge_add ho300)).trans hmW))
    fun w5 ⟨v5, f5⟩ => ?_
  have g15 := g14.trans f5; have g25 := ((f2.trans f3).trans f4).trans f5
  refine rp_post (eval_hRaiseTLArcStore e wP' atlP _ _ _ inS _ hw300 hwa haw
    (g15.get hI) (g15.get hP0) (g15.get hWB) (g25.get vt1) (g25.get vt2)
    ((f4.trans f5).get v3) (f5.get v4) v5) fun w6 ⟨vw, u0, u1, u2, u3, f6⟩ =>
      ⟨vw, u0, u1, u2, u3, fun x hx hn' hw' ha =>
        (f6 x hx (rp_ne_mem rfl hn') hw' ha).trans (g15.sub rfl x hx hn')⟩

private lemma eval_hRaiseTLArcLoop {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ}
    (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) (hd'_pos : 0 < (canonRaiseCfg cf m n L hmn hd hL).G.d)
    (hpLo hp0 wP' atlP nA' : ℕ) (hn : n < w) (hLw : L < w) (h300 : 300 ≤ hpLo)
    (hS : RaiseGeomMem wm cf b hpLo hp0)
    (hnA'_eq : (canonRaiseCfg cf m n L hmn hd hL).nX *
      2 ^ (canonRaiseCfg cf m n L hmn hd hL).G.L *
      (canonRaiseCfg cf m n L hmn hd hL).G.d = nA')
    (hgw' : hp0 + 6 * (cf.nX * 2 ^ n) ≤ wP') (hwa' : wP' + nA' ≤ atlP)
    (haw' : atlP + 4 * nA' < 2 ^ w)
    (hG' : ∀ (ix : Fin cf.nX) (h' : Fin (2 ^ n)),
      let G' := canonRaiseGraph cf m n L hmn hd hL; let gE := hp0 + 6 * (ix.val * 2 ^ n + h'.val)
      wm gE = (cf.eX.symm (G'.dst (cf.eX ix, h'))).val ∧
      wm (gE + 1) = (G'.inSlot (cf.eX ix, h')).val ∧
      wm (gE + 2) = (finVecEquiv L (G'.displ (cf.eX ix, h'))).val)
    (hP3 : wm dvP3 = nA') (hMR : wm dvAux1 = 2 ^ (n - m) - 1) (hMN : wm dvAux2 = 2 ^ n - 1)
    (hML : wm dvAux3 = 2 ^ L - 1) (hA4 : wm dvAux4 = hp0) (hP0 : wm dvP0 = wP')
    (hWB : wm dvWorkB = atlP) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL; let cA' := canonArcEquiv cf' hd'_pos
    RpSpec E (hForRange dvI dvIBnd (eC 0) (eV dvP3) (hRaiseTLArcBody m n)) wm
      (160 + nA' * (132 * w + 3490 + 174)) fun w' =>
        (∀ e : Fin (cf'.nX * 2 ^ cf'.G.L * cf'.G.d), let f := cA' e
          w' (wP' + e.val) = canonRaiseWidth cf m n L hmn hd hL b f ∧
          w' (atlP + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
          w' (atlP + 4 * e.val + 1) = f.1.2.val ∧
          w' (atlP + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
          w' (atlP + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
        ∀ x, 32 ≤ x → x ∉ rpLoopClobs →
          (x < wP' ∨ wP' + nA' ≤ x) → (x < atlP ∨ atlP + 4 * nA' ≤ x) → w' x = wm x := by
  intro cf' cA'; obtain ⟨_, _, hCurL0, _, hgp, hgw, hwh, _, hW⟩ := hS
  have ho300 : 300 ≤ wm dvCurWidths :=
    le_trans h300 (le_trans hgp (le_trans (Nat.le_add_right _ _) hgw))
  have hhp0_300 : 300 ≤ hp0 := le_trans ho300 (le_trans (Nat.le_add_right _ _) hwh)
  have hhp0_wP : hp0 ≤ wP' := le_trans (Nat.le_add_right _ _) hgw'
  have hwP_atl : wP' ≤ atlP := le_trans (Nat.le_add_right _ _) hwa'
  have hwP300 : 300 ≤ wP' := le_trans hhp0_300 hhp0_wP
  have hatl300 : 300 ≤ atlP := le_trans hwP300 hwP_atl
  have hwP_w : wP' < 2 ^ w := lt_of_le_of_lt (le_trans hwP_atl (Nat.le_add_right _ _)) haw'
  let P : ℕ → (ℕ → ℕ) → Prop := fun k w' =>
    (∀ e : Fin (cf'.nX * 2 ^ cf'.G.L * cf'.G.d), e.val < k → let f := cA' e
      w' (wP' + e.val) = canonRaiseWidth cf m n L hmn hd hL b f ∧
      w' (atlP + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
      w' (atlP + 4 * e.val + 1) = f.1.2.val ∧
      w' (atlP + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
      w' (atlP + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
    ∀ x, 32 ≤ x → x ∉ rpLoopClobs →
      (x < wP' ∨ wP' + k ≤ x) → (x < atlP ∨ atlP + 4 * k ≤ x) → w' x = wm x
  refine rp_post (rp_for0 _ (hRaiseTLArcBody_ok m n).2.2 (132 * w + 3490) hP3 P ?_
    ⟨fun _ he => absurd he (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩ ?_)
    fun _ ⟨hA, hFr⟩ => ⟨fun e => hA e (e.isLt.trans_eq hnA'_eq), hFr⟩
  · intro _ wa wb hf ⟨ha, hfr⟩
    have hm : ∀ z, 300 ≤ z → wb z = wa z := fun z hz =>
      (hf z (rp_32 hz) (rp_ne_300 (by decide) hz).symm (rp_ne_300 (by decide) hz).symm).symm
    refine ⟨fun e he => ?_, fun x hx hn' rw' ra =>
      (hf x hx (rp_ne_mem rfl hn') (rp_ne_mem rfl hn')).symm.trans (hfr x hx hn' rw' ra)⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha e he
    exact ⟨(hm _ (rp_ge_add hwP300)).trans a0, (hm _ (rp_ge_add hatl300)).trans a1,
      (hm _ (rp_ge_add (rp_ge_add hatl300))).trans a2,
      (hm _ (rp_ge_add (rp_ge_add hatl300))).trans a3,
      (hm _ (rp_ge_add (rp_ge_add hatl300))).trans a4⟩
  · intro k w0 _ hk ⟨ha, hf⟩ hIk
    let ef : Fin (cf'.nX * 2 ^ cf'.G.L * cf'.G.d) := ⟨k, hk.trans_eq hnA'_eq.symm⟩
    let r := 2 ^ (n - m); let h' : Fin (2 ^ n) := ⟨k % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    let h : Fin cf.G.d := ⟨h'.val / r, by
      rw [hd, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), rp_pow_split hmn]; exact h'.isLt⟩
    let ix : Fin cf.nX := ⟨k / 2 ^ n / 2 ^ L, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr ef.isLt⟩
    let ig : Fin (2 ^ cf.G.L) := ⟨k / 2 ^ n % 2 ^ L, by
      rw [hL]; exact Nat.mod_lt _ (Nat.two_pow_pos L)⟩
    let ig' : Fin (2 ^ L) := ⟨k / 2 ^ n % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩
    obtain ⟨hfeq, _, _, hwid_eq, hc_eq, _⟩ :=
      rp_canonRaise_arc_facts cf m n L hmn hd hL b hd'_pos ef
    dsimp only [ef] at hfeq hwid_eq hc_eq
    have hc_lt : k / r < cf.nX * 2 ^ cf.G.L * cf.G.d := by
      rw [hc_eq]; exact rp_mul_add_lt (rp_mul_add_lt ix.isLt ig.isLt) h.isLt
    have sc := RpSc.of_rng2 hwP300 hatl300 hf
    have hlo : ∀ z, 300 ≤ z → z < wP' → w0 z = wm z := fun z h1 h2 =>
      hf z (rp_32 h1) (rp_not_mem_300 rfl h1) (Or.inl h2) (Or.inl (lt_of_lt_of_le h2 hwP_atl))
    obtain ⟨hg0, hg1, hg2⟩ := hG' ix h'
    let G' := canonRaiseGraph cf m n L hmn hd hL
    let dstY := (cf.eX.symm (G'.dst (cf.eX ix, h'))).val
    let disp := (finVecEquiv L (G'.displ (cf.eX ix, h'))).val
    have hdst_w : dstY * 2 ^ L + (ig'.val ^^^ disp) < 2 ^ w := by
      have h1 : cf.nX * 2 ^ L ≤ nA' :=
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)).trans_eq hnA'_eq
      have h2 : nA' < 2 ^ w := lt_of_le_of_lt
        (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (Nat.le_add_left _ atlP)) haw'
      exact lt_of_lt_of_le (rp_mul_add_lt (Fin.isLt _)
        (Nat.xor_lt_two_pow ig'.isLt (Fin.isLt _))) (le_trans h1 h2.le)
    have hgE_lt : hp0 + 6 * (ix.val * 2 ^ n + h'.val) + 2 < wP' :=
      lt_of_lt_of_le (rp_idx_lt (rp_mul_add_lt ix.isLt h'.isLt) (by decide : 2 < 6)) hgw'
    have hgE300 : 300 ≤ hp0 + 6 * (ix.val * 2 ^ n + h'.val) := rp_ge_add hhp0_300
    have ho_lt : wm dvCurWidths + k / r < wP' :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.add_lt_add_left hc_lt _) hwh) hhp0_wP
    have hw_old : wm (wm dvCurWidths + k / r) =
        b ((cf.eX ix, h), (finVecEquiv cf.G.L).symm ig) := by
      rw [hc_eq, ← Nat.add_assoc]; exact hW ix ig h
    have hwa_k : wP' + k < atlP := lt_of_lt_of_le (Nat.add_lt_add_left hk wP') hwa'
    have haw_k : atlP + 4 * k + 3 < 2 ^ w := lt_trans (rp_idx_lt hk (by decide : 3 < 4)) haw'
    refine rp_post (eval_hRaiseTLArcBody m n L k hp0 (wm dvCurWidths) wP' atlP dstY
      (G'.inSlot (cf.eX ix, h')).val disp _ hn hLw hhp0_300 (lt_trans hgE_lt hwP_w) ho300
      (lt_trans ho_lt hwP_w) hwP300 hwa_k haw_k hdst_w hIk (sc.get (hCurL0.trans hL))
      (sc.get rfl) (sc.get hMR) (sc.get hMN) (sc.get hML) (sc.get hA4) (sc.get hP0) (sc.get hWB)
      ((hlo _ hgE300 (lt_of_le_of_lt (Nat.le_add_right _ 2) hgE_lt)).trans hg0)
      ((hlo _ (rp_ge_add hgE300) (lt_trans (Nat.lt_succ_self _) hgE_lt)).trans hg1)
      ((hlo _ (rp_ge_add hgE300) hgE_lt).trans hg2)
      ((hlo _ (rp_ge_add ho300) ho_lt).trans hw_old)) fun wn ⟨vw, u0, u1, u2, u3, fn⟩ => ?_
    have hsrc_sl := canonRaise_arcSrc_val cf m n L hmn hd hL ef
    have hdst_eq : ((canonPosEquiv cf').symm (cf'.G.arcDst (cA' ef))).val =
        dstY * 2 ^ L + (ig'.val ^^^ disp) := by
      rw [show cA' ef = ((cf.eX ix, h'), (finVecEquiv L).symm ig') from hfeq]
      let dv : Fin L → ZMod 2 := G'.displ (cf.eX ix, h')
      change dstY * 2 ^ L + (finVecEquiv L ((finVecEquiv L).symm ig' + dv)).val =
        dstY * 2 ^ L + (ig'.val ^^^ (finVecEquiv L dv).val)
      rw [finVecEquiv_add, Equiv.apply_symm_apply]
    have hin_eq : (cf'.G.inSlot (cA' ef).1).val = (G'.inSlot (cf.eX ix, h')).val := by
      rw [show cA' ef = ((cf.eX ix, h'), (finVecEquiv L).symm ig') from hfeq]; rfl
    have hwk300 : 300 ≤ wP' + k := rp_ge_add hwP300
    have hak300 : 300 ≤ atlP + 4 * k := rp_ge_add hatl300
    refine ⟨(fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hwk300)
        (Or.inl (lt_of_lt_of_le (by decide) hak300))).trans hIk,
      fn _ (by decide) (rp_nmem rfl) (rp_ne_300 (by decide) hwk300)
        (Or.inl (lt_of_lt_of_le (by decide) hak300)), fun e he => ?_,
      fun x hx hn' rw' ra =>
        (fn x hx (rp_not_mem_sub rfl hn') (by rcases rw' with h1 | h1 <;> omega)
          (by rcases ra with h1 | h1 <;> omega)).trans
          (hf x hx hn' (by rcases rw' with h1 | h1 <;> omega)
            (by rcases ra with h1 | h1 <;> omega))⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
    · obtain ⟨a0, a1, a2, a3, a4⟩ := ha e hlt
      have hkp : ∀ z, 300 ≤ z → z ≠ wP' + k → z < atlP + 4 * k → wn z = w0 z :=
        fun z hz h1 h2 => fn z (rp_32 hz) (rp_not_mem_300 rfl hz) h1 (Or.inl h2)
      have hka : ∀ d < 4, wn (atlP + 4 * e.val + d) = w0 (atlP + 4 * e.val + d) := fun d hd' =>
        hkp _ (rp_ge_add (rp_ge_add hatl300))
          (Nat.ne_of_lt (lt_of_lt_of_le hwa_k
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).symm
          (rp_idx_lt hlt hd')
      exact ⟨(hkp _ (rp_ge_add hwP300) (Nat.ne_of_lt (Nat.add_lt_add_left hlt wP'))
          (lt_of_lt_of_le (lt_trans (Nat.add_lt_add_left hlt wP') hwa_k)
            (Nat.le_add_right _ _))).trans a0,
        (hka 0 (by decide)).trans a1, (hka 1 (by decide)).trans a2,
        (hka 2 (by decide)).trans a3, (hka 3 (by decide)).trans a4⟩
    · have hef : e = ef := Fin.ext heq; subst hef
      exact ⟨vw.trans hwid_eq.symm, u0.trans hsrc_sl.1.symm, u1.trans hsrc_sl.2.symm,
        u2.trans hdst_eq.symm, u3.trans hin_eq.symm⟩

private lemma eval_hRaiseTLFinish {w : ℕ} {E : RpEnv w} {wm : ℕ → ℕ} (d' gP' wP' : ℕ)
    (hA0 : wm dvAux0 = d') (hA4 : wm dvAux4 = gP') (hP0 : wm dvP0 = wP') :
    RpSpec E hRaiseTLFinish wm 150 fun w' =>
      w' dvCurD = d' ∧ w' dvCurGraph = gP' ∧ w' dvCurWidths = wP' ∧
      RpFr wm w' [dvCurD, dvCurGraph, dvCurWidths] := by
  refine rp_cost (show 50 + (50 + 50) ≤ 150 by decide) ?_
  refine rp_bind (rp_a_var hA0) fun w1 ⟨v1, f1⟩ => ?_
  refine rp_bind (rp_a_var (f1.get hA4)) fun w2 ⟨v2, f2⟩ => ?_
  refine rp_post (rp_a_var ((f1.trans f2).get hP0)) fun w3 ⟨v3, f3⟩ =>
    ⟨(f2.trans f3).get v1, f3.get v2, v3, ((f1.trans f2).trans f3).sub⟩

private lemma rp_tl_cost_le (nX nB' nV nA' w : ℕ) (h1 : nX ≤ nA') (h2 : nB' ≤ nA')
    (h3 : nV ≤ nA') :
    (132 * w + 1720) + ((160 + nX * (150 + 174)) + ((160 + nB' * (198 * w + 2690 + 174)) +
      ((160 + nV * (150 + 174)) + ((160 + nA' * (132 * w + 3490 + 174)) + 150)))) ≤
      (nA' + 1) * (350 * w + 7500) := by
  have m1 := Nat.mul_le_mul_right (150 + 174) h1
  have m2 := Nat.mul_le_mul_right (198 * w + 2690 + 174) h2
  have m3 := Nat.mul_le_mul_right (150 + 174) h3
  have ms : nA' * (150 + 174) + nA' * (198 * w + 2690 + 174) + nA' * (150 + 174) +
      nA' * (132 * w + 3490 + 174) ≤ nA' * (350 * w + 7500) := by
    simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Correctness of `hBuildRaiseToLaneParams m n`: given `RaiseGeomMem wm cf b hpLo hp0` with
`wm dvHeap = hp0`, builds the raised `canonRaiseCfg` graph and widths tables (satisfying
`RaiseGeomMem`, matching `SymGraphGeomMem`), `oldVPtr` (`hOldV`), and `arcToLanePtr` (`hATL` for
`Equiv.refl cf'.G.Arc`), updating `dvCurD`, `dvCurGraph`, `dvCurWidths`, `dvWorkA`, `dvWorkB`,
and `dvHeap`. -/
lemma evalMemStmt_hBuildRaiseToLaneParams {w R A u : ℕ} {Dc : ℕ → ℕ} (hw : 9 ≤ w)
    (cf : CanonCfg) (m n L : ℕ) (hmn : m ≤ n) (hd : cf.G.d = 2 ^ m) (hL : cf.G.L = L)
    (b : cf.G.Arc → ℕ) {wm om : ℕ → ℕ} (hwm : ∀ a, wm a < 2 ^ w)
    (hpLo hp0 : ℕ) (h300 : 300 ≤ hpLo) (h2n_w : 2 ^ n < 2 ^ w) (h2L_w : 2 ^ L < 2 ^ w)
    (hS : RaiseGeomMem wm cf b hpLo hp0) (hHp : wm dvHeap = hp0)
    (hEnd : hp0 + raiseToLaneParamsHeapSz cf.nX (cf.nX * 2 ^ cf.G.L) n < 2 ^ w)
    {rem : ℕ} (hrem : raiseToLaneParamsCost (cf.nX * 2 ^ cf.G.L) n w ≤ rem) :
    let cf' := canonRaiseCfg cf m n L hmn hd hL
    let b' := canonRaiseWidth cf m n L hmn hd hL b
    let hd'_pos : 0 < cf'.G.d := Nat.two_pow_pos n
    let numV := cf.nX * 2 ^ cf.G.L
    let numA' := cf'.nX * 2 ^ cf'.G.L * cf'.G.d
    let cV := canonPosEquiv cf
    let cA' := canonArcEquiv cf' hd'_pos
    ∃ wm' rem',
      evalMemStmt w R A u Dc (hBuildRaiseToLaneParams m n) wm om rem = some (wm', om, rem') ∧
      rem - raiseToLaneParamsCost numV n w ≤ rem' ∧ (∀ a, wm' a < 2 ^ w) ∧
      wm' dvCurNX = cf.nX ∧ wm' dvCurD = 2 ^ n ∧ wm' dvCurL = L ∧ wm' dvCurNumPos = numV ∧
      wm' dvCurGraph = hp0 ∧ wm' dvCurWidths = hp0 + 6 * (cf.nX * 2 ^ n) ∧
      wm' dvHeap = hp0 + raiseToLaneParamsHeapSz cf.nX numV n ∧
      RaiseGeomMem wm' cf' b' hpLo (wm' dvHeap) ∧
      300 ≤ wm' dvWorkA ∧ wm' dvWorkA + cf'.G.numPos ≤ wm' dvHeap ∧
      300 ≤ wm' dvWorkB ∧ wm' dvWorkB + 4 * numA' ≤ wm' dvHeap ∧
      (∀ k : Fin (cf'.nX * 2 ^ cf'.G.L),
        wm' (wm' dvWorkA + k.val) =
          (cV.symm ((canonRaisePosEquiv cf m n L hmn hd hL).symm (canonPosEquiv cf' k))).val) ∧
      (∀ e : Fin numA', let f := (Equiv.refl cf'.G.Arc) (cA' e)
        wm' (wm' dvWorkB + 4 * e.val) = ((canonPosEquiv cf').symm (cf'.G.arcSrc f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 1) = f.1.2.val ∧
        wm' (wm' dvWorkB + 4 * e.val + 2) = ((canonPosEquiv cf').symm (cf'.G.arcDst f)).val ∧
        wm' (wm' dvWorkB + 4 * e.val + 3) = (cf'.G.inSlot f.1).val) ∧
      (∀ x, 32 ≤ x → x ∉ raiseToLaneParamsClobs →
        (x < hp0 ∨ wm' dvHeap ≤ x) → wm' x = wm x) := by
  intro cf' b' hd'_pos numV numA' cV cA'
  let E : RpEnv w := ⟨R, A, u, Dc, om, hw⟩
  have hn := rp_lt_of_two_pow_lt h2n_w; have hLw := rp_lt_of_two_pow_lt h2L_w
  have hlo_hp0 : hpLo ≤ hp0 := le_trans hS.2.2.2.2.1
    (le_trans (le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.1)
      (le_trans (Nat.le_add_right _ _) hS.2.2.2.2.2.2.1))
  have hhp0_300 : 300 ≤ hp0 := le_trans h300 hlo_hp0
  set nB' := cf.nX * 2 ^ n; set nA' := numV * 2 ^ n
  set wP' := hp0 + 6 * nB'; set ovP := wP' + nA'; set atlP := ovP + numV
  set hp' := hp0 + raiseToLaneParamsHeapSz cf.nX numV n
  have hhp'_eq : hp' = atlP + 4 * nA' := (rp_tl_layout hEnd).2.2.2.2.2.2.symm
  have h0w : hp0 ≤ wP' := Nat.le_add_right _ _; have hwo : wP' ≤ ovP := Nat.le_add_right _ _
  have hoa : ovP ≤ atlP := Nat.le_add_right _ _
  have hah : atlP ≤ hp' := hhp'_eq ▸ Nat.le_add_right _ _
  have hwP300 : 300 ≤ wP' := le_trans hhp0_300 h0w; have hov300 : 300 ≤ ovP := le_trans hwP300 hwo
  have hatl300 : 300 ≤ atlP := le_trans hov300 hoa
  have hnV'_eq : cf'.nX * 2 ^ cf'.G.L = numV := by
    change cf.nX * 2 ^ L = cf.nX * 2 ^ cf.G.L; rw [hL]
  have hnA'_eq : numA' = nA' := by
    change cf'.nX * 2 ^ cf'.G.L * 2 ^ n = numV * 2 ^ n; rw [hnV'_eq]
  have hnX_le_V : cf.nX ≤ numV := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnV_le_A : numV ≤ nA' := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnX_le_A : cf.nX ≤ nA' := le_trans hnX_le_V hnV_le_A
  have hcnt_le_ov : wP' + cf.nX ≤ ovP := Nat.add_le_add_left hnX_le_A wP'
  have hcnt_w := lt_of_le_of_lt (le_trans hcnt_le_ov (le_trans hoa hah)) hEnd
  have hatl_w : atlP < 2 ^ w := lt_of_le_of_lt hah hEnd
  refine (rp_cost (E := E) (rp_tl_cost_le cf.nX nB' numV nA' w hnX_le_A
    (Nat.mul_le_mul_right _ hnX_le_V) hnV_le_A) ?_) hwm rem hrem
  refine rp_bind (eval_hRaiseTLSetup m n L cf.nX numV hp0 hn hLw hS.1 (hS.2.2.1.trans hL)
    hS.2.2.2.1 hHp hEnd) fun w1 ⟨h1_a0, h1_a1, h1_a2, h1_a3, h1_p1, h1_p3,
      h1_a4, h1_p0, h1_wa, h1_wb, h1_hp, f1⟩ => ?_
  have hS1 := f1.sc.geom hS fun x hlo _ => f1.mem (le_trans h300 hlo)
  refine rp_bind (rp_for_store1 (eC 0) (fun _ => 0) h1_p0 hS1.1 hwP300 fun k _ _ hk hp' hIk =>
    rp_s_addv_c 0 hp' hIk (lt_trans (Nat.add_lt_add_left hk wP') hcnt_w) (Nat.two_pow_pos w))
    fun w2 ⟨hZero, f2⟩ => ?_
  have s2 := RpSc.of_rng hwP300 f2
  have hS2 := s2.geom hS1 fun x hlo hhi =>
    have hx := le_trans h300 hlo
    f2 x (rp_32 hx) (rp_not_mem_300 rfl hx) (Or.inl (lt_of_lt_of_le hhi h0w))
  refine rp_bind (eval_hRaiseTLGraphLoop cf m n L hmn hd hL b hpLo hp0 hn h2n_w h300 hS2 hcnt_w
    (s2.get h1_p1) (s2.get h1_a2) (s2.get h1_a4) (s2.get h1_p0) hZero) fun w3 ⟨hG3, f3⟩ => ?_
  have s23 := RpSc.of_rng hhp0_300 f3; have s3 : RpSc w1 w3 rpLoopClobs := (s2.trans s23).sub
  refine rp_bind (rp_for_store1 (eV dvI) (fun k => k) (s3.get h1_wa) (s3.get hS1.2.2.2.1) hov300
    fun k _ _ hk hp' hIk =>
      rp_s_addv_v hp' hIk (lt_trans (Nat.add_lt_add_left hk ovP) hatl_w) hIk)
    fun w4 ⟨hOV4, f4⟩ => ?_
  have s34 := RpSc.of_rng hov300 f4; have s4 : RpSc w1 w4 rpLoopClobs := (s3.trans s34).sub
  have hS4 := (s23.trans s34).geom hS2 fun x hlo hhi =>
    have hx := le_trans h300 hlo
    (f4 x (rp_32 hx) (rp_not_mem_300 rfl hx)
      (Or.inl (lt_of_lt_of_le hhi (le_trans h0w hwo)))).trans
      (f3 x (rp_32 hx) (rp_not_mem_300 rfl hx) (Or.inl hhi))
  have h4_3_g : ∀ z, 300 ≤ z → z < wP' → w4 z = w3 z := fun z h1 h2 =>
    f4 z (rp_32 h1) (rp_not_mem_300 rfl h1) (Or.inl (lt_of_lt_of_le h2 hwo))
  refine rp_bind (eval_hRaiseTLArcLoop cf m n L hmn hd hL b hd'_pos hpLo hp0 wP' atlP nA'
    hn hLw h300 hS4 hnA'_eq le_rfl hoa (hhp'_eq ▸ hEnd)
    (fun ix h' => by
      have hlt := rp_mul_add_lt ix.isLt h'.isLt; obtain ⟨g0, g1, g2, _, _, _⟩ := hG3 ix h'
      have hz := rp_ge_add (b := 6 * (ix.val * 2 ^ n + h'.val)) hhp0_300
      exact ⟨(h4_3_g _ hz (rp_idx_lt hlt (by decide : 0 < 6))).trans g0,
        (h4_3_g _ (rp_ge_add hz) (rp_idx_lt hlt (by decide : 1 < 6))).trans g1,
        (h4_3_g _ (rp_ge_add hz) (rp_idx_lt hlt (by decide : 2 < 6))).trans g2⟩)
    (s4.get h1_p3) (s4.get h1_a1) (s4.get h1_a2) (s4.get h1_a3) (s4.get h1_a4)
    (s4.get h1_p0) (s4.get h1_wb)) fun w5 ⟨hA5, f5⟩ => ?_
  have s5 : RpSc w1 w5 rpLoopClobs := (s4.trans (RpSc.of_rng2 hwP300 hatl300 f5)).sub
  refine rp_post (eval_hRaiseTLFinish (2 ^ n) hp0 wP' (s5.get h1_a0) (s5.get h1_a4)
    (s5.get h1_p0)) fun w6 ⟨h6_d, h6_g, h6_w, f6⟩ => ?_
  have s6 := s5.trans f6.sc
  have h6_nx : w6 dvCurNX = cf.nX := s6.get hS1.1
  have h6_l : w6 dvCurL = L := (s6.get hS1.2.2.1).trans hL
  have h6_np : w6 dvCurNumPos = numV := s6.get hS1.2.2.2.1
  have h6_wa : w6 dvWorkA = ovP := s6.get h1_wa; have h6_wb : w6 dvWorkB = atlP := s6.get h1_wb
  have h6_hp : w6 dvHeap = hp' := s6.get h1_hp
  have hS' : RaiseGeomMem w6 cf' b' hpLo (w6 dvHeap) := by
    dsimp only [RaiseGeomMem]; rw [h6_g, h6_w, h6_hp]
    refine ⟨h6_nx, h6_d, h6_l, h6_np.trans hnV'_eq.symm, hlo_hp0, le_rfl,
      (by change wP' + numA' ≤ hp'; rw [hnA'_eq]; exact le_trans hoa hah),
      fun ix h' => ?_, fun ix ig' h' => ?_⟩
    · have hlt : ix.val * 2 ^ n + h'.val < nB' := rp_mul_add_lt ix.isLt h'.isLt
      have hkg : ∀ d < 6, w6 (hp0 + 6 * (ix.val * 2 ^ n + h'.val) + d) =
          w3 (hp0 + 6 * (ix.val * 2 ^ n + h'.val) + d) := fun d hd' => by
        have hz : 300 ≤ hp0 + 6 * (ix.val * 2 ^ n + h'.val) + d :=
          rp_ge_add (rp_ge_add hhp0_300)
        have hzw : hp0 + 6 * (ix.val * 2 ^ n + h'.val) + d < wP' := rp_idx_lt hlt hd'
        exact (f6.mem hz).trans ((f5 _ (rp_32 hz) (rp_not_mem_300 rfl hz)
          (Or.inl hzw) (Or.inl (lt_of_lt_of_le hzw (le_trans hwo hoa)))).trans (h4_3_g _ hz hzw))
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG3 ix h'
      exact ⟨(hkg 0 (by decide)).trans g0, (hkg 1 (by decide)).trans g1,
        (hkg 2 (by decide)).trans g2, (hkg 3 (by decide)).trans g3,
        (hkg 4 (by decide)).trans g4, (hkg 5 (by decide)).trans g5⟩
    · let ef : Fin numA' := ⟨(ix.val * 2 ^ L + ig'.val) * 2 ^ n + h'.val,
        rp_mul_add_lt (rp_mul_add_lt ix.isLt ig'.isLt) h'.isLt⟩
      have hw5' := (hA5 ef).1
      rw [show cA' ef = ((cf.eX ix, h'), (finVecEquiv L).symm ig') from
        canonArcEquiv_apply cf' hd'_pos ix ig' h'] at hw5'
      change w6 (wP' + (ix.val * 2 ^ L + ig'.val) * 2 ^ n + h'.val) = _
      rw [Nat.add_assoc]; exact (f6.mem (rp_ge_add hwP300)).trans hw5'
  have hov_end : w6 dvWorkA + cf'.G.numPos ≤ w6 dvHeap := by
    rw [h6_wa, h6_hp, canonCfg_numPos, hnV'_eq]; exact hah
  have hatl_end : w6 dvWorkB + 4 * numA' ≤ w6 dvHeap := by rw [h6_wb, h6_hp, hnA'_eq, hhp'_eq]
  refine ⟨h6_nx, h6_d, h6_l, h6_np, h6_g, h6_w, h6_hp, hS', h6_wa ▸ hov300, hov_end,
    h6_wb ▸ hatl300, hatl_end, fun k => ?_, fun e => ?_, fun x hx hn' hrg => ?_⟩
  · have hk : k.val < numV := k.isLt.trans_eq hnV'_eq
    have hz : 300 ≤ ovP + k.val := rp_ge_add hov300
    rw [h6_wa, f6.mem hz, f5 _ (rp_32 hz) (rp_not_mem_300 rfl hz)
      (Or.inr (Nat.le_add_right ovP k.val)) (Or.inl (Nat.add_lt_add_left hk ovP)), hOV4 k.val hk]
    exact (canonRaise_oldV_val cf m n L hmn hd hL k).symm
  · obtain ⟨_, a0, a1, a2, a3⟩ := hA5 e; dsimp only; rw [h6_wb]
    have hz := rp_ge_add (b := 4 * e.val) hatl300
    exact ⟨(f6.mem hz).trans a0, (f6.mem (rp_ge_add hz)).trans a1,
      (f6.mem (rp_ge_add hz)).trans a2, (f6.mem (rp_ge_add hz)).trans a3⟩
  · rw [h6_hp] at hrg
    have hoh := le_trans hoa hah; have hcnt_h := le_trans hcnt_le_ov hoh
    exact (f6.sub rfl x hx hn').trans
      ((f5 x hx (rp_not_mem_sub rfl hn') (rp_rng_mono h0w hoh hrg)
        (rp_rng_mono (le_trans h0w (le_trans hwo hoa)) hhp'_eq.ge hrg)).trans
      ((f4 x hx (rp_not_mem_sub rfl hn') (rp_rng_mono (le_trans h0w hwo) hah hrg)).trans
      ((f3 x hx (rp_not_mem_sub rfl hn') (rp_rng_mono le_rfl hcnt_h hrg)).trans
      ((f2 x hx (rp_not_mem_sub rfl hn') (rp_rng_mono h0w hcnt_h hrg)).trans
        (f1.sub rfl x hx hn')))))

end MemStmtDiag

end Superlinear.CompressionBridge
