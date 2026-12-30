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

public import Superlinear.CompressionBridge.SymbolicQkEvaluatorBase

/-!
# Compact Symbolic Program Combinators: Slice Maps and AND-Concatenation (`compression.md §8`)

* `Slice`, `SliceMap`: piecewise-contiguous wire maps (lists of `(srcOff, dstOff, len)`).
* `SliceMap.runs`: greedy split of a repetition range `[0, count)` into runs on which every strided
  argument stays inside one slice; `SymOp.remap μ` re-offsets each run.
* Op-count bound `(op.remap μ).length ≤ 1 + op.argsLen * μ.length` (potential argument).
* Semantics (AND-type repetitions): if `new[μ i] = old[i]` on the old wire range, the AND of the
  remapped pieces equals the original repetition (`SliceMap.remap_runs_eval`,
  `SymOp.remap_repeatBlock_all`).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-! ### Slice maps -/

/-- The slice `[srcOff, srcOff + len) ↦ [dstOff, dstOff + len)`. -/
structure Slice where
  srcOff : ℕ
  dstOff : ℕ
  len : ℕ
  deriving DecidableEq, Repr

/-- `i` lies in the source interval of `s`. -/
def Slice.Mem (s : Slice) (i : ℕ) : Prop := s.srcOff ≤ i ∧ i < s.srcOff + s.len

instance (s : Slice) (i : ℕ) : Decidable (s.Mem i) := inferInstanceAs (Decidable (_ ∧ _))

/-- A piecewise-contiguous wire map: a list of slices, applied through the first slice whose
source interval contains the index. -/
abbrev SliceMap : Type := List Slice

namespace SliceMap

/-- The first slice containing `i`. -/
def find (μ : SliceMap) (i : ℕ) : Option Slice := μ.find? fun s => decide (s.Mem i)

/-- Image of a wire index (`0` outside every slice). -/
def apply (μ : SliceMap) (i : ℕ) : ℕ :=
  match μ.find i with
  | some s => s.dstOff + (i - s.srcOff)
  | none => 0

/-- Source intervals are pairwise disjoint. -/
def Disjoint (μ : SliceMap) : Prop := μ.Pairwise fun s s' => ∀ i, s.Mem i → ¬ s'.Mem i

/-- Every index `< n` lies in some source interval. -/
def Covers (μ : SliceMap) (n : ℕ) : Prop := ∀ i < n, ∃ s ∈ μ, s.Mem i

/-- All target intervals lie below `M`. -/
def DstLe (μ : SliceMap) (M : ℕ) : Prop := ∀ s ∈ μ, s.dstOff + s.len ≤ M

/-- Validity of a slice map from `[0, n)` into `[0, M)`. -/
def Valid (μ : SliceMap) (n M : ℕ) : Prop := μ.Disjoint ∧ μ.Covers n ∧ μ.DstLe M

/-- Inputs mapped by `μin`, the hidden block `[numIn, numIn + numHid)` shifted to `hidDst`. -/
def withHid (μin : SliceMap) (numIn numHid hidDst : ℕ) : SliceMap :=
  μin ++ [⟨numIn, hidDst, numHid⟩]

theorem find_mem {μ : SliceMap} {i : ℕ} {s : Slice} (h : μ.find i = some s) :
    s ∈ μ ∧ s.Mem i := by
  unfold find at h
  have h2 := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using h2⟩

theorem find_eq_of_mem {μ : SliceMap} (hμ : μ.Disjoint) {s : Slice} (hs : s ∈ μ) {i : ℕ}
    (hi : s.Mem i) : μ.find i = some s := by
  induction μ with
  | nil => simp at hs
  | cons s₀ μ ih =>
    rw [Disjoint, List.pairwise_cons] at hμ
    unfold find
    by_cases h0 : s₀.Mem i
    · rw [List.find?_cons_of_pos (p := fun s => decide (s.Mem i)) (a := s₀) (decide_eq_true h0)]
      rcases List.mem_cons.1 hs with rfl | hs'
      · rfl
      · exact absurd hi (hμ.1 s hs' i h0)
    · rw [List.find?_cons_of_neg (p := fun s => decide (s.Mem i)) (a := s₀) (by simpa using h0)]
      rcases List.mem_cons.1 hs with rfl | hs'
      · exact absurd hi h0
      · exact ih hμ.2 hs'

theorem apply_of_mem {μ : SliceMap} (hμ : μ.Disjoint) {s : Slice} (hs : s ∈ μ) {i : ℕ}
    (hi : s.Mem i) : μ.apply i = s.dstOff + (i - s.srcOff) := by
  simp only [apply, find_eq_of_mem hμ hs hi]

/-- A block `[o, o + L)` inside one slice is mapped contiguously. -/
theorem apply_add_of_sub {μ : SliceMap} (hμ : μ.Disjoint) {s : Slice} (hs : s ∈ μ) {o L : ℕ}
    (hsub : s.srcOff ≤ o ∧ o + L ≤ s.srcOff + s.len) {j : ℕ} (hj : j < L) :
    μ.apply (o + j) = μ.apply o + j := by
  rw [apply_of_mem hμ hs (i := o + j) ⟨by omega, by omega⟩,
    apply_of_mem hμ hs (i := o) ⟨hsub.1, by omega⟩]
  omega

/-! ### Run decomposition of a repetition range -/

/-- Number of steps the progression `p, p + d, …` stays inside the slice containing `p`
(`m` if this is unbounded or `p` lies in no slice). -/
def stay (μ : SliceMap) (m p d : ℕ) : ℕ :=
  match μ.find p with
  | some s => if d = 0 then m else (s.srcOff + s.len - p + d - 1) / d
  | none => m

/-- Length (capped at `m`) of the run starting at repetition `r0` on which every strided
argument stays inside one slice. -/
def runLen (μ : SliceMap) (args : List (ℕ × ℕ)) (r0 m : ℕ) : ℕ :=
  args.foldl (fun L a => min L (μ.stay m (a.1 + r0 * a.2) a.2)) m

/-- Greedy split of the repetitions `[r0, r0 + m)` into runs `(start, length)`. -/
def runs (μ : SliceMap) (args : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, r0, m =>
    if m = 0 then [] else
      (r0, max 1 (μ.runLen args r0 m)) ::
        μ.runs args fuel (r0 + max 1 (μ.runLen args r0 m)) (m - max 1 (μ.runLen args r0 m))

/-- Arguments of the run starting at `r0` of length `L` (stride dropped for single steps). -/
def remapArgs (μ : SliceMap) (args : List (ℕ × ℕ)) (r0 L : ℕ) : List (ℕ × ℕ) :=
  args.map fun a => (μ.apply (a.1 + r0 * a.2), if L ≤ 1 then 0 else a.2)

end SliceMap

/-- Remap a `SymOp` along a slice map: split its repetitions into runs and re-offset each run
(the `s1Repeat` selector is re-offset as a block). -/
def SymOp.remap (μ : SliceMap) : SymOp → List SymOp
  | .repeatBlock count isXor cktIdx args =>
    (μ.runs args count 0 count).map fun pc =>
      .repeatBlock pc.2 isXor cktIdx (μ.remapArgs args pc.1 pc.2)
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    (μ.runs argSpecs qRep 0 qRep).map fun pc =>
      .s1Repeat trieRoot (μ.apply selOff) selLen pc.2 (μ.remapArgs argSpecs pc.1 pc.2)

/-! ### `foldl min` helpers -/

theorem foldl_min_le_init {α : Type} (h : α → ℕ) : ∀ (l : List α) (init : ℕ),
    l.foldl (fun L a => min L (h a)) init ≤ init
  | [], _ => le_rfl
  | _ :: l, _ => (foldl_min_le_init h l _).trans (min_le_left _ _)

theorem foldl_min_le {α : Type} (h : α → ℕ) : ∀ (l : List α) (init : ℕ) (a : α), a ∈ l →
    l.foldl (fun L a => min L (h a)) init ≤ h a
  | [], _, _, ha => by simp at ha
  | b :: l, init, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact (foldl_min_le_init h l _).trans (min_le_right _ _)
    · exact foldl_min_le h l _ a ha'

theorem foldl_min_cases {α : Type} (h : α → ℕ) : ∀ (l : List α) (init : ℕ),
    l.foldl (fun L a => min L (h a)) init = init ∨
      ∃ a ∈ l, l.foldl (fun L a => min L (h a)) init = h a
  | [], _ => Or.inl rfl
  | b :: l, init => by
    rcases foldl_min_cases h l (min init (h b)) with e | ⟨a, ha, e⟩
    · rcases min_choice init (h b) with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr ⟨b, List.mem_cons_self .., e.trans e'⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, e⟩

namespace SliceMap

theorem runLen_le (μ : SliceMap) (args : List (ℕ × ℕ)) (r0 m : ℕ) : μ.runLen args r0 m ≤ m :=
  foldl_min_le_init _ _ _

theorem runLen_le_stay (μ : SliceMap) (args : List (ℕ × ℕ)) (r0 m : ℕ) (a : ℕ × ℕ)
    (ha : a ∈ args) : μ.runLen args r0 m ≤ μ.stay m (a.1 + r0 * a.2) a.2 :=
  foldl_min_le (fun b : ℕ × ℕ => μ.stay m (b.1 + r0 * b.2) b.2) args m a ha

/-- Inside the run, a strided position moves with its slice. -/
theorem apply_add_mul {μ : SliceMap} (hμ : μ.Disjoint) {n : ℕ} (hcov : μ.Covers n)
    {m p d r : ℕ} (hp : p < n) (hr : r = 0 ∨ r < μ.stay m p d) :
    μ.apply (p + r * d) = μ.apply p + r * d := by
  rcases hr with rfl | hr
  · simp
  obtain ⟨s, hs, hps⟩ := hcov p hp
  have hf := find_eq_of_mem hμ hs hps
  by_cases hd : d = 0
  · subst hd
    simp
  · simp only [stay, hf, if_neg hd] at hr
    have h1 := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).1 (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h1
    have h2 := hps.1
    have h3 := hps.2
    rw [apply_of_mem hμ hs (i := p + r * d) ⟨by omega, by omega⟩, apply_of_mem hμ hs hps]
    omega

end SliceMap

/-! ### AND over a range -/

/-- `f 0 && f 1 && … && f (n - 1)`. -/
def andRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => andRange f n && f n

theorem andRange_add (f : ℕ → Bool) (a : ℕ) : ∀ b,
    andRange f (a + b) = (andRange f a && andRange (fun r => f (a + r)) b)
  | 0 => by simp [andRange]
  | b + 1 => by
    rw [← Nat.add_assoc, andRange, andRange, andRange_add f a b, Bool.and_assoc]

theorem andRange_congr {f g : ℕ → Bool} : ∀ {n : ℕ}, (∀ r < n, f r = g r) →
    andRange f n = andRange g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [andRange, andRange, andRange_congr fun r hr => h r (by omega), h n (by omega)]

theorem foldl_and_range (f : ℕ → Bool) : ∀ (n : ℕ) (b : Bool),
    (List.range n).foldl (fun acc r => acc && f r) b = (b && andRange f n)
  | 0, b => by simp [andRange]
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, foldl_and_range f n b, andRange]
    simp [Bool.and_assoc]

namespace SliceMap

/-- The AND over the runs of `[r0, r0 + m)` is the AND over the whole range, provided each run's
value is the AND over its repetitions. -/
theorem runs_all (μ : SliceMap) (args : List (ℕ × ℕ)) (F : ℕ → Bool) (G : ℕ → ℕ → Bool) (B : ℕ)
    (hG : ∀ r0 L m, r0 + m ≤ B → 1 ≤ L → L ≤ m → L ≤ max 1 (μ.runLen args r0 m) →
      G r0 L = andRange (fun r => F (r0 + r)) L) :
    ∀ fuel r0 m, m ≤ fuel → r0 + m ≤ B →
      (μ.runs args fuel r0 m).all (fun pc => G pc.1 pc.2) = andRange (fun r => F (r0 + r)) m
  | 0, r0, m, hm, _ => by
    obtain rfl : m = 0 := by omega
    rfl
  | fuel + 1, r0, m, hm, hB => by
    by_cases h0 : m = 0
    · subst h0
      simp [runs, andRange]
    · have hL : max 1 (μ.runLen args r0 m) ≤ m := max_le (by omega) (runLen_le μ args r0 m)
      rw [runs, if_neg h0, List.all_cons, hG r0 _ m hB (le_max_left _ _) hL le_rfl,
        runs_all μ args F G B hG fuel _ _ (by omega) (by omega)]
      have hm' : m = max 1 (μ.runLen args r0 m) + (m - max 1 (μ.runLen args r0 m)) := by omega
      conv_rhs => rw [hm']
      rw [andRange_add]
      simp only [Nat.add_assoc]

end SliceMap

/-! ### AND-type repetitions -/

/-- One repetition of library circuit `c` (the body of `evalRepeat`). -/
def repBit (c : TermCircuit) (w : List Bool) (args : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  c.eval (fun j => w.getD ((args.getD j.val (0, 0)).1 + r * (args.getD j.val (0, 0)).2) false)
    (fun _ => false)

theorem evalRepeat_and (lib : List TermCircuit) (w : List Bool) (count k : ℕ)
    (args : List (ℕ × ℕ)) (c : TermCircuit) (hc : lib[k]? = some c) :
    evalRepeat lib w count false k args = andRange (repBit c w args) count := by
  unfold evalRepeat
  rw [hc]
  exact (foldl_and_range (repBit c w args) count true).trans (Bool.true_and _)

theorem evalRepeat_none (lib : List TermCircuit) (w : List Bool) (count k : ℕ)
    (args : List (ℕ × ℕ)) (hc : lib[k]? = none) : evalRepeat lib w count false k args = true := by
  unfold evalRepeat
  rw [hc]
  rfl

namespace SliceMap

theorem piece_eval (μ : SliceMap) (hμ : μ.Disjoint) {n : ℕ} (hcov : μ.Covers n)
    {old new : List Bool} (hw : ∀ i < n, new.getD (μ.apply i) false = old.getD i false)
    (c : TermCircuit) (args : List (ℕ × ℕ)) (hlen : args.length = c.numIn) (count : ℕ)
    (hargs : ∀ a ∈ args, ∀ r < count, a.1 + r * a.2 < n)
    (r0 L m : ℕ) (hB : r0 + m ≤ count) (hLm : L ≤ m) (hLr : L ≤ max 1 (μ.runLen args r0 m)) :
    andRange (repBit c new (μ.remapArgs args r0 L)) L =
      andRange (fun r => repBit c old args (r0 + r)) L := by
  refine andRange_congr fun r hr => ?_
  unfold repBit
  congr 1
  funext j
  have hj : (j : ℕ) < args.length := by rw [hlen]; exact j.isLt
  have hj' : (j : ℕ) < (μ.remapArgs args r0 L).length := by
    unfold remapArgs
    rw [List.length_map]
    exact hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [remapArgs, List.getElem_map]
  have ha : args[(j : ℕ)] ∈ args := List.getElem_mem hj
  generalize args[(j : ℕ)] = a at ha ⊢
  by_cases hL : L ≤ 1
  · obtain rfl : r = 0 := by omega
    rw [if_pos hL, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact hw _ (hargs a ha r0 (by omega))
  · rw [if_neg hL]
    have hr' : r = 0 ∨ r < μ.stay m (a.1 + r0 * a.2) a.2 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact Or.inl h
      · right
        have hst := runLen_le_stay μ args r0 m a ha
        rcases le_total (μ.runLen args r0 m) 1 with h1 | h1
        · rw [max_eq_left h1] at hLr
          omega
        · rw [max_eq_right h1] at hLr
          omega
    have key := apply_add_mul hμ hcov (hargs a ha r0 (by omega)) hr'
    have hpos : a.1 + r0 * a.2 + r * a.2 = a.1 + (r0 + r) * a.2 := by
      rw [Nat.add_mul]
      omega
    rw [← key, hpos]
    exact hw _ (hargs a ha (r0 + r) (by omega))

/-- AND of the remapped runs of an AND-type repetition equals the original repetition. -/
theorem remap_runs_eval (μ : SliceMap) (hμ : μ.Disjoint) {n : ℕ} (hcov : μ.Covers n)
    {old new : List Bool} (hw : ∀ i < n, new.getD (μ.apply i) false = old.getD i false)
    (lib : List TermCircuit) (k : ℕ) (args : List (ℕ × ℕ)) (count : ℕ)
    (hlen : ∀ c, lib[k]? = some c → args.length = c.numIn)
    (hargs : ∀ a ∈ args, ∀ r < count, a.1 + r * a.2 < n) :
    (μ.runs args count 0 count).all
        (fun pc => evalRepeat lib new pc.2 false k (μ.remapArgs args pc.1 pc.2)) =
      evalRepeat lib old count false k args := by
  cases hc : lib[k]? with
  | none =>
    rw [evalRepeat_none lib old count k args hc, List.all_eq_true]
    intro pc _
    exact evalRepeat_none lib new _ k _ hc
  | some c =>
    rw [evalRepeat_and lib old count k args c hc]
    have hG : ∀ r0 L m, r0 + m ≤ count → 1 ≤ L → L ≤ m → L ≤ max 1 (μ.runLen args r0 m) →
        evalRepeat lib new L false k (μ.remapArgs args r0 L) =
          andRange (fun r => repBit c old args (r0 + r)) L := by
      intro r0 L m hB _ hLm hLr
      rw [evalRepeat_and lib new L k _ c hc]
      exact piece_eval μ hμ hcov hw c args (hlen c hc) count hargs r0 L m hB hLm hLr
    have h := runs_all μ args (repBit c old args)
      (fun r0 L => evalRepeat lib new L false k (μ.remapArgs args r0 L)) count hG count 0 count
      le_rfl (by omega)
    simp only [Nat.zero_add] at h
    exact h

end SliceMap

theorem SymOp.remap_repeatBlock_all (μ : SliceMap) (hμ : μ.Disjoint) {n : ℕ}
    (hcov : μ.Covers n) {old new : List Bool}
    (hw : ∀ i < n, new.getD (μ.apply i) false = old.getD i false)
    (lib : List TermCircuit) (trie : List PrefixTrieNode) (count k : ℕ) (args : List (ℕ × ℕ))
    (hlen : ∀ c, lib[k]? = some c → args.length = c.numIn)
    (hargs : ∀ a ∈ args, ∀ r < count, a.1 + r * a.2 < n) :
    ((SymOp.repeatBlock count false k args).remap μ).all (fun op => op.eval lib trie new) =
      (SymOp.repeatBlock count false k args).eval lib trie old := by
  simp only [SymOp.remap, List.all_map, Function.comp_def, SymOp.eval]
  exact SliceMap.remap_runs_eval μ hμ hcov hw lib k args count hlen hargs

/-! ### Op-count bound -/

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_map_lt {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a)
    (a₀ : α) (ha₀ : a₀ ∈ l) (h₀ : f a₀ < g a₀) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at ha₀
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha₀ with rfl | ha'
    · exact Nat.add_lt_add_of_lt_of_le h₀
        (sum_map_le l f g fun b hb => h b (List.mem_cons_of_mem _ hb))
    · exact Nat.add_lt_add_of_le_of_lt (h a (List.mem_cons_self ..))
        (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) ha')

theorem countP_lt {α : Type} (p q : α → Bool) : ∀ (l : List α),
    (∀ x ∈ l, p x = true → q x = true) → ∀ x₀ ∈ l, q x₀ = true → p x₀ = false →
      l.countP p < l.countP q
  | [], _, x₀, hx, _, _ => by simp at hx
  | a :: l, h, x₀, hx, hq, hp => by
    rw [List.countP_cons, List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun x hx hpx => h x (List.mem_cons_of_mem _ hx) hpx
    rcases List.mem_cons.1 hx with rfl | hx'
    · rw [if_pos hq, if_neg (by rw [hp]; exact Bool.false_ne_true)]
      omega
    · have := countP_lt p q l (fun x hx => h x (List.mem_cons_of_mem _ hx)) x₀ hx' hq hp
      have h2 : (if p a = true then 1 else 0) ≤ (if q a = true then 1 else 0) := by
        by_cases hpa : p a = true
        · rw [if_pos hpa, if_pos (h a (List.mem_cons_self ..) hpa)]
        · rw [if_neg hpa]
          exact Nat.zero_le _
      omega

namespace SliceMap

/-- Potential: number of (argument, slice) pairs whose slice end is still ahead. -/
def pot (μ : SliceMap) (args : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  (args.map fun a => μ.countP fun s => decide (a.1 + r * a.2 < s.srcOff + s.len)).sum

theorem pot_le (μ : SliceMap) (args : List (ℕ × ℕ)) (r : ℕ) :
    μ.pot args r ≤ args.length * μ.length := by
  unfold pot
  induction args with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := List.countP_le_length (p := fun s => decide (a.1 + r * a.2 < s.srcOff + s.len))
      (l := μ)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem pot_lt_of_cut (μ : SliceMap) (args : List (ℕ × ℕ)) {r r' : ℕ} (hrr : r ≤ r')
    (a : ℕ × ℕ) (ha : a ∈ args) (s : Slice) (hs : s ∈ μ)
    (h1 : a.1 + r * a.2 < s.srcOff + s.len) (h2 : s.srcOff + s.len ≤ a.1 + r' * a.2) :
    μ.pot args r' < μ.pot args r := by
  have hmono : ∀ b : ℕ × ℕ, ∀ t : Slice,
      decide (b.1 + r' * b.2 < t.srcOff + t.len) = true →
        decide (b.1 + r * b.2 < t.srcOff + t.len) = true := by
    intro b t ht
    simp only [decide_eq_true_eq] at ht ⊢
    have := Nat.mul_le_mul_right b.2 hrr
    omega
  refine sum_map_lt args _ _ (fun b _ => List.countP_mono_left fun t _ ht => hmono b t ht) a ha ?_
  exact countP_lt _ _ μ (fun t _ ht => hmono a t ht) s hs (decide_eq_true h1)
    (decide_eq_false (by omega))

theorem runs_length_le (μ : SliceMap) (args : List (ℕ × ℕ)) :
    ∀ fuel r0 m, (μ.runs args fuel r0 m).length ≤ 1 + μ.pot args r0
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, r0, m => by
    rw [runs]
    split_ifs with h0
    · exact Nat.zero_le _
    rw [List.length_cons]
    by_cases hLm : m ≤ max 1 (μ.runLen args r0 m)
    · have hnil : μ.runs args fuel (r0 + max 1 (μ.runLen args r0 m)) 0 = [] := by
        cases fuel <;> simp [runs]
      rw [show m - max 1 (μ.runLen args r0 m) = 0 by omega, hnil, List.length_nil]
      omega
    · have hR : μ.runLen args r0 m < m := lt_of_le_of_lt (le_max_right _ _) (not_le.1 hLm)
      rcases foldl_min_cases (fun a => μ.stay m (a.1 + r0 * a.2) a.2) args m with e | ⟨a, ha, e⟩
      · exact absurd e (Nat.ne_of_lt hR)
      · change μ.runLen args r0 m = μ.stay m (a.1 + r0 * a.2) a.2 at e
        cases hf : μ.find (a.1 + r0 * a.2) with
        | none =>
          simp only [stay, hf] at e
          omega
        | some s =>
          obtain ⟨hs, hps⟩ := find_mem hf
          by_cases hd : a.2 = 0
          · simp only [stay, hf, if_pos hd] at e
            omega
          · simp only [stay, hf, if_neg hd] at e
            have hdpos : 0 < a.2 := Nat.pos_of_ne_zero hd
            have hq1 : 1 ≤ (s.srcOff + s.len - (a.1 + r0 * a.2) + a.2 - 1) / a.2 := by
              rw [Nat.le_div_iff_mul_le hdpos]
              have := hps.2
              omega
            have hqd := Nat.div_add_mod' (s.srcOff + s.len - (a.1 + r0 * a.2) + a.2 - 1) a.2
            have hmod := Nat.mod_lt (s.srcOff + s.len - (a.1 + r0 * a.2) + a.2 - 1) hdpos
            have hLq : max 1 (μ.runLen args r0 m) =
                (s.srcOff + s.len - (a.1 + r0 * a.2) + a.2 - 1) / a.2 := by
              rw [e]
              exact max_eq_right hq1
            have hcut := pot_lt_of_cut μ args (r := r0)
              (r' := r0 + max 1 (μ.runLen args r0 m)) (Nat.le_add_right _ _) a ha s hs hps.2
              (by
                rw [Nat.add_mul, hLq]
                have := hps.2
                omega)
            have := runs_length_le μ args fuel (r0 + max 1 (μ.runLen args r0 m))
              (m - max 1 (μ.runLen args r0 m))
            omega

end SliceMap

/-- Op-count bound for `SymOp.remap`. -/
theorem SymOp.remap_length_le (μ : SliceMap) (op : SymOp) :
    (op.remap μ).length ≤ 1 + op.argsLen * μ.length := by
  cases op with
  | repeatBlock count isXor k args =>
    simp only [SymOp.remap, List.length_map, SymOp.argsLen]
    have := μ.pot_le args 0
    have := μ.runs_length_le args count 0 count
    omega
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    simp only [SymOp.remap, List.length_map, SymOp.argsLen]
    have := μ.pot_le argSpecs 0
    have := μ.runs_length_le argSpecs qRep 0 qRep
    omega

/-! ### Runs, positions and well-formedness of remapped ops -/

namespace SliceMap

theorem mem_runs (μ : SliceMap) (args : List (ℕ × ℕ)) : ∀ fuel r0 m (pc : ℕ × ℕ),
    pc ∈ μ.runs args fuel r0 m → r0 ≤ pc.1 ∧ ∃ m', pc.1 + m' ≤ r0 + m ∧ 1 ≤ pc.2 ∧
      pc.2 ≤ m' ∧ pc.2 ≤ max 1 (μ.runLen args pc.1 m')
  | 0, _, _, pc, h => by simp [runs] at h
  | fuel + 1, r0, m, pc, h => by
    rw [runs] at h
    split_ifs at h with h0
    · simp at h
    have hL : max 1 (μ.runLen args r0 m) ≤ m := max_le (by omega) (runLen_le μ args r0 m)
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨le_rfl, m, le_rfl, le_max_left _ _, hL, le_rfl⟩
    · obtain ⟨h1, m', h2, h3, h4, h5⟩ := mem_runs μ args fuel _ _ pc h'
      exact ⟨by omega, m', by omega, h3, h4, h5⟩

theorem apply_lt {μ : SliceMap} {M : ℕ} (hdst : μ.DstLe M) {i : ℕ} (h : ∃ s ∈ μ, s.Mem i) :
    μ.apply i < M := by
  cases hf : μ.find i with
  | none =>
    exfalso
    obtain ⟨s, hs, hsi⟩ := h
    unfold find at hf
    have := List.find?_eq_none.1 hf s hs
    simp only [decide_eq_true_eq] at this
    exact this hsi
  | some s =>
    obtain ⟨hs, hm⟩ := find_mem hf
    simp only [apply, hf]
    have := hdst s hs
    have := hm.1
    have := hm.2
    omega

theorem apply_le {μ : SliceMap} {M : ℕ} (hdst : μ.DstLe M) (i : ℕ) : μ.apply i ≤ M := by
  cases hf : μ.find i with
  | none =>
    simp only [apply, hf]
    exact Nat.zero_le _
  | some s =>
    exact (apply_lt hdst ⟨s, (find_mem hf).1, (find_mem hf).2⟩).le

/-- Position bookkeeping inside a run. -/
theorem piece_pos (μ : SliceMap) (hμ : μ.Disjoint) {n : ℕ} (hcov : μ.Covers n)
    (args : List (ℕ × ℕ)) (count : ℕ) (hargs : ∀ a ∈ args, ∀ r < count, a.1 + r * a.2 < n)
    (r0 L m : ℕ) (hB : r0 + m ≤ count) (hLm : L ≤ m) (hLr : L ≤ max 1 (μ.runLen args r0 m))
    (a : ℕ × ℕ) (ha : a ∈ args) (r : ℕ) (hr : r < L) :
    μ.apply (a.1 + r0 * a.2) + r * (if L ≤ 1 then 0 else a.2) = μ.apply (a.1 + (r0 + r) * a.2) ∧
      a.1 + (r0 + r) * a.2 < n := by
  refine ⟨?_, hargs a ha (r0 + r) (by omega)⟩
  have hpos : a.1 + r0 * a.2 + r * a.2 = a.1 + (r0 + r) * a.2 := by
    rw [Nat.add_mul]
    omega
  by_cases hL : L ≤ 1
  · obtain rfl : r = 0 := by omega
    rw [if_pos hL, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  · rw [if_neg hL, ← hpos]
    have hr' : r = 0 ∨ r < μ.stay m (a.1 + r0 * a.2) a.2 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact Or.inl h
      · right
        have hst := runLen_le_stay μ args r0 m a ha
        rcases le_total (μ.runLen args r0 m) 1 with h1 | h1
        · rw [max_eq_left h1] at hLr
          omega
        · rw [max_eq_right h1] at hLr
          omega
    exact (apply_add_mul hμ hcov (hargs a ha r0 (by omega)) hr').symm

theorem remapArgs_bounds (μ : SliceMap) (hμ : μ.Disjoint) {n n' : ℕ} (hcov : μ.Covers n)
    (hdst : μ.DstLe n') (args : List (ℕ × ℕ)) (count : ℕ)
    (hargs : ∀ a ∈ args, ∀ r < count, a.1 + r * a.2 < n) (pc : ℕ × ℕ)
    (hpc : pc ∈ μ.runs args count 0 count) :
    ∀ a' ∈ μ.remapArgs args pc.1 pc.2,
      a'.1 ≤ n' ∧ a'.2 ≤ n' ∧ ∀ r < pc.2, a'.1 + r * a'.2 < n' := by
  obtain ⟨-, m', hB, hL1, hLm, hLr⟩ := mem_runs μ args count 0 count pc hpc
  intro a' ha'
  unfold remapArgs at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  have key : ∀ r < pc.2, μ.apply (a.1 + pc.1 * a.2) + r * (if pc.2 ≤ 1 then 0 else a.2) < n' := by
    intro r hr
    obtain ⟨e, hlt⟩ := piece_pos μ hμ hcov args count hargs pc.1 pc.2 m' (by omega) hLm hLr a ha
      r hr
    rw [e]
    exact apply_lt hdst (hcov _ hlt)
  refine ⟨?_, ?_, key⟩
  · have := key 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at this
    exact this.le
  · by_cases hL : pc.2 ≤ 1
    · simp only [if_pos hL]
      exact Nat.zero_le _
    · have := key 1 (by omega)
      simp only [if_neg hL, Nat.one_mul] at this ⊢
      omega

end SliceMap

/-- AND-type ops: `repeatBlock` with `isXor = false`, and `s1Repeat`. -/
def SymOp.IsAnd : SymOp → Prop
  | .repeatBlock _ isXor _ _ => isXor = false
  | .s1Repeat .. => True

/-- The `s1Repeat` selector block lies inside one slice of `μ`. -/
def SymOp.SelOK (μ : SliceMap) : SymOp → Prop
  | .repeatBlock .. => True
  | .s1Repeat _ selOff selLen _ _ =>
    selLen = 0 ∨ ∃ s ∈ μ, s.srcOff ≤ selOff ∧ selOff + selLen ≤ s.srcOff + s.len

/-- Remapped ops are well-formed in a program whose wire range contains the target of `μ`. -/
theorem SymOp.remap_wellFormed (μ : SliceMap) (hμ : μ.Disjoint) {nIn nHid nIn' nHid' : ℕ}
    (hcov : μ.Covers (nIn + nHid)) (hdst : μ.DstLe (nIn' + nHid')) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) (op : SymOp) (hwf : op.WellFormed nIn nHid lib trie)
    (hsel : op.SelOK μ) : ∀ op' ∈ op.remap μ, op'.WellFormed nIn' nHid' lib trie := by
  cases op with
  | repeatBlock count isXor k args =>
    obtain ⟨hlt, hlen, hargs⟩ := hwf
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, hpc, rfl⟩ := hop'
    refine ⟨hlt, by rw [SliceMap.remapArgs, List.length_map, hlen], ?_⟩
    exact μ.remapArgs_bounds hμ hcov hdst args count (fun a ha => (hargs a ha).2.2) pc hpc
  | s1Repeat root selOff selLen qRep argSpecs =>
    obtain ⟨hroot, hselLe, hres, hargs⟩ := hwf
    intro op' hop'
    simp only [SymOp.remap, List.mem_map] at hop'
    obtain ⟨pc, hpc, rfl⟩ := hop'
    refine ⟨hroot, ?_, by rwa [SliceMap.remapArgs, List.length_map], ?_⟩
    · by_cases h0 : selLen = 0
      · rw [h0, Nat.add_zero]
        exact SliceMap.apply_le hdst _
      · rcases hsel with h0' | ⟨s, hs, hsub⟩
        · exact absurd h0' h0
        · rw [SliceMap.apply_of_mem hμ hs ⟨hsub.1, by omega⟩]
          have := hdst s hs
          omega
    · exact μ.remapArgs_bounds hμ hcov hdst argSpecs qRep (fun a ha => (hargs a ha).2.2) pc hpc

/-! ### AND semantics of ops -/

/-- AND-semantics of one op: `SymOp.eval` with the `s1Repeat` repetitions AND-combined
(the semantics of comp-bridge's Directive A). -/
def SymOp.evalAnd (lib : List TermCircuit) (trie : List PrefixTrieNode) (w : List Bool) :
    SymOp → Bool
  | .repeatBlock count isXor cktIdx args => evalRepeat lib w count isXor cktIdx args
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    evalRepeat lib w qRep false
      (evalTrie trie trieRoot (List.ofFn fun j : Fin selLen => w.getD (selOff + j.val) false))
      argSpecs

theorem evalTrie_resolves (lib : List TermCircuit) (trie : List PrefixTrieNode) (e : ℕ) :
    ∀ (bits : List Bool) (root : ℕ), TrieResolves lib trie e bits.length root →
      ∃ c, lib[evalTrie trie root bits]? = some c ∧ c.numIn = e
  | [], root, h => by
    obtain ⟨k, hlt, hroot, hk⟩ := h
    refine ⟨lib[k], ?_, hk⟩
    rw [evalTrie, hroot]
    exact List.getElem?_eq_getElem hlt
  | b :: bits, root, h => by
    rw [List.length_cons, TrieResolves] at h
    rw [evalTrie]
    cases hroot : trie[root]? with
    | none =>
      rw [hroot] at h
      exact h.elim
    | some node =>
      rw [hroot] at h
      cases node with
      | leaf k =>
        obtain ⟨hlt, hk⟩ := h
        exact ⟨lib[k], List.getElem?_eq_getElem hlt, hk⟩
      | branch z o =>
        obtain ⟨hz, ho⟩ := h
        cases b
        · exact evalTrie_resolves lib trie e bits z hz
        · exact evalTrie_resolves lib trie e bits o ho

theorem SymOp.remap_s1Repeat_all (μ : SliceMap) (hμ : μ.Disjoint) {n : ℕ}
    (hcov : μ.Covers n) {old new : List Bool}
    (hw : ∀ i < n, new.getD (μ.apply i) false = old.getD i false)
    (lib : List TermCircuit) (trie : List PrefixTrieNode) (root selOff selLen qRep : ℕ)
    (argSpecs : List (ℕ × ℕ)) (hres : TrieResolves lib trie argSpecs.length selLen root)
    (hselLe : selOff + selLen ≤ n)
    (hsel : selLen = 0 ∨ ∃ s ∈ μ, s.srcOff ≤ selOff ∧ selOff + selLen ≤ s.srcOff + s.len)
    (hargs : ∀ a ∈ argSpecs, ∀ r < qRep, a.1 + r * a.2 < n) :
    ((SymOp.s1Repeat root selOff selLen qRep argSpecs).remap μ).all
        (fun op => op.evalAnd lib trie new) =
      (SymOp.s1Repeat root selOff selLen qRep argSpecs).evalAnd lib trie old := by
  have hbits : (List.ofFn fun j : Fin selLen => new.getD (μ.apply selOff + j.val) false) =
      List.ofFn fun j : Fin selLen => old.getD (selOff + j.val) false := by
    congr 1
    funext j
    have hj := j.isLt
    rcases hsel with h0 | ⟨s, hs, hsub⟩
    · omega
    · rw [← SliceMap.apply_add_of_sub hμ hs hsub hj]
      exact hw _ (by omega)
  simp only [SymOp.remap, List.all_map, Function.comp_def, SymOp.evalAnd, hbits]
  obtain ⟨c, hc, hcn⟩ := evalTrie_resolves lib trie argSpecs.length
    (List.ofFn fun j : Fin selLen => old.getD (selOff + j.val) false) root
    (by rwa [List.length_ofFn])
  refine SliceMap.remap_runs_eval μ hμ hcov hw lib _ argSpecs qRep (fun c' hc' => ?_) hargs
  rw [hc] at hc'
  cases hc'
  exact hcn.symm

/-- AND of the remapped pieces of a well-formed AND-type op equals the op. -/
theorem SymOp.remap_all_evalAnd (μ : SliceMap) (hμ : μ.Disjoint) {nIn nHid : ℕ}
    (hcov : μ.Covers (nIn + nHid)) {old new : List Bool}
    (hw : ∀ i < nIn + nHid, new.getD (μ.apply i) false = old.getD i false)
    (lib : List TermCircuit) (trie : List PrefixTrieNode) (op : SymOp)
    (hwf : op.WellFormed nIn nHid lib trie) (hand : op.IsAnd) (hsel : op.SelOK μ) :
    (op.remap μ).all (fun op' => op'.evalAnd lib trie new) = op.evalAnd lib trie old := by
  cases op with
  | repeatBlock count isXor k args =>
    change isXor = false at hand
    subst hand
    obtain ⟨hlt, hlen, hargs⟩ := hwf
    simp only [SymOp.remap, List.all_map, Function.comp_def, SymOp.evalAnd]
    refine SliceMap.remap_runs_eval μ hμ hcov hw lib k args count (fun c hc => ?_)
      (fun a ha => (hargs a ha).2.2)
    rw [List.getElem?_eq_getElem hlt] at hc
    cases hc
    exact hlen
  | s1Repeat root selOff selLen qRep argSpecs =>
    obtain ⟨-, hselLe, hres, hargs⟩ := hwf
    exact SymOp.remap_s1Repeat_all μ hμ hcov hw lib trie root selOff selLen qRep argSpecs hres
      hselLe hsel (fun a ha => (hargs a ha).2.2)

/-! ### Local list and `Fin.append` helpers -/

theorem sp_getD_ofFn {n : ℕ} (f : Fin n → Bool) (w : ℕ) :
    (List.ofFn f).getD w false = if h : w < n then f ⟨w, h⟩ else false := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

theorem sp_getD_ofFn_append {n : ℕ} (f : Fin n → Bool) (l : List Bool) (w : ℕ) :
    (List.ofFn f ++ l).getD w false = if h : w < n then f ⟨w, h⟩ else l.getD (w - n) false := by
  split_ifs with h
  · have h' : w < (List.ofFn f).length := by rw [List.length_ofFn]; exact h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h', ← List.getD_eq_getElem?_getD,
      sp_getD_ofFn, dif_pos h]
  · have h' : (List.ofFn f).length ≤ w := by rw [List.length_ofFn]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h']

theorem sp_fin_append_lt {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) {i : ℕ}
    (h : i < a) {h' : i < a + b} : Fin.append u v ⟨i, h'⟩ = u ⟨i, h⟩ :=
  Fin.append_left u v ⟨i, h⟩

theorem sp_fin_append_ge {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) {i : ℕ}
    (h : a ≤ i) {h' : i < a + b} : Fin.append u v ⟨i, h'⟩ = v ⟨i - a, by omega⟩ := by
  have e : (⟨i, h'⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, by omega⟩ := by
    ext
    change i = a + (i - a)
    omega
  rw [e, Fin.append_right]

/-- Extend `z : Fin S → Bool` to `ℕ → Bool` by `false`. -/
def spExt (S : ℕ) (z : Fin S → Bool) (w : ℕ) : Bool :=
  if h : w < S then z ⟨w, h⟩ else false

/-- The inputs `(x, t)` of a conjunction read by index. -/
def appendRead {N τ : ℕ} (x : Fin N → Bool) (t : Fin τ → Bool) (m : ℕ) : Bool :=
  if h : m < N + τ then Fin.append x t ⟨m, h⟩ else false

theorem sp_ite_and_mul (a b : Bool) :
    (if (a && b) = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) * (if b = true then 1 else 0) := by
  cases a <;> cases b <;> simp

theorem all_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.all f = l.all g
  | [], _ => rfl
  | a :: _, h => by
    rw [List.all_cons, List.all_cons, h a (List.mem_cons_self ..),
      all_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem all_flatMap' {α β : Type} (l : List α) (f : α → List β) (q : β → Bool) :
    (l.flatMap f).all q = l.all fun a => (f a).all q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.all_append, ih, List.all_cons]

/-! ### Input slice maps and hidden blocks -/

namespace SliceMap

/-- `σ` maps the input range `[0, n)` into `[0, M)` slice-wise, with sources inside `[0, n)`. -/
def InputMap (σ : SliceMap) (n M : ℕ) : Prop :=
  σ.Disjoint ∧ σ.Covers n ∧ σ.DstLe M ∧ ∀ s ∈ σ, s.srcOff + s.len ≤ n

/-- An input map as a function on `Fin`. -/
def InputMap.toFin {σ : SliceMap} {n M : ℕ} (h : σ.InputMap n M) (j : Fin n) : Fin M :=
  ⟨σ.apply j, apply_lt h.2.2.1 (h.2.1 j j.isLt)⟩

theorem find_append_of_some {μ ν : SliceMap} {i : ℕ} {s : Slice} (h : μ.find i = some s) :
    (μ ++ ν).find i = some s := by
  unfold find at h ⊢
  simp [List.find?_append, h]

theorem find_append_of_none {μ ν : SliceMap} {i : ℕ} (h : μ.find i = none) :
    (μ ++ ν).find i = ν.find i := by
  unfold find at h ⊢
  simp [List.find?_append, h]

theorem withHid_apply_lt {σ : SliceMap} {nIn M : ℕ} (hσ : σ.InputMap nIn M) (nHid d : ℕ)
    {i : ℕ} (hi : i < nIn) : (σ.withHid nIn nHid d).apply i = σ.apply i := by
  obtain ⟨s, hs, hsi⟩ := hσ.2.1 i hi
  cases hf : σ.find i with
  | none =>
    exfalso
    unfold find at hf
    have := List.find?_eq_none.1 hf s hs
    simp only [decide_eq_true_eq] at this
    exact this hsi
  | some s0 => simp only [withHid, apply, find_append_of_some hf, hf]

theorem withHid_apply_ge {σ : SliceMap} {nIn M : ℕ} (hσ : σ.InputMap nIn M) (nHid d : ℕ)
    {i : ℕ} (h1 : nIn ≤ i) (h2 : i < nIn + nHid) :
    (σ.withHid nIn nHid d).apply i = d + (i - nIn) := by
  have hf : σ.find i = none := by
    unfold find
    refine List.find?_eq_none.2 fun s hs => ?_
    simp only [decide_eq_true_eq]
    intro hm
    have := hσ.2.2.2 s hs
    have := hm.2
    omega
  have hg : SliceMap.find [(⟨nIn, d, nHid⟩ : Slice)] i = some ⟨nIn, d, nHid⟩ := by
    unfold find
    rw [List.find?_cons_of_pos (p := fun s : Slice => decide (s.Mem i))
      (a := (⟨nIn, d, nHid⟩ : Slice)) (decide_eq_true ⟨h1, h2⟩)]
  simp only [withHid, apply, find_append_of_none hf, hg]

theorem withHid_disjoint {σ : SliceMap} {nIn M : ℕ} (hσ : σ.InputMap nIn M) (nHid d : ℕ) :
    (σ.withHid nIn nHid d).Disjoint := by
  unfold withHid Disjoint
  rw [List.pairwise_append]
  refine ⟨hσ.1, List.pairwise_singleton _ _, fun s hs s' hs' i hsi hs'i => ?_⟩
  rw [List.mem_singleton] at hs'
  subst hs'
  have := hσ.2.2.2 s hs
  have := hsi.2
  have : nIn ≤ i := hs'i.1
  omega

theorem withHid_covers {σ : SliceMap} {nIn M : ℕ} (hσ : σ.InputMap nIn M) (nHid d : ℕ) :
    (σ.withHid nIn nHid d).Covers (nIn + nHid) := by
  intro i hi
  by_cases h : i < nIn
  · obtain ⟨s, hs, hsi⟩ := hσ.2.1 i h
    exact ⟨s, List.mem_append_left _ hs, hsi⟩
  · exact ⟨⟨nIn, d, nHid⟩, List.mem_append_right _ (List.mem_singleton_self _),
      ⟨(show nIn ≤ i by omega), hi⟩⟩

theorem withHid_dstLe {σ : SliceMap} {nIn M M' : ℕ} (hσ : σ.InputMap nIn M) (nHid d : ℕ)
    (hM : M ≤ M') (hd : d + nHid ≤ M') : (σ.withHid nIn nHid d).DstLe M' := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · have := hσ.2.2.1 s hs
    omega
  · rw [List.mem_singleton] at hs
    subst hs
    exact hd

end SliceMap

/-- The selector block of an `s1Repeat` lies inside one input slice or inside the hidden block. -/
def SymOp.SelIn (σ : SliceMap) (nIn nHid : ℕ) : SymOp → Prop
  | .repeatBlock .. => True
  | .s1Repeat _ selOff selLen _ _ =>
    selLen = 0 ∨ (∃ s ∈ σ, s.srcOff ≤ selOff ∧ selOff + selLen ≤ s.srcOff + s.len) ∨
      (nIn ≤ selOff ∧ selOff + selLen ≤ nIn + nHid)

theorem SymOp.SelIn.selOK {σ : SliceMap} {nIn nHid : ℕ} {op : SymOp}
    (h : op.SelIn σ nIn nHid) (d : ℕ) : op.SelOK (σ.withHid nIn nHid d) := by
  cases op with
  | repeatBlock => trivial
  | s1Repeat _ selOff selLen _ _ =>
    rcases h with h | ⟨s, hs, h⟩ | h
    · exact Or.inl h
    · exact Or.inr ⟨s, List.mem_append_left _ hs, h⟩
    · exact Or.inr ⟨⟨nIn, d, nHid⟩, List.mem_append_right _ (List.mem_singleton_self _), h⟩

/-! ### AND semantics of programs and the conjunction combinator -/

/-- AND-semantics of a program: all ops hold (`SymbolicTermProg.eval` under Directive A). -/
def SymbolicTermProg.evalAnd (p : SymbolicTermProg) (x : Fin p.numIn → Bool)
    (z : Fin p.numHid → Bool) : Bool :=
  p.ops.all fun op => op.evalAnd p.lib p.trie (List.ofFn x ++ List.ofFn z)

/-- Parity of `evalAnd` over the hidden bits. -/
def SymbolicTermProg.parityAnd (p : SymbolicTermProg) (x : Fin p.numIn → Bool) : ZMod 2 :=
  ∑ z : Fin p.numHid → Bool, if p.evalAnd x z then 1 else 0

/-- Ops of the conjunction: the remapped ops of `p 0`, `p 1`, …, where the hidden block of
`p i` sits at `N + τ + hOff_i`. -/
def conjSymOps (N τ : ℕ) : (k : ℕ) → (Fin k → SymbolicTermProg) → (Fin k → SliceMap) → ℕ →
    List SymOp
  | 0, _, _, _ => []
  | k + 1, p, σ, hOff =>
    (p 0).ops.flatMap (SymOp.remap ((σ 0).withHid (p 0).numIn (p 0).numHid (N + τ + hOff))) ++
      conjSymOps N τ k (fun i => p i.succ) (fun i => σ i.succ) (hOff + (p 0).numHid)

/-- Conjunction of programs over a shared `lib`/`trie`: `N` external inputs, `τ` shared hidden
bits, and the hidden bits of every `p i` in disjoint blocks; `σ i` wires the inputs of `p i`
into `(x, t)`. -/
def SymbolicTermProg.conjSym (N τ : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode)
    {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) : SymbolicTermProg where
  numIn := N
  numHid := τ + ∑ i, (p i).numHid
  lib := lib
  trie := trie
  ops := conjSymOps N τ k p σ 0

/-- Semantic value of the conjunction. -/
def conjAndVal : (k : ℕ) → (Fin k → SymbolicTermProg) → (Fin k → SliceMap) → (ℕ → Bool) →
    (ℕ → Bool) → Bool
  | 0, _, _, _, _ => true
  | k + 1, p, σ, inp, hid =>
    (p 0).evalAnd (fun j => inp ((σ 0).apply j)) (fun j => hid j) &&
      conjAndVal k (fun i => p i.succ) (fun i => σ i.succ) inp (fun w => hid ((p 0).numHid + w))

theorem conjSymOps_all (N τ : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode)
    (W : List Bool) (inp : ℕ → Bool) (hinp : ∀ m < N + τ, W.getD m false = inp m) :
    ∀ (k : ℕ) (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) (hOff : ℕ) (hid : ℕ → Bool),
      (∀ i, (p i).lib = lib ∧ (p i).trie = trie) →
      (∀ i, (σ i).InputMap (p i).numIn (N + τ)) → (∀ i, (p i).WellFormed) →
      (∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelIn (σ i) (p i).numIn (p i).numHid) →
      (∀ w < ∑ i, (p i).numHid, W.getD (N + τ + hOff + w) false = hid w) →
      (conjSymOps N τ k p σ hOff).all (fun op => op.evalAnd lib trie W) = conjAndVal k p σ inp hid
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, p, σ, hOff, hid, hlib, hσ, hwf, hops, hhid => by
    rw [Fin.sum_univ_succ] at hhid
    rw [conjSymOps, List.all_append, conjAndVal,
      conjSymOps_all N τ lib trie W inp hinp k (fun i => p i.succ) (fun i => σ i.succ)
        (hOff + (p 0).numHid) (fun w => hid ((p 0).numHid + w)) (fun i => hlib i.succ)
        (fun i => hσ i.succ) (fun i => hwf i.succ) (fun i => hops i.succ) ?_]
    · congr 1
      rw [all_flatMap']
      unfold SymbolicTermProg.evalAnd
      rw [(hlib 0).1, (hlib 0).2]
      refine all_congr' fun op hop => ?_
      have hwfop : op.WellFormed (p 0).numIn (p 0).numHid lib trie := by
        have := (hwf 0).2.2 op hop
        rwa [(hlib 0).1, (hlib 0).2] at this
      have hw0 : ∀ i < (p 0).numIn + (p 0).numHid,
          W.getD (((σ 0).withHid (p 0).numIn (p 0).numHid (N + τ + hOff)).apply i) false =
            (List.ofFn (fun j : Fin (p 0).numIn => inp ((σ 0).apply j)) ++
              List.ofFn (fun j : Fin (p 0).numHid => hid j)).getD i false := by
        intro i hi
        rw [sp_getD_ofFn_append]
        by_cases h : i < (p 0).numIn
        · rw [dif_pos h, SliceMap.withHid_apply_lt (hσ 0) _ _ h]
          exact hinp _ (SliceMap.apply_lt (hσ 0).2.2.1 ((hσ 0).2.1 i h))
        · rw [dif_neg h, SliceMap.withHid_apply_ge (hσ 0) _ _ (not_lt.1 h) hi, sp_getD_ofFn,
            dif_pos (by omega : i - (p 0).numIn < (p 0).numHid)]
          exact hhid (i - (p 0).numIn) (by omega)
      exact SymOp.remap_all_evalAnd _ (SliceMap.withHid_disjoint (hσ 0) _ _)
        (SliceMap.withHid_covers (hσ 0) _ _) hw0 lib trie op hwfop (hops 0 op hop).1
        ((hops 0 op hop).2.selOK _)
    · intro w hw
      have hw' : w < ∑ i : Fin k, (p i.succ).numHid := hw
      have := hhid ((p 0).numHid + w) (by omega)
      rw [show N + τ + (hOff + (p 0).numHid) + w = N + τ + hOff + ((p 0).numHid + w) by omega]
      exact this

theorem SymbolicTermProg.conjSym_evalAnd (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap)
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hops : ∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelIn (σ i) (p i).numIn (p i).numHid)
    (x : Fin N → Bool) (t : Fin τ → Bool) (z : Fin (∑ i, (p i).numHid) → Bool) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).evalAnd x (Fin.append t z) =
      conjAndVal k p σ (appendRead x t) (spExt _ z) := by
  unfold SymbolicTermProg.evalAnd
  change (conjSymOps N τ k p σ 0).all
    (fun op => op.evalAnd lib trie (List.ofFn x ++ List.ofFn (Fin.append t z))) = _
  refine conjSymOps_all N τ lib trie _ (appendRead x t) ?_ k p σ 0 _ hlib hσ hwf hops ?_
  · intro m hm
    rw [sp_getD_ofFn_append]
    unfold appendRead
    rw [dif_pos hm]
    by_cases h : m < N
    · rw [dif_pos h, sp_fin_append_lt x t h]
    · rw [dif_neg h, sp_getD_ofFn, dif_pos (by omega : m - N < τ + ∑ i, (p i).numHid),
        sp_fin_append_lt t z (by omega : m - N < τ), sp_fin_append_ge x t (not_lt.1 h)]
  · intro w hw
    rw [sp_getD_ofFn_append, dif_neg (by omega : ¬ (N + τ + 0 + w < N)), sp_getD_ofFn,
      dif_pos (by omega : N + τ + 0 + w - N < τ + ∑ i, (p i).numHid),
      sp_fin_append_ge t z (by omega : τ ≤ N + τ + 0 + w - N)]
    unfold spExt
    rw [dif_pos hw]
    exact congrArg z (Fin.ext (by change N + τ + 0 + w - N - τ = w; omega))

theorem sum_conjAndVal (inp : ℕ → Bool) :
    ∀ (k : ℕ) (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) (S : ℕ),
      S = ∑ i, (p i).numHid →
      (∑ z : Fin S → Bool, if conjAndVal k p σ inp (spExt S z) then (1 : ZMod 2) else 0) =
        ∏ i, (p i).parityAnd (fun j => inp ((σ i).apply j))
  | 0, p, σ, S, hS => by
    rw [Fin.sum_univ_zero] at hS
    subst hS
    simp [conjAndVal]
  | k + 1, p, σ, S, hS => by
    rw [Fin.sum_univ_succ] at hS
    subst hS
    rw [← Fintype.sum_equiv (Fin.appendEquiv (p 0).numHid (∑ i : Fin k, (p i.succ).numHid))
      (fun q => if conjAndVal (k + 1) p σ inp (spExt _ (Fin.append q.1 q.2)) then
        (1 : ZMod 2) else 0)
      (fun z => if conjAndVal (k + 1) p σ inp (spExt _ z) then (1 : ZMod 2) else 0)
      fun _ => rfl, Fintype.sum_prod_type]
    have key : ∀ (z0 : Fin (p 0).numHid → Bool)
        (z' : Fin (∑ i : Fin k, (p i.succ).numHid) → Bool),
        conjAndVal (k + 1) p σ inp (spExt _ (Fin.append z0 z')) =
          ((p 0).evalAnd (fun j => inp ((σ 0).apply j)) z0 &&
            conjAndVal k (fun i => p i.succ) (fun i => σ i.succ) inp (spExt _ z')) := by
      intro z0 z'
      rw [conjAndVal]
      congr 1
      · congr 1
        funext j
        have hj := j.isLt
        have hj' : (j : ℕ) < (p 0).numHid + ∑ i : Fin k, (p i.succ).numHid := by omega
        rw [spExt, dif_pos hj', sp_fin_append_lt z0 z' hj]
      · congr 1
        funext w
        unfold spExt
        by_cases h2 : w < ∑ i : Fin k, (p i.succ).numHid
        · have h1 : (p 0).numHid + w < (p 0).numHid + ∑ i : Fin k, (p i.succ).numHid := by
            omega
          rw [dif_pos h1, dif_pos h2, sp_fin_append_ge z0 z' (Nat.le_add_right _ _)]
          simp
        · have h1 : ¬ ((p 0).numHid + w < (p 0).numHid + ∑ i : Fin k, (p i.succ).numHid) := by
            omega
          rw [dif_neg h1, dif_neg h2]
    simp_rw [key, sp_ite_and_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_conjAndVal inp k (fun i => p i.succ) (fun i => σ i.succ)
      (∑ i : Fin k, (p i.succ).numHid) rfl, Fin.prod_univ_succ]
    rfl

/-- Parity of the conjunction: sum over the shared hidden bits `t` of the product of the parities
of the rewired programs. -/
theorem SymbolicTermProg.conjSym_parityAnd (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap)
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hops : ∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelIn (σ i) (p i).numIn (p i).numHid)
    (x : Fin N → Bool) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).parityAnd x =
      ∑ t : Fin τ → Bool, ∏ i, (p i).parityAnd (fun j => Fin.append x t ((hσ i).toFin j)) := by
  have h1 : (SymbolicTermProg.conjSym N τ lib trie p σ).parityAnd x =
      ∑ q : (Fin τ → Bool) × (Fin (∑ i, (p i).numHid) → Bool),
        (if (SymbolicTermProg.conjSym N τ lib trie p σ).evalAnd x (Fin.append q.1 q.2) then
          (1 : ZMod 2) else 0) := by
    unfold SymbolicTermProg.parityAnd
    exact Eq.symm (Fintype.sum_equiv (Fin.appendEquiv τ (∑ i, (p i).numHid)) _ _
      fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [SymbolicTermProg.conjSym_evalAnd N τ lib trie p σ hlib hσ hwf hops x t]
  rw [sum_conjAndVal (appendRead x t) k p σ _ rfl]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  funext j
  unfold appendRead
  rw [dif_pos (SliceMap.apply_lt (hσ i).2.2.1 ((hσ i).2.1 j j.isLt))]
  rfl

theorem conjSymOps_wellFormed (N τ : ℕ) (lib : List TermCircuit) (trie : List PrefixTrieNode)
    (H : ℕ) : ∀ (k : ℕ) (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) (hOff : ℕ),
      (∀ i, (p i).lib = lib ∧ (p i).trie = trie) →
      (∀ i, (σ i).InputMap (p i).numIn (N + τ)) → (∀ i, (p i).WellFormed) →
      (∀ i, ∀ op ∈ (p i).ops, op.SelIn (σ i) (p i).numIn (p i).numHid) →
      hOff + ∑ i, (p i).numHid ≤ H →
      ∀ op ∈ conjSymOps N τ k p σ hOff, op.WellFormed N (τ + H) lib trie
  | 0, _, _, _, _, _, _, _, _, op, hop => by simp [conjSymOps] at hop
  | k + 1, p, σ, hOff, hlib, hσ, hwf, hsel, hH, op, hop => by
    rw [Fin.sum_univ_succ] at hH
    rw [conjSymOps, List.mem_append, List.mem_flatMap] at hop
    rcases hop with ⟨op0, hop0, hop⟩ | hop
    · have hwf0 : op0.WellFormed (p 0).numIn (p 0).numHid lib trie := by
        have := (hwf 0).2.2 op0 hop0
        rwa [(hlib 0).1, (hlib 0).2] at this
      exact SymOp.remap_wellFormed _ (SliceMap.withHid_disjoint (hσ 0) _ _)
        (SliceMap.withHid_covers (hσ 0) _ _)
        (SliceMap.withHid_dstLe (hσ 0) _ _ (by omega) (by omega)) lib trie op0 hwf0
        ((hsel 0 op0 hop0).selOK _) op hop
    · exact conjSymOps_wellFormed N τ lib trie H k (fun i => p i.succ) (fun i => σ i.succ)
        (hOff + (p 0).numHid) (fun i => hlib i.succ) (fun i => hσ i.succ) (fun i => hwf i.succ)
        (fun i => hsel i.succ) (by omega) op hop

theorem SymbolicTermProg.conjSym_wellFormed (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap)
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hsel : ∀ i, ∀ op ∈ (p i).ops, op.SelIn (σ i) (p i).numIn (p i).numHid) (i₀ : Fin k) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).WellFormed := by
  have h0 := hwf i₀
  unfold SymbolicTermProg.WellFormed at h0
  rw [(hlib i₀).1, (hlib i₀).2] at h0
  unfold SymbolicTermProg.WellFormed
  refine ⟨h0.1, h0.2.1, ?_⟩
  exact conjSymOps_wellFormed N τ lib trie _ k p σ 0 hlib hσ hwf hsel (by omega)

theorem SymbolicTermProg.conjSym_numHid (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).numHid = τ + ∑ i, (p i).numHid := rfl

theorem conjSymOps_length_le (N τ : ℕ) : ∀ (k : ℕ) (p : Fin k → SymbolicTermProg)
    (σ : Fin k → SliceMap) (hOff : ℕ), (conjSymOps N τ k p σ hOff).length ≤
      ∑ i, ((p i).ops.map fun op => 1 + op.argsLen * ((σ i).length + 1)).sum
  | 0, _, _, _ => by simp [conjSymOps]
  | k + 1, p, σ, hOff => by
    rw [conjSymOps, List.length_append, List.length_flatMap, Fin.sum_univ_succ]
    have h1 := sum_map_le (p 0).ops
      (fun op => (op.remap ((σ 0).withHid (p 0).numIn (p 0).numHid (N + τ + hOff))).length)
      (fun op => 1 + op.argsLen * ((σ 0).length + 1)) fun op _ =>
        (SymOp.remap_length_le _ op).trans (le_of_eq (by
          simp only [SliceMap.withHid, List.length_append, List.length_singleton]))
    have h2 := conjSymOps_length_le N τ k (fun i => p i.succ) (fun i => σ i.succ)
      (hOff + (p 0).numHid)
    omega

/-- Op-count bound for the conjunction. -/
theorem SymbolicTermProg.conjSym_ops_length_le (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).ops.length ≤
      ∑ i, ((p i).ops.map fun op => 1 + op.argsLen * ((σ i).length + 1)).sum :=
  conjSymOps_length_le N τ k p σ 0

/-! ### Equivalence with `SymOp.eval` / `SymbolicTermProg.eval` / `parity` (Directive A) -/

/-- Under Directive A (`isXor := false` on `s1Repeat`), `SymOp.eval` equals `SymOp.evalAnd`. -/
theorem SymOp.eval_eq_evalAnd (lib : List TermCircuit) (trie : List PrefixTrieNode)
    (w : List Bool) (op : SymOp) : op.eval lib trie w = op.evalAnd lib trie w := by
  cases op <;> rfl

theorem foldl_and_eq_all {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc a => acc && f a) init = (init && l.all f)
  | [], init => by simp
  | a :: l, init => by
    rw [List.foldl_cons, List.all_cons, foldl_and_eq_all f l, Bool.and_assoc]

/-- Under Directive A, `SymbolicTermProg.eval` equals `SymbolicTermProg.evalAnd`. -/
theorem SymbolicTermProg.eval_eq_evalAnd (p : SymbolicTermProg) (x : Fin p.numIn → Bool)
    (z : Fin p.numHid → Bool) : p.eval x z = p.evalAnd x z := by
  unfold SymbolicTermProg.eval SymbolicTermProg.evalAnd
  rw [foldl_and_eq_all (fun op => op.eval p.lib p.trie (List.ofFn x ++ List.ofFn z)) p.ops true,
    Bool.true_and]
  exact all_congr' fun op _ => SymOp.eval_eq_evalAnd p.lib p.trie _ op

/-- Under Directive A, `SymbolicTermProg.parity` equals `SymbolicTermProg.parityAnd`. -/
theorem SymbolicTermProg.parity_eq_parityAnd (p : SymbolicTermProg) (x : Fin p.numIn → Bool) :
    p.parity x = p.parityAnd x := by
  unfold SymbolicTermProg.parity SymbolicTermProg.parityAnd
  exact Finset.sum_congr rfl fun z _ => by rw [p.eval_eq_evalAnd x z]

/-- Parity of the conjunction with respect to `SymbolicTermProg.parity` (under Directive A). -/
theorem SymbolicTermProg.conjSym_parity (N τ : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) {k : ℕ} (p : Fin k → SymbolicTermProg) (σ : Fin k → SliceMap)
    (hlib : ∀ i, (p i).lib = lib ∧ (p i).trie = trie)
    (hσ : ∀ i, (σ i).InputMap (p i).numIn (N + τ)) (hwf : ∀ i, (p i).WellFormed)
    (hops : ∀ i, ∀ op ∈ (p i).ops, op.IsAnd ∧ op.SelIn (σ i) (p i).numIn (p i).numHid)
    (x : Fin N → Bool) :
    (SymbolicTermProg.conjSym N τ lib trie p σ).parity x =
      ∑ t : Fin τ → Bool, ∏ i, (p i).parity (fun j => Fin.append x t ((hσ i).toFin j)) := by
  refine (SymbolicTermProg.parity_eq_parityAnd
    (SymbolicTermProg.conjSym N τ lib trie p σ) x).trans
    ((SymbolicTermProg.conjSym_parityAnd N τ lib trie p σ hlib hσ hwf hops x).trans ?_)
  refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
  exact ((p i).parity_eq_parityAnd _).symm

end Superlinear.CompressionBridge
