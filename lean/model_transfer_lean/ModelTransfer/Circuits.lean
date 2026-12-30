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

public import ModelTransfer.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Relation

/-!
# Circuit, Verifier, and Multilinear Definitions for Slice 2 (`T1–T3` Glue, `T4`, `T5`)

Defines Li–Yang full-`B_2` circuits (`B2Gate`, `B2Circuit`), `T4` stage coverage and verifier
semantics, and `T5` multilinear interpolation, coordinate folding, and reachability squaring
matching `proof.md` §§`T4–T5` and `rules.md`.
-/

@[expose] public section

namespace ModelTransfer

/-- Concatenate two finite vectors `x : Fin n → α` and `p : Fin k → α` into `Fin (n + k) → α`. -/
def vecConcat {α : Type*} {n k : ℕ} (x : Fin n → α) (p : Fin k → α) : Fin (n + k) → α :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else p ⟨i.val - n, by omega⟩

/-- Flatten a `J × nParam` matrix of parameter bits into `Fin (J * nParam) → Bool`. -/
def packParams {J nParam : ℕ} (pbits : Fin J → Fin nParam → Bool) :
    Fin (J * nParam) → Bool :=
  fun q =>
    if hnp : nParam = 0 then
      False.elim (by subst hnp; exact Fin.elim0 q)
    else
      pbits ⟨q.val / nParam, Nat.div_lt_of_lt_mul (Nat.mul_comm J nParam ▸ q.isLt)⟩
        ⟨q.val % nParam, Nat.mod_lt _ (Nat.pos_of_ne_zero hnp)⟩

/-! ### Li–Yang full-`B_2` circuit model (`rules.md`) -/

/-- A binary gate reading two wires from `{0, ..., k - 1}` and applying a 2-bit truth table. -/
structure B2Gate (k : ℕ) where
  in1 : Fin k
  in2 : Fin k
  tt : Bool → Bool → Bool

/-- Deterministic acyclic `B_2` circuit on `n` Boolean inputs counting every gate once, with no
free output negation and no free constant output wire. -/
structure B2Circuit (n : ℕ) where
  numGates : ℕ
  gates : (g : Fin numGates) → B2Gate (n + g.val)
  out : Fin (n + numGates)

/-- Recursive evaluation of every wire in `C : B2Circuit n` on input `x : Fin n → Bool`. -/
def B2Circuit.evalWire {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) :
    Fin (n + C.numGates) → Bool
  | ⟨w, _⟩ =>
    if hlt : w < n then x ⟨w, hlt⟩
    else
      let g : Fin C.numGates := ⟨w - n, by omega⟩
      let gate := C.gates g
      let a := C.evalWire x ⟨gate.in1.val, by omega⟩
      let b := C.evalWire x ⟨gate.in2.val, by omega⟩
      gate.tt a b
termination_by w => w.val
decreasing_by
  · have h := (C.gates ⟨w - n, by omega⟩).in1.isLt
    simp only [Fin.val_mk] at h
    omega
  · have h := (C.gates ⟨w - n, by omega⟩).in2.isLt
    simp only [Fin.val_mk] at h
    omega

/-- Output bit computed by `C : B2Circuit n` on input `x`. -/
def B2Circuit.eval {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.out

/-- Bounded `B_2` circuit complexity `C_{B_2}(f) ≤ s`. -/
def B2SizeLe {n : ℕ} (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : B2Circuit n, C.numGates ≤ s ∧ ∀ x : Fin n → Bool, C.eval x = f x

/-! ### `T4` stage coverage and verifier predicates (`proof.md §T4`) -/

/-- Stage `j` is covered at threshold `S` if one `B_2` circuit of size `≤ S` computes all
canonical mode-0 queries at stages `< j`. -/
def StageCovered (S : ℕ) {J m nPay : ℕ} {α : Type*}
    (encodeMode0 : Fin J → α → Fin m → (Fin nPay → Bool))
    (target : Fin J → α → Fin m → Bool) (j : ℕ) : Prop :=
  ∃ C : B2Circuit nPay, C.numGates ≤ S ∧
    ∀ (i : Fin J) (x : α) (k : Fin m), i.val < j → C.eval (encodeMode0 i x k) = target i x k

/-- Mode-0/Mode-1 `T4` verifier semantics over a parameterized verifier function. -/
def IsT4Verifier {J m nPay nParam : ℕ} {α : Type*} {Param : Type*}
    (verifyFn : Bool → (Fin nPay → Bool) → (Fin J → Fin nParam → Bool) → Bool)
    (encodeMode0 : Fin J → α → Fin m → (Fin nPay → Bool))
    (encodeParam : Param → Fin nParam → Bool)
    (target : Fin J → α → Fin m → Bool)
    (H_N : (Fin nPay → Bool) → Bool)
    (GoodParam : Fin J → Param → Prop) : Prop :=
  (∀ (j : ℕ) (params : Fin J → Param),
    (∀ i : Fin J, i.val ≤ j → GoodParam i (params i)) →
    ∀ (i : Fin J) (x : α) (k : Fin m), i.val ≤ j →
      verifyFn false (encodeMode0 i x k) (fun t => encodeParam (params t)) = target i x k) ∧
  (∀ (params : Fin J → Param),
    (∀ i : Fin J, GoodParam i (params i)) →
    ∀ x : Fin nPay → Bool,
      verifyFn true x (fun t => encodeParam (params t)) = H_N x)

/-! ### `T5` multilinearization, coordinate folding, and reachability (`proof.md §T5`) -/

/-- A multivariate polynomial is multilinear when each individual variable has degree `≤ 1`. -/
def IsMultilinear {F : Type*} [CommSemiring F] {n : ℕ} (P : MvPolynomial (Fin n) F) : Prop :=
  ∀ i : Fin n, P.degreeOf i ≤ 1

/-- Boolean-to-field embedding sending `false ↦ 0`, `true ↦ 1`. -/
def boolToField {F : Type*} [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- Bivariate multilinear interpolation of a 2-input Boolean gate `op`. -/
noncomputable def bivariateGatePoly {F : Type*} [CommRing F] (op : Bool → Bool → Bool) :
    MvPolynomial (Fin 2) F :=
  let c00 : MvPolynomial (Fin 2) F := MvPolynomial.C (boolToField (op false false))
  let c01 : MvPolynomial (Fin 2) F := MvPolynomial.C (boolToField (op false true))
  let c10 : MvPolynomial (Fin 2) F := MvPolynomial.C (boolToField (op true false))
  let c11 : MvPolynomial (Fin 2) F := MvPolynomial.C (boolToField (op true true))
  let x0 : MvPolynomial (Fin 2) F := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) F := MvPolynomial.X 1
  c00 * (1 - x0) * (1 - x1) + c01 * (1 - x0) * x1 + c10 * x0 * (1 - x1) + c11 * x0 * x1

/-- Compose a bivariate gate polynomial with `X`-lifted `A` and `Y`-lifted `B`. -/
noncomputable def composeBivariateGate {F : Type*} [CommRing F] {l : ℕ}
    (op : Bool → Bool → Bool) (A B : MvPolynomial (Fin l) F) : MvPolynomial (Fin (l + l)) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun k : Fin 2 =>
      if k = 0 then MvPolynomial.rename (Fin.castAdd l) A
      else MvPolynomial.rename (Fin.natAdd l) B)
    (bivariateGatePoly op)

/-- Substitute `(X_i, Y_i) := (c, c)` into `T : MvPolynomial (Fin (l + l)) F`. -/
noncomputable def substXY {F : Type*} [CommRing F] {l : ℕ}
    (T : MvPolynomial (Fin (l + l)) F) (i : Fin l) (c : F) : MvPolynomial (Fin (l + l)) F :=
  MvPolynomial.bind₁
    (fun v =>
      if v = Fin.castAdd l i ∨ v = Fin.natAdd l i then MvPolynomial.C c else MvPolynomial.X v)
    T

/-- One coordinate-folding step `(1 - X_i) T|_{X_i=Y_i=0} + X_i T|_{X_i=Y_i=1}`. -/
noncomputable def coordFoldStep {F : Type*} [CommRing F] {l : ℕ}
    (T : MvPolynomial (Fin (l + l)) F) (i : Fin l) : MvPolynomial (Fin (l + l)) F :=
  (1 - MvPolynomial.X (Fin.castAdd l i)) * substXY T i 0 +
    MvPolynomial.X (Fin.castAdd l i) * substXY T i 1

/-- Sequential folding of all `Y`-coordinates `0, ..., m - 1` into `X`. -/
noncomputable def foldCoordsPrefix {F : Type*} [CommRing F] {l : ℕ}
    (T : MvPolynomial (Fin (l + l)) F) : ℕ → MvPolynomial (Fin (l + l)) F
  | 0 => T
  | k + 1 =>
    if hk : k < l then coordFoldStep (foldCoordsPrefix T k) ⟨k, hk⟩ else foldCoordsPrefix T k

/-- Recursive relation squaring starting from `u = v ∨ Step u v`. -/
def reachSq {α : Type*} (Step : α → α → Prop) : ℕ → α → α → Prop
  | 0, u, v => u = v ∨ Step u v
  | k + 1, u, v => ∃ w : α, reachSq Step k u w ∧ reachSq Step k w v

/-- Sequential XOR-elimination over the first `k` coordinates in `ZMod 2`. -/
def xorElimPrefix {n : ℕ} (k : ℕ) (P : (Fin n → Bool) → ZMod 2) :
    (Fin n → Bool) → ZMod 2 :=
  match k with
  | 0 => P
  | k' + 1 =>
    fun x =>
      if hk : k' < n then
        let i : Fin n := ⟨k', hk⟩
        xorElimPrefix k' P (Function.update x i false) +
          xorElimPrefix k' P (Function.update x i true)
      else xorElimPrefix k' P x

end ModelTransfer
