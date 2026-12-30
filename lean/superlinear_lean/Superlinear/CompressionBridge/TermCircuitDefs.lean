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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shared Straight-Line Terminal Circuit Interface (`compression.md §8`)

Defines `TermGate` and `TermCircuit`, shared cleanly between `PackingContractionSteps`
(which flattens `t`-block terminal factors `K_{ι, w}` into straight-line Boolean circuits
with bounded hidden bits) and `QkEvaluatorTM` (which compiles any `TermCircuit` into a
`qLang` / `qRunVM` parity instance).
-/

@[expose] public section

namespace Superlinear.CompressionBridge

/-- Two-input Boolean gate inside a straight-line `TermCircuit`. -/
structure TermGate where
  in1 : ℕ
  in2 : ℕ
  tt : Bool → Bool → Bool
  deriving DecidableEq

/-- Straight-line Boolean circuit over `numIn` external bits and `numHid` local hidden bits.
Inputs occupy wire indices `0 .. numIn - 1`, hidden bits occupy `numIn .. numIn + numHid - 1`,
and gate `i` (`0 ≤ i < gates.length`) writes wire `numIn + numHid + i`. -/
structure TermCircuit where
  numIn : ℕ
  numHid : ℕ
  gates : List TermGate
  deriving DecidableEq

/-- Well-formedness: at least one gate and every gate reads strictly earlier wires. -/
def TermCircuit.WellFormed (c : TermCircuit) : Prop :=
  0 < c.gates.length ∧
    ∀ i : ℕ, (hi : i < c.gates.length) →
      c.gates[i].in1 < c.numIn + c.numHid + i ∧
      c.gates[i].in2 < c.numIn + c.numHid + i

/-- Evaluate the wire table of a `TermCircuit` by appending each gate output in order. -/
def evalTermGates (gates : List TermGate) (initWires : List Bool) : List Bool :=
  gates.foldl
    (fun wires g => wires ++ [g.tt (wires.getD g.in1 false) (wires.getD g.in2 false)])
    initWires

/-- Evaluate a `TermCircuit` on external input `xIn` and hidden bits `zHid` (last wire bit). -/
def TermCircuit.eval (c : TermCircuit) (xIn : Fin c.numIn → Bool)
    (zHid : Fin c.numHid → Bool) : Bool :=
  let initWires : List Bool :=
    (List.ofFn xIn) ++ (List.ofFn zHid)
  (evalTermGates c.gates initWires).getLastD false

/-- `ZMod 2` parity over all `2 ^ c.numHid` assignments to local hidden bits. -/
def TermCircuit.parity (c : TermCircuit) (xIn : Fin c.numIn → Bool) : ZMod 2 :=
  ∑ zHid : Fin c.numHid → Bool, if c.eval xIn zHid then 1 else 0

lemma evalTermGates_length (gates : List TermGate) (initWires : List Bool) :
    (evalTermGates gates initWires).length = initWires.length + gates.length := by
  induction gates generalizing initWires with
  | nil => simp [evalTermGates]
  | cons g gs ih =>
    simp only [evalTermGates, List.foldl_cons, List.length_cons]
    change (evalTermGates gs _).length = _
    rw [ih, List.length_append, List.length_singleton]
    omega

end Superlinear.CompressionBridge
